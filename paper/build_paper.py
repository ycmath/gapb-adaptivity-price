#!/usr/bin/env python3
"""Temp-dir reproducible LaTeX + BibTeX build and gate runner for gapb-adaptivity-price."""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
TARGET_PDF = PAPER_DIR / "paper.pdf"


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


ARTIFACT_GLOBS = (
    "*.aux",
    "*.blg",
    "*.bbl",
    "*.log",
    "*.out",
    "*.toc",
    "*.fls",
    "*.fdb_latexmk",
    "*.synctex.gz",
    "*.pyc",
)


def find_stale_artifacts(src_dir: Path) -> list[str]:
    stale: list[str] = []
    for pat in ARTIFACT_GLOBS:
        for hit in src_dir.rglob(pat):
            stale.append(str(hit.relative_to(src_dir)))
    for d in src_dir.rglob("__pycache__"):
        if d.is_dir():
            stale.append(str(d.relative_to(src_dir)))
    return sorted(stale)


def build_once(
    src_dir: Path,
    out_pdf: Path,
    allow_missing_linter: bool = False,
    linter_path: str | None = None,
) -> tuple[bool, str, str]:
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        work = tmp_path / "paper"
        shutil.copytree(src_dir, work, ignore=shutil.ignore_patterns("*.pdf", "__pycache__", "*.pyc"))

        env = os.environ.copy()
        env["SOURCE_DATE_EPOCH"] = "1797292800"
        env["FORCE_SOURCE_DATE"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        def pdflatex() -> subprocess.CompletedProcess[str]:
            return run_cmd(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"],
                work,
                env,
            )

        r1 = pdflatex()
        if r1.returncode != 0:
            return False, f"pdflatex pass 1 failed:\n{r1.stdout}\n{r1.stderr}", ""

        rb = run_cmd(["bibtex", "paper"], work, env)
        if rb.returncode != 0:
            return False, f"bibtex failed:\n{rb.stdout}\n{rb.stderr}", ""

        prev_aux = ""
        for p in range(2, 6):
            rp = pdflatex()
            if rp.returncode != 0:
                return False, f"pdflatex pass {p} failed:\n{rp.stdout}\n{rp.stderr}", ""
            cur_aux = (work / "paper.aux").read_text(encoding="utf-8", errors="replace")
            if p >= 3 and cur_aux == prev_aux:
                break
            prev_aux = cur_aux

        log_text = (work / "paper.log").read_text(encoding="utf-8", errors="replace")
        blg_text = (work / "paper.blg").read_text(encoding="utf-8", errors="replace")

        errors: list[str] = []
        for pat, desc in [
            (r"Overfull \\hbox", "Overfull hbox"),
            (r"Overfull \\vbox", "Overfull vbox"),
            (r"There were undefined references", "Undefined references"),
            (r"There were multiply-defined labels", "Multiply-defined labels"),
            (r"Label\(s\) may have changed", "Unstable labels"),
            (r"Citation .* undefined", "Undefined citation"),
        ]:
            hits = re.findall(pat, log_text)
            if hits:
                errors.append(f"{desc}: {len(hits)}")

        blg_warns = [ln for ln in blg_text.splitlines() if ln.startswith("Warning--")]
        if blg_warns:
            errors.append(f"BibTeX warnings: {blg_warns}")

        built_pdf = work / "paper.pdf"
        if not built_pdf.exists():
            errors.append("Missing paper.pdf")

        rtxt = run_cmd(["pdftotext", str(built_pdf), "-"], work, env)
        if rtxt.returncode != 0:
            errors.append(f"pdftotext failed (exit {rtxt.returncode}): {rtxt.stderr.strip()}")
        elif "??" in rtxt.stdout:
            errors.append("Found '??' in extracted PDF text")

        rfnt = run_cmd(["pdffonts", str(built_pdf)], work, env)
        if rfnt.returncode != 0:
            errors.append(f"pdffonts failed (exit {rfnt.returncode}): {rfnt.stderr.strip()}")
        else:
            fnt_lines = rfnt.stdout.splitlines()
            sep_idx = next((idx for idx, ln in enumerate(fnt_lines) if ln.startswith("---")), None)
            font_rows = (
                [ln for ln in fnt_lines[sep_idx + 1 :] if ln.strip()]
                if sep_idx is not None
                else []
            )
            if not font_rows:
                errors.append("pdffonts returned zero font entries")
            for row in font_rows:
                if "Type 3" in row:
                    errors.append(f"Found Type 3 font in PDF: {row}")
                toks = row.split()
                if len(toks) < 7 or toks[-5:-2] != ["yes", "yes", "yes"]:
                    errors.append(f"Font lacks full emb/sub/uni flags: {row}")

        candidates: list[Path] = []
        if linter_path:
            candidates.append(Path(linter_path).expanduser().resolve())
        linter_env = os.environ.get("AGY_PAPER_LINTER")
        if linter_env:
            candidates.append(Path(linter_env).expanduser().resolve())
        linter = next((p for p in candidates if p.exists()), None)
        if linter is not None:
            rlint = run_cmd(
                [
                    sys.executable,
                    "-B",
                    str(linter),
                    str(work),
                    "--strict",
                    "--log",
                    str(work / "paper.log"),
                    "--pdf",
                    str(built_pdf),
                ],
                work,
                env,
            )
            if rlint.returncode != 0:
                errors.append(f"Linter failed:\n{rlint.stdout}\n{rlint.stderr}")
        elif not allow_missing_linter:
            errors.append(
                "Missing strict prose linter (pass --linter-path, set AGY_PAPER_LINTER, or pass --allow-missing-linter)"
            )

        if errors:
            return False, "GATES FAILED:\n" + "\n".join(errors), ""

        tmp_out = out_pdf.with_suffix(".pdf.tmp")
        shutil.copy2(built_pdf, tmp_out)
        os.replace(tmp_out, out_pdf)
        sha = hashlib.sha256(out_pdf.read_bytes()).hexdigest()
        return True, f"BUILD_PASS sha256={sha}", sha


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and verify gapb-adaptivity-price manuscript deterministically.")
    parser.add_argument(
        "--allow-missing-linter",
        action="store_true",
        help="Allow building when lint_paper_prose.py is unavailable in this environment.",
    )
    parser.add_argument(
        "--linter-path",
        default=None,
        help="Optional explicit path to lint_paper_prose.py (overrides AGY_PAPER_LINTER).",
    )
    args = parser.parse_args()

    stale_before = find_stale_artifacts(PAPER_DIR)
    if stale_before:
        print(f"GATES FAILED: stale build artifacts in source tree: {stale_before}")
        return 1

    rnum = run_cmd([sys.executable, "-B", str(PAPER_DIR / "verify_paper_numbers.py")], PAPER_DIR.parent, os.environ.copy())
    if rnum.returncode != 0:
        print(f"GATES FAILED: number gate failed:\n{rnum.stdout}\n{rnum.stderr}")
        return 1

    with tempfile.TemporaryDirectory() as stage_dir:
        stage_path = Path(stage_dir)
        pdf1 = stage_path / "run1.pdf"
        pdf2 = stage_path / "run2.pdf"

        ok1, msg1, sha1 = build_once(
            PAPER_DIR,
            pdf1,
            allow_missing_linter=args.allow_missing_linter,
            linter_path=args.linter_path,
        )
        if not ok1:
            print(f"Run 1 failed:\n{msg1}")
            return 1

        ok2, msg2, sha2 = build_once(
            PAPER_DIR,
            pdf2,
            allow_missing_linter=args.allow_missing_linter,
            linter_path=args.linter_path,
        )
        if not ok2:
            print(f"Run 2 failed:\n{msg2}")
            return 1

        if sha1 != sha2:
            print(f"GATES FAILED: non-deterministic build (sha1={sha1} != sha2={sha2})")
            return 1

        tmp_target = TARGET_PDF.with_suffix(".pdf.tmp")
        shutil.copy2(pdf1, tmp_target)
        os.replace(tmp_target, TARGET_PDF)

    stale_after = find_stale_artifacts(PAPER_DIR)
    if stale_after:
        print(f"GATES FAILED: build artifacts left in source tree: {stale_after}")
        return 1

    print(f"BUILD_PASS sha256={sha1} runs=2")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
