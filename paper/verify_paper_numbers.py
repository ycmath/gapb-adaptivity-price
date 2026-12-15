#!/usr/bin/env python3
"""Positional number, table, formula, ledger, and mutation gate for gapb-adaptivity-price."""

from __future__ import annotations

import argparse
import ast
import copy
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
SECTIONS_DIR = PAPER_DIR / "sections"
VER_DIR = ROOT / "verification"
LEAN_DIR = ROOT / "lean" / "GapB"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"

# Ordered list of (exact substring, required occurrence count) per section,
# listed in strictly increasing order of first appearance.
CRITICAL_CLAIMS: dict[str, list[tuple[str, int]]] = {
    "00_title_abstract.tex": [
        (r"\nuForm(f) = \mathrm{dec}(f)", 1),
        (r"M(6) = 7{,}828{,}354", 1),
        (r"\decK(\Wfifty) = 1", 2),
        (r"\nuIGDG(\Wfifty) = 3", 1),
        (r"\nuIGDG(\fzero) = 1", 1),
        (r"\kappaK(\fzero) = 2", 1),
        (r"n = m + 3 \ge 3", 1),
        (r"\nuPres(\fHthree{m}) = 1", 1),
        (r"\kappaK(\fHthree{m}) = 2 > 1 = \nuPres(\fHthree{m})", 1),
    ],
    "01_introduction.tex": [
        (r"\nuForm(f) = \mathrm{dec}(f)", 1),
        (r"\decK(f) = 1", 1),
        (r"\decK(\Wfifty) = 1", 2),
        (r"M(6) = 7{,}828{,}354", 1),
        (r"\nuIGDG(\Wfifty) = 3", 1),
        (r"\kappaK(\fzero) = 2", 1),
        (r"n = m + 3 \ge 3", 1),
        (r"\nuPres(\fHthree{m}) = 1", 1),
        (r"\kappaK(\fHthree{m}) = 2", 1),
    ],
    "02_preliminaries_and_gates.tex": [
        (r"\nuForm(f) = \mathrm{dec}(f)", 1),
        (r"\decK = 0", 1),
        (r"\nuPres(f) \le 1", 1),
    ],
    "03_two_gate_wiring_and_w50.tex": [
        (r"\decK(\Wfifty) = 1", 2),
        (r"(a \sqcap b \sqcap c) \sqcup (P a \sqcap \tau((b \sqcup P b) \sqcap (c \sqcup P c)))", 1),
        (r"\decK(\Wfifty) \ge 1", 1),
        (r"M(6) = 7{,}828{,}354", 1),
        (r"\nuIGDG(\Wfifty) \ge 3", 2),
        (r"\nuIGDG(\Wfifty) = 3", 1),
        (r"g_1(v_0, v_1, v_2) = P(v_0) \sqcap c(v_1) \sqcap c(v_2)", 1),
        (r"g_2(v_0, v_1, v_2) = P(v_1) \sqcap c(v_2)", 1),
    ],
    "04_kleene_dual_resource_loci.tex": [
        (r"\nuPres(\fzero) = \kappaK(\fzero) = 2", 1),
        (r"\nuIGDG(\fzero) = 1", 1),
        (r"g(a, b) = P a \sqcap b", 1),
        (r"h(a, b) = a \sqcup P a \sqcup b \sqcup P b", 1),
        (r"M(a, b, r) = (a \sqcup b) \sqcap r \sqcap P r", 1),
        (r"For every $m \ge 0$ (arity $n = m + 3 \ge 3$)", 1),
        (r"\fHthree{m}(x) = \bigl(\IG(x_0, x_1) \sqcap \IG(x_1, x_0)\bigr) \sqcap \bigsqcap_{i=0}^{m} \bigl(x_{i+2} \sqcup P(x_{i+2})\bigr)", 1),
        (r"For every $m \ge 0$ ($n = m + 3 \ge 3$)", 1),
        (r"\nuPres(\fHthree{m}) = 1", 1),
        (r"\Kthree^{m+4}", 3),
        (r"\kappaK(\fHthree{m}) \ge 2", 1),
        (r"\kappaK(\fHthree{m}) = 2 > 1 = \nuPres(\fHthree{m})", 1),
        (r"g_{\mathrm{H3}}(x) = \bigl((x_0 \sqcap P x_1) \sqcup (P x_0 \sqcap x_1)\bigr) \sqcap x_2", 1),
        (r"h_{\mathrm{H3}}(x) = \bigl(x_0 \sqcup P x_0 \sqcup x_1 \sqcup P x_1\bigr) \sqcap P x_2", 1),
        (r"\IG(g(x_5), h(x_5))", 3),
    ],
    "05_open_problems_and_scope.tex": [
        (r"\decK(\Wfifty) = 1", 1),
        (r"n = m + 3 \ge 3", 1),
        (r"\nuIGDG(\Wfifty) \ge 3", 3),
    ],
    "A_artifact_map.tex": [
        (r"7{,}828{,}354 \times 4", 1),
        (r"400 \times 4 = 1{,}600", 1),
    ],
}

LAYOUT_NOISE_RE = re.compile(
    r"\\(?:label|ref|eqref|cite|pageref)\{[^{}]*\}"
    r"|\\renewcommand\s*\{\\arraystretch\}\s*\{[^{}]*\}"
    r"|\\setlength\s*\{\\[A-Za-z]+\}\s*\{[^{}]*\}"
    r"|\b(?:leftmargin|itemsep|topsep|parsep)\s*=\s*[0-9.]+(?:em|pt|mm)"
    r"|[0-9.]+\\textwidth"
    r"|\\begin\{tabular\}\{[^\n]*\}"
    r"|(?:Def\.|Lemma|Theorem|Corollary|Proposition|Table|Section|Sections)~"
    r"|\\bibitem\{[^{}]*\}"
    r"|version~0\.4\.0"
    r"|Lean~4\.34\.0",
    re.MULTILINE,
)
NUM_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_\\])([+-]?\d+(?:\{,\}\d{3})*(?:\.\d+)?)")
UNIT_TOKEN_RE = re.compile(r"([+-]?\d+(?:\.\d+)?)\\,(s|ms|us|ns)\b")
MATH_ENVS = {"align", "align*", "equation", "equation*", "gather", "gather*", "multline", "multline*"}


def _strip_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


def _norm_ws(text: str) -> str:
    return " ".join(text.split())


def extract_math_spans(text: str) -> list[str]:
    clean = _strip_comments(text)
    spans: list[str] = []
    i = 0
    n = len(clean)
    while i < n:
        if clean.startswith(r"\$", i) or clean.startswith(r"\\", i):
            i += 2
            continue
        if clean.startswith(r"\[", i):
            j = clean.find(r"\]", i + 2)
            assert j != -1, f"Unclosed display math \\[ at index {i}"
            spans.append(f"\\[{_norm_ws(clean[i + 2 : j])}\\]")
            i = j + 2
            continue
        if clean.startswith(r"\(", i):
            j = clean.find(r"\)", i + 2)
            assert j != -1, f"Unclosed inline math \\( at index {i}"
            spans.append(f"\\({_norm_ws(clean[i + 2 : j])}\\)")
            i = j + 2
            continue
        if clean.startswith("$$", i):
            j = clean.find("$$", i + 2)
            assert j != -1, f"Unclosed display math $$ at index {i}"
            spans.append(f"$${_norm_ws(clean[i + 2 : j])}$$")
            i = j + 2
            continue
        if clean[i] == "$":
            j = i + 1
            while j < n:
                if clean.startswith(r"\$", j) or clean.startswith(r"\\", j):
                    j += 2
                    continue
                if clean[j] == "$":
                    break
                j += 1
            assert j < n, f"Unclosed inline math $ at index {i}"
            spans.append(f"${_norm_ws(clean[i + 1 : j])}$")
            i = j + 1
            continue
        if clean.startswith(r"\begin{", i):
            k = clean.find("}", i + 7)
            if k != -1:
                env = clean[i + 7 : k]
                if env in MATH_ENVS:
                    end_tok = f"\\end{{{env}}}"
                    j = clean.find(end_tok, k + 1)
                    assert j != -1, f"Unclosed math environment {env} at index {i}"
                    spans.append(f"\\begin{{{env}}}{_norm_ws(clean[k + 1 : j])}{end_tok}")
                    i = j + len(end_tok)
                    continue
        i += 1
    return spans


def _read_braced(s: str, pos: int) -> tuple[str, int]:
    while pos < len(s) and s[pos].isspace():
        pos += 1
    assert pos < len(s) and s[pos] == "{", f"Expected '{{' at index {pos}"
    depth = 0
    start = pos
    while pos < len(s):
        if s[pos] == "\\" and pos + 1 < len(s):
            pos += 2
            continue
        if s[pos] == "{":
            depth += 1
        elif s[pos] == "}":
            depth -= 1
            if depth == 0:
                return s[start : pos + 1], pos + 1
        pos += 1
    raise AssertionError(f"Unclosed '{{' starting at index {start}")


def extract_root_macros(root_tex: str) -> list[str]:
    clean = _strip_comments(root_tex)
    macros: list[str] = []
    for m in re.finditer(r"\\(?:re)?newcommand\*?", clean):
        pos = m.end()
        cmd_tok, pos = _read_braced(clean, pos)
        opts = ""
        while True:
            while pos < len(clean) and clean[pos].isspace():
                pos += 1
            if pos < len(clean) and clean[pos] == "[":
                end_opt = clean.find("]", pos + 1)
                assert end_opt != -1, f"Unclosed '[' in macro option at index {pos}"
                opts += clean[pos : end_opt + 1]
                pos = end_opt + 1
            else:
                break
        body, pos = _read_braced(clean, pos)
        macros.append(_norm_ws(f"{m.group(0)}{cmd_tok}{opts}{body}"))
    return macros


def extract_section_tokens(text: str) -> list[str]:
    clean = _strip_comments(text)
    clean = LAYOUT_NOISE_RE.sub(" ", clean)
    return NUM_TOKEN_RE.findall(clean)


def extract_unit_tokens(text: str) -> list[str]:
    clean = _strip_comments(text)
    return [f"{num} {unit}" for num, unit in UNIT_TOKEN_RE.findall(clean)]


def _split_row(line: str) -> list[str]:
    body = line.strip()
    if body.endswith(r"\\"):
        body = body[:-2].strip()
    return [cell.strip() for cell in body.split("&")]


def _flush_logical_rows(block: str) -> list[str]:
    rows: list[str] = []
    cur: list[str] = []
    for raw in block.splitlines():
        ln = raw.strip()
        if not ln or ln == r"\midrule":
            continue
        cur.append(ln)
        if ln.endswith(r"\\"):
            rows.append(" ".join(cur))
            cur = []
    if cur:
        rows.append(" ".join(cur))
    return rows


def extract_tables(text: str) -> list[dict]:
    clean = _strip_comments(text)
    tables: list[dict] = []
    tbl_re = re.compile(
        r"\\begin\{table\}(.*?)\\label\{([^}]+)\}(.*?)\\toprule(.*?)\\midrule(.*?)\\bottomrule(.*?)\\end\{table\}",
        re.DOTALL,
    )
    for m in tbl_re.finditer(clean):
        label = m.group(2).strip()
        head_rows = _flush_logical_rows(m.group(4))
        assert len(head_rows) == 1, f"Expected single header row in {label}: {head_rows}"
        headers = _split_row(head_rows[0])
        body_rows = _flush_logical_rows(m.group(5))
        parsed_rows = []
        for raw_row in body_rows:
            cells = _split_row(raw_row)
            assert len(cells) == len(headers), f"Column count mismatch in {label}: {cells} vs {headers}"
            parsed_rows.append({"key": cells[0], "cells": dict(zip(headers, cells))})
        tables.append({"label": label, "headers": headers, "rows": parsed_rows})
    return tables


def _public_theorem_count(lean_dir: pathlib.Path) -> int:
    total = 0
    for fp in sorted(lean_dir.glob("*.lean")):
        txt = re.sub(r"/-.*?-/", "", fp.read_text(encoding="utf-8"), flags=re.S)
        txt = re.sub(r"--.*", "", txt)
        total += len(re.findall(r"^\s*theorem\s+", txt, flags=re.M))
    return total


def build_extracted(section_texts: dict[str, str], root_tex: str | None = None) -> dict:
    root_src = (PAPER_DIR / "paper.tex").read_text(encoding="utf-8") if root_tex is None else root_tex
    sections: dict[str, dict] = {}
    all_tables: dict[str, dict] = {}
    for name in sorted(section_texts):
        txt = section_texts[name]
        tbls = extract_tables(txt)
        for tbl in tbls:
            all_tables[tbl["label"]] = tbl
        sections[name] = {
            "numeric_tokens": extract_section_tokens(txt),
            "unit_tokens": extract_unit_tokens(txt),
            "math_spans": extract_math_spans(txt),
            "claims": [[expr, cnt] for expr, cnt in CRITICAL_CLAIMS[name]],
            "table_labels": [t["label"] for t in tbls],
        }
    return {
        "root_macros": extract_root_macros(root_src),
        "sections": sections,
        "tables": all_tables,
    }


def _check_ast_stdlib() -> None:
    allowed = sys.stdlib_module_names
    for fp in (PAPER_DIR / "build_paper.py", PAPER_DIR / "verify_paper_numbers.py"):
        tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert alias.name.split(".")[0] in allowed, f"Non-stdlib import {alias.name} in {fp.name}"
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert node.module.split(".")[0] in allowed, f"Non-stdlib import {node.module} in {fp.name}"


def verify_against_sources(
    section_texts: dict[str, str], manifest: dict, root_tex: str | None = None
) -> None:
    gapb_ver = json.loads((VER_DIR / "gapb_verification.json").read_text(encoding="utf-8"))
    cand_man = json.loads((VER_DIR / "replay_cand50_manifest.json").read_text(encoding="utf-8"))
    ax_lines = [l for l in (VER_DIR / "axcheck.log").read_text(encoding="utf-8").splitlines() if l.strip()]

    extracted = build_extracted(section_texts, root_tex=root_tex)
    assert manifest.get("root_macros") and manifest["root_macros"] == extracted["root_macros"], (
        "Root macro manifest tampering or mismatch in paper.tex"
    )
    exp_sections = manifest["sections"]
    assert set(extracted["sections"]) == set(exp_sections) == set(CRITICAL_CLAIMS), "Section set mismatch"

    for name, sec_data in extracted["sections"].items():
        exp = exp_sections[name]
        assert exp.get("claims") and exp["claims"] == sec_data["claims"], (
            f"Manifest claims tampering or mismatch in {name}"
        )
        assert exp.get("math_spans") and exp["math_spans"] == sec_data["math_spans"], (
            f"Math-span mismatch or manifest tampering in {name}"
        )
        assert exp.get("table_labels") == sec_data["table_labels"], (
            f"Manifest table_labels tampering or mismatch in {name}"
        )
        assert sec_data["numeric_tokens"] == exp["numeric_tokens"], (
            f"Positional number mismatch in {name}:\n"
            f"  got={sec_data['numeric_tokens']}\n  exp={exp['numeric_tokens']}"
        )
        assert sec_data["unit_tokens"] == exp["unit_tokens"], (
            f"Unit mismatch in {name}: got={sec_data['unit_tokens']} exp={exp['unit_tokens']}"
        )
        txt = _strip_comments(section_texts[name])
        positions: list[int] = []
        for expr, expected_cnt in CRITICAL_CLAIMS[name]:
            hits = list(re.finditer(re.escape(expr), txt))
            assert len(hits) == expected_cnt, (
                f"Expected {expected_cnt} occurrence(s) of {expr!r} in {name}, found {len(hits)}"
            )
            positions.append(hits[0].start())
        assert positions == sorted(positions) and len(set(positions)) == len(positions), (
            f"Claim order/monotonicity check failed in {name}: {positions}"
        )

    exp_tables = manifest["tables"]
    assert set(extracted["tables"]) == set(exp_tables) == {"tab:w50-facts", "tab:kleene-loci", "tab:artifact-map"}
    for label, tbl in extracted["tables"].items():
        exp_t = exp_tables[label]
        assert tbl["headers"] == exp_t["headers"], f"Header mismatch in {label}: {tbl['headers']} vs {exp_t['headers']}"
        assert tbl["rows"] == exp_t["rows"], f"Table row/cell mismatch in {label}: {tbl['rows']} vs {exp_t['rows']}"

    # Cross-check ALL cells of tab:w50-facts against live verification JSONs & ground truth
    w50_tbl = extracted["tables"]["tab:w50-facts"]
    assert len(w50_tbl["rows"]) == 7
    by_key = {r["key"]: r["cells"]["Verified value"] for r in w50_tbl["rows"]}
    mask_int = int(by_key["Plus-rail mask $m_{50}$"].replace("{,}", "").strip("$"))
    assert str(mask_int) == gapb_ver["a_w50_baseline"]["w50_mask"]
    assert int(by_key["Strict decreasing ordered pairs $y \\leK z$"].strip("$")) == gapb_ver["a_w50_baseline"]["dec_pairs"]
    assert int(by_key["Length-two decrease chains along $\\leK$"].strip("$")) == gapb_ver["a_w50_baseline"]["two_decrease_chains"]
    assert int(by_key["Non-adaptive formula decrease count $\\decK(\\Wfifty)$"].strip("$")) == gapb_ver["a_w50_baseline"]["dec_k"]
    m6_val = int(by_key["Monotone $6$-input Boolean left-wire candidates ($M(6)$)"].replace("{,}", "").strip("$"))
    assert m6_val == cand_man["dedekind_M6"] == 7828354
    assert int(by_key["Surviving two-gate criteria across four gate pairs"].strip("$")) == sum(
        cand_man["tally"][k]["hold"] for k in ("IG_IG", "IG_DG", "DG_IG", "DG_DG")
    )
    assert int(by_key[r"Adaptive gate complexity $\nuIGDG(\Wfifty)$"].strip("$")) == 3
    assert gapb_ver["d_upper_bound"]["ok"] is True

    # Cross-check ALL rows and cells of tab:kleene-loci against live n=2, n=3, n=4 JSONs
    k_tbl = extracted["tables"]["tab:kleene-loci"]
    assert len(k_tbl["rows"]) == 4
    k_by_key = {r["key"]: r["cells"] for r in k_tbl["rows"]}
    n2_info = gapb_ver["e_n2_k3_costs"]
    dist = n2_info["preservation_cost_distribution"]
    assert n2_info["circuit_cost_distribution"] == dist
    assert n2_info["n2_total_equiv_functions"] == 81
    expected_dist = f"$\\{{0:{dist['0']},\\ 1:{dist['1']},\\ 2:{dist['2']}\\}}$"
    assert k_by_key["Arity-$2$ census ($81$ maps)"]["Arity $n$"] == "$2$"
    assert k_by_key["Arity-$2$ census ($81$ maps)"][r"$\Kthree^n$ size"] == "$9$"
    assert k_by_key["Arity-$2$ census ($81$ maps)"][r"$\nuPres$"] == expected_dist
    assert k_by_key["Arity-$2$ census ($81$ maps)"][r"$\kappaK$"] == expected_dist
    assert k_by_key[r"Abstaining merge $\fzero$"]["Arity $n$"] == "$2$"
    assert k_by_key[r"Abstaining merge $\fzero$"][r"$\Kthree^n$ size"] == "$9$"
    assert k_by_key[r"Abstaining merge $\fzero$"][r"$\nuPres$"] == "$2$"
    assert k_by_key[r"Abstaining merge $\fzero$"][r"$\kappaK$"] == "$2$"

    assert f"({dist['0']}, {dist['1']}, {dist['2']})" in section_texts["00_title_abstract.tex"]
    assert f"counts ${dist['0']}$, ${dist['1']}$, and ${dist['2']}$" in section_texts["01_introduction.tex"]
    assert f"counts ${dist['0']}$ at cost $0$, ${dist['1']}$ at cost $1$, and ${dist['2']}$ at cost $2$" in section_texts["04_kleene_dual_resource_loci.tex"]

    fh3_info = gapb_ver["f_fh3_separation"]
    for key_arity, row_key, expected_n in (("n3", r"Gap witness $\fHthree{0}$", 3), ("n4", r"Gap witness $\fHthree{1}$", 4)):
        rec = fh3_info[key_arity]
        assert rec["arity"] == expected_n
        assert rec["essential_coords"] == expected_n
        assert rec["one_gate_k3_preservation"] is True
        assert rec["crit_k3_holds"] is True
        assert rec["one_gate_d4_c_free_gate"] is True
        assert rec["one_gate_d4_matches"] is True
        assert rec["u_star_routes_through_C"] is True
        assert rec["raw_k3_6_assignments"] == 729
        assert rec["monotone_fork_configs"] == 81
        assert rec["dual_cut_configs"] == 2
        assert rec["valid_one_gate_k3_circuits_under_fork_search"] == 0
        assert rec["two_gate_k3_circuit_verified"] is True
        assert int(k_by_key[row_key]["Arity $n$"].strip("$")) == expected_n
        assert int(k_by_key[row_key][r"$\Kthree^n$ size"].strip("$")) == rec["k3_points"]
        assert int(k_by_key[row_key][r"$\nuPres$"].strip("$")) == 1
        assert int(k_by_key[row_key][r"$\kappaK$"].strip("$")) == 2

    assert f"${fh3_info['n3']['raw_k3_6_assignments']}$ raw" in section_texts["04_kleene_dual_resource_loci.tex"]
    assert f"${fh3_info['n3']['monotone_fork_configs']}$ monotone fork" in section_texts["04_kleene_dual_resource_loci.tex"]
    assert f"${fh3_info['n3']['dual_cut_configs']}$ valid dual-cut" in section_texts["04_kleene_dual_resource_loci.tex"]

    ax_info = gapb_ver["g_lean_axioms"]
    assert _public_theorem_count(LEAN_DIR) == ax_info["axcheck_all_public_theorems"] == 93
    assert len(ax_lines) == ax_info["headline_entry_count"] == 53
    assert ax_info["headline_theorem_count"] == 52
    assert ax_info["headline_def_count"] == 1
    art_tbl = extracted["tables"]["tab:artifact-map"]
    ax_row = [r for r in art_tbl["rows"] if "Axiom audit" in r["key"]][0]
    assert "$93/93$" in ax_row["key"]
    ax_cell = ax_row["cells"]["Exact Theorem / Verification Target"]
    assert f"${ax_info['headline_entry_count']}$ headline entries" in ax_cell
    assert f"${ax_info['headline_theorem_count']}$ theorems plus" in ax_cell
    assert f"${ax_info['no_axioms']}$ none, ${ax_info['propext_only']}$ \\texttt{{[propext]}}, ${ax_info['propext_quot_sound']}$ \\texttt{{[propext, Quot.sound]}}" in ax_cell
    assert f"all ${ax_info['axcheck_all_public_theorems']}$ public theorems" in ax_cell
    assert f"(${ax_info['axcheck_all_entries']}$ entries: ${ax_info['axcheck_all_no_axioms_incl_1def']}$ none, ${ax_info['axcheck_all_propext_only']}$ \\texttt{{[propext]}}, ${ax_info['axcheck_all_propext_quot_sound']}$ \\texttt{{[propext, Quot.sound]}})" in ax_cell
    assert f"(\\texttt{{{cand_man['elapsed_seconds']:.2f}\\,s}})" in section_texts["A_artifact_map.tex"]


def run_mutation_suite(section_texts: dict[str, str], manifest: dict) -> int:
    mutations: list[tuple[str, str, str, str]] = [
        (
            "cell_swap",
            "04_kleene_dual_resource_loci.tex",
            r"Gap witness $\fHthree{0}$ & $3$ & $27$ & $1$ & $2$ \\",
            r"Gap witness $\fHthree{0}$ & $3$ & $27$ & $2$ & $1$ \\",
        ),
        (
            "row_swap",
            "03_two_gate_wiring_and_w50.tex",
            "Strict decreasing ordered pairs $y \\leK z$ & $148$ \\\\\nLength-two decrease chains along $\\leK$ & $0$ \\\\",
            "Length-two decrease chains along $\\leK$ & $0$ \\\\\nStrict decreasing ordered pairs $y \\leK z$ & $148$ \\\\",
        ),
        (
            "header_swap",
            "04_kleene_dual_resource_loci.tex",
            r"Target & Arity $n$ & $\Kthree^n$ size & $\nuPres$ & $\kappaK$ \\",
            r"Target & Arity $n$ & $\Kthree^n$ size & $\kappaK$ & $\nuPres$ \\",
        ),
        (
            "unit_change",
            "A_artifact_map.tex",
            r"28.36\,s",
            r"28.36\,ms",
        ),
        (
            "inequality_flip",
            "04_kleene_dual_resource_loci.tex",
            r"\kappaK(\fHthree{m}) = 2 > 1 = \nuPres(\fHthree{m})",
            r"\kappaK(\fHthree{m}) = 2 < 1 = \nuPres(\fHthree{m})",
        ),
        (
            "number_swap",
            "01_introduction.tex",
            "with counts $13$, $40$, and $28$ at costs $0$, $1$, and $2$.",
            "with counts $40$, $13$, and $28$ at costs $0$, $1$, and $2$.",
        ),
        (
            "parameter_change",
            "03_two_gate_wiring_and_w50.tex",
            r"M(6) = 7{,}828{,}354",
            r"M(6) = 7{,}828{,}355",
        ),
        (
            "v1_cor_ge_flip_03",
            "03_two_gate_wiring_and_w50.tex",
            r"establishing $\nuIGDG(\Wfifty) \ge 3$ at the hybrid verification tier.",
            r"establishing $\nuIGDG(\Wfifty) \le 3$ at the hybrid verification tier.",
        ),
        (
            "v1_thm_arity_flip_04",
            "04_kleene_dual_resource_loci.tex",
            r"For every $m \ge 0$ ($n = m + 3 \ge 3$), the function $\fHthree{m}$",
            r"For every $m \ge 0$ ($n = m + 3 \le 3$), the function $\fHthree{m}$",
        ),
        (
            "v1_hH3_subscript_04",
            "04_kleene_dual_resource_loci.tex",
            r"h_{\mathrm{H3}}(x) = \bigl(x_0 \sqcup P x_0 \sqcup x_1 \sqcup P x_1\bigr) \sqcap P x_2",
            r"h_{\mathrm{H3}}(x) = \bigl(x_0 \sqcup P x_0 \sqcup x_1 \sqcup P x_1\bigr) \sqcap P x_1",
        ),
        (
            "v1_g1_subscript_03",
            "03_two_gate_wiring_and_w50.tex",
            r"g_1(v_0, v_1, v_2) = P(v_0) \sqcap c(v_1) \sqcap c(v_2)",
            r"g_1(v_0, v_1, v_2) = P(v_0) \sqcap c(v_1) \sqcap c(v_0)",
        ),
        (
            "v1_negative_sign_00",
            "00_title_abstract.tex",
            r"satisfying $\decK(\Wfifty) = 1$ (and realized",
            r"satisfying $\decK(\Wfifty) = -1$ (and realized",
        ),
        # All 7 v2-B3 escaped single-edit content mutations:
        (
            "v2_fH3_merge_sub_04",
            "04_kleene_dual_resource_loci.tex",
            r"\IG(x_0, x_1) \sqcap \IG(x_1, x_0)",
            r"\IG(x_0, x_0) \sqcap \IG(x_1, x_0)",
        ),
        (
            "v2_fH3_tail_sign_04",
            "04_kleene_dual_resource_loci.tex",
            r"\bigl(x_{i+2} \sqcup P(x_{i+2})\bigr)",
            r"\bigl(x_{i-2} \sqcup P(x_{i+2})\bigr)",
        ),
        (
            "v2_m_ge_0_flip_04",
            "04_kleene_dual_resource_loci.tex",
            r"For every $m \ge 0$ ($n = m + 3 \ge 3$), the function $\fHthree{m}$",
            r"For every $m \le 0$ ($n = m + 3 \ge 3$), the function $\fHthree{m}$",
        ),
        (
            "v2_K3_m4_sign_04",
            "04_kleene_dual_resource_loci.tex",
            r"at $u^* = (\T, \F, \T, \dots, \T, \F) \in \Kthree^{m+4}$.",
            r"at $u^* = (\T, \F, \T, \dots, \T, \F) \in \Kthree^{m-4}$.",
        ),
        (
            "v2_gx5_sub_04",
            "04_kleene_dual_resource_loci.tex",
            r"\not\leK \IG(g(x_5), h(x_5))$ and",
            r"\not\leK \IG(g(x_2), h(x_5))$ and",
        ),
        (
            "v2_deck_ge_1_flip_03",
            "03_two_gate_wiring_and_w50.tex",
            r"giving $\decK(\Wfifty) \ge 1$.",
            r"giving $\decK(\Wfifty) \le 1$.",
        ),
        (
            "v2_abs_arity_flip_00",
            "00_title_abstract.tex",
            r"At all arities $n = m + 3 \ge 3$, an explicit",
            r"At all arities $n = m + 3 \le 3$, an explicit",
        ),
        # All 7 v3-B1 section single-edit escapes:
        (
            "v3_fH3_k3_pow_04",
            "04_kleene_dual_resource_loci.tex",
            r"properties on $\Kthree^{m+3}$:",
            r"properties on $\Kthree^{m-3}$:",
        ),
        (
            "v3_gx2_gx5_sub_04",
            "04_kleene_dual_resource_loci.tex",
            r"$\IG(g(x_2), h(x_2)) \not\leK \IG(g(x_5), h(x_5))$",
            r"$\IG(g(x_5), h(x_2)) \not\leK \IG(g(x_5), h(x_5))$",
        ),
        (
            "v3_hx3_pgx2_sub_04",
            "04_kleene_dual_resource_loci.tex",
            r"$h(x_2) = h(x_3) = P(g(x_5))$",
            r"$h(x_2) = h(x_3) = P(g(x_2))$",
        ),
        (
            "v3_not_leK_M_04",
            "04_kleene_dual_resource_loci.tex",
            r"forces both $\T \leK M(x_5, v_0)$",
            r"forces both $\T \not\leK M(x_5, v_0)$",
        ),
        (
            "v3_Gm5_sub_04",
            "04_kleene_dual_resource_loci.tex",
            r"postprocessor in $G_{m+5}$.",
            r"postprocessor in $G_{m-5}$.",
        ),
        (
            "v3_g1_coord_03",
            "03_two_gate_wiring_and_w50.tex",
            r"$(g_1(x))_2 = (g_1(s(x)))_1$",
            r"$(g_1(x))_1 = (g_1(s(x)))_1$",
        ),
        (
            "v3_m_le_0_intro_01",
            "01_introduction.tex",
            r"For every $m \ge 0$ ($n = m + 3 \ge 3$), the constructive family",
            r"For every $m \le 0$ ($n = m + 3 \ge 3$), the constructive family",
        ),
    ]
    for mut_name, fname, old, new in mutations:
        clone = dict(section_texts)
        assert old in clone[fname], f"Mutation anchor missing for {mut_name}"
        clone[fname] = clone[fname].replace(old, new, 1)
        caught = False
        try:
            verify_against_sources(clone, manifest)
        except AssertionError:
            caught = True
        assert caught, f"Mutation {mut_name} escaped verify_against_sources"

    # Root macro mutation in paper/paper.tex (v3-B1 8th escape)
    root_tex = (PAPER_DIR / "paper.tex").read_text(encoding="utf-8")
    macro_old = r"\newcommand{\Wfifty}{W_{50}}"
    macro_new = r"\newcommand{\Wfifty}{W_{51}}"
    assert macro_old in root_tex, "Mutation anchor missing for v3_wfifty_macro_paper"
    mut_root = root_tex.replace(macro_old, macro_new, 1)
    caught = False
    try:
        verify_against_sources(section_texts, manifest, root_tex=mut_root)
    except AssertionError:
        caught = True
    assert caught, "Mutation v3_wfifty_macro_paper escaped verify_against_sources"

    # Manifest tampering (emptying claims or table_labels)
    for field in ("claims", "table_labels"):
        bad_manifest = copy.deepcopy(manifest)
        bad_manifest["sections"]["03_two_gate_wiring_and_w50.tex"][field] = []
        caught = False
        try:
            verify_against_sources(section_texts, bad_manifest)
        except AssertionError:
            caught = True
        assert caught, f"Manifest tampering on {field} escaped verify_against_sources"

    # Regenerated-table cell corruption (even if manifest is regenerated after bad edit)
    table_corruptions = [
        (
            "regen_w50_nuIGDG_9",
            "03_two_gate_wiring_and_w50.tex",
            r"Adaptive gate complexity $\nuIGDG(\Wfifty)$ & $3$ \\",
            r"Adaptive gate complexity $\nuIGDG(\Wfifty)$ & $9$ \\",
        ),
        (
            "regen_kleene_fH3_kappa_9",
            "04_kleene_dual_resource_loci.tex",
            r"Gap witness $\fHthree{0}$ & $3$ & $27$ & $1$ & $2$ \\",
            r"Gap witness $\fHthree{0}$ & $3$ & $27$ & $1$ & $9$ \\",
        ),
    ]
    for mut_name, fname, old, new in table_corruptions:
        clone = dict(section_texts)
        assert old in clone[fname], f"Table corruption anchor missing for {mut_name}"
        clone[fname] = clone[fname].replace(old, new, 1)
        regen_manifest = build_extracted(clone)
        caught = False
        try:
            verify_against_sources(clone, regen_manifest)
        except AssertionError:
            caught = True
        assert caught, f"Regenerated table corruption {mut_name} escaped verify_against_sources"

    return len(mutations) + 5


def main() -> int:
    parser = argparse.ArgumentParser(description="Positional number verification for gapb-adaptivity-price")
    parser.add_argument("--write-manifest", action="store_true", help="Write number_manifest.json from current sections")
    args = parser.parse_args()

    _check_ast_stdlib()
    section_texts = {fp.name: fp.read_text(encoding="utf-8") for fp in sorted(SECTIONS_DIR.glob("*.tex"))}

    if args.write_manifest:
        manifest = build_extracted(section_texts)
        verify_against_sources(section_texts, manifest)
        MANIFEST_PATH.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
        print(f"MANIFEST_WRITTEN tables={len(manifest['tables'])} sections={len(manifest['sections'])}")
        return 0

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    verify_against_sources(section_texts, manifest)
    muts = run_mutation_suite(section_texts, manifest)
    total_tokens = sum(len(s["numeric_tokens"]) for s in manifest["sections"].values())
    total_rows = sum(len(t["rows"]) for t in manifest["tables"].values())
    print(f"PAPER_NUMBERS_PASS sections={len(manifest['sections'])} tokens={total_tokens} tables={len(manifest['tables'])} rows={total_rows} mutations_caught={muts}/{muts}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
