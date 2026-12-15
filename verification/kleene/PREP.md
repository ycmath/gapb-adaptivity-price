# Gap B Lean 재현 작업공간 (2026-09-29)

원본 ZIP과 기존 추출 디렉터리는 수정하지 않았다. `v0_1/lean_gapb`와
`v0_2/lean_gapb`는 각각 동봉 ZIP에서 새로 추출한 독립 사본이다.
Lean 4.34.0은 이 디렉터리의 `elan_home`에만 설치했다. Python 검증용
`.venv`에는 NumPy 2.4.2를 설치했다.

## 현재 재현 결과

- v0.1: `lake build` 성공 (5 jobs), `Axcheck.lean` 성공.
- v0.2: `lake build` 성공 (6 jobs), `Axcheck.lean` 성공.
- v0.2의 새 정리 `one_gate_sound_K3`, `critK3_imp_critIG`는 공리 없음;
  `contradiction_is_a_resource`는 `propext`, `routes_through_C`는
  `propext, Quot.sound`에 의존한다. Lean 소스에 `sorry`, `admit`,
  `native_decide`, 사용자 `axiom`은 없다.

## 다시 실행

각 버전의 `lean_gapb` 디렉터리에서 실행 (재현 환경의 `elan_home` / `.elan` 기준):

```sh
lake build
LEAN_PATH=.lake/build/lib/lean lean Axcheck.lean
```

Python 계산 재실행에는 재현 가상환경(`.venv/bin/python`, NumPy 2.4.2)을 사용한다.
`verification/kleene/` 연구 스크립트는 동봉되지 않았다.

## 해석 범위

원본 v0.2에서 K3 판별식은 1게이트 실현의 필요조건으로 형식화되었고,
정확히 2게이트라는 상계는 포함되지 않았다. 원본의 `routes_through_C`는
명시된 `gT`/`hT` 회로의 C 경유에 한정됐다. 아래 새 정리들이 이 두
구체적 범위를 보강한다.

## 승인 후 Lean 작업

`v0_2/lean_gapb/GapB/KleeneComplete.lean`에 다음을 추가했다.

- `critK3_iff_preservation`: 전순서가 아닌 일반 preorder, 관계 보존 대칭,
  등변 목표, 두 상향폐포의 판정가능성 아래에서 판별식과 **보존 형식**의
  1게이트 조건이 동치임을 증명한다. 일반 후처리 회로의 존재까지 말하지 않는다.
- `every_D4_one_gate_routes_through_C`: `f₀`를 확장하는 단조·등변 D4
  단일 IG 회로는 K3 입력 중 적어도 하나에서 C를 사용해야 한다.
- `f0_exactly_two_K3_circuit`, `gate_inputs_extend_G`,
  `f0_two_gate_D4_extends`: `f₀`의 K3 IG 게이트 비용은 명시한 회로류에서
  정확히 2이다. 네 입력 함수와 후처리 함수의 D4 `G` 확장도 검사했다.

첫 원순서 보존 증인은 실제 K3 후처리로 확장되지 않았다. 서로 다른
T/F 출력을 요구하는 입력 쌍 `(1,6)`, `(3,2)`가 공통 상계를 가졌다.
`verification/kleene/search_f0_two_gate.py`와 `.out`에 실패와 대체
증인을 보존했다. 새 정리들은 Lean 4.34.0 `lake build` 및 `Axcheck.lean`을
통과했고 추가 공리는 `propext, Quot.sound` 이내다.
이 결과는 구체적 `f₀`와 명시한 회로류에 한정된다. K3 함수 81개 전체의
비용 분포와 일반 arity 명제는 여기서 형식화하지 않았다.

> **v0.4 아카이브 정합성 참고:** 본 패키지의 v0.4 활성 검증 스크립트(`verification/verify_gapb_all.py`, `replay_cand50.py`, `replay_crosscheck.py`, `upper_bound_W50_3gate.py`)는 **순수 Python 표준 라이브러리만** 사용한다(NumPy 미사용). `verification/kleene/`의 구판 보조 스크립트(`k3_emit.py`, `k3_matched.py`)가 원래 참조하던 외부 작업 디렉터리의 `b3.py`, `nu_igdg.npy`, `twogate.py`는 v0.4 배포본에 포함되지 않았으며, 해당 v0.3/v0.4 분리는 `lean/GapB/Kleene*.lean` 및 `verify_gapb_all.py`에서 독립 완결 검증된다.
