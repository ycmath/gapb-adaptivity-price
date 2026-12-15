import GapB.Wiring
import GapB.Kleene

/-!
# GapB.W50Upper — Exact `W50` specification, `dec_k(W50) = 1`, and 3-IG-gate upper bound
Defines `W50 : Fin 64 → D4` from `W50_mask = 11577628796297989324` (`verification/W50.txt`),
verifies exact table parity with `verification/W50_table.txt` and `upper_bound_W50_3gate.py`,
proves `dec_k(W50) = 1` (`W50_dec_ge_one`, `W50_dec_le_one`) inside the Lean kernel, and applies
`d4_join_extension` to build the constructive 3-IG-gate circuit `W50_three_IG_gate_circuit`
with explicit monotone, `P`-equivariant, extremal postprocessor `M_W50 : (Fin 6 → D4) → D4`.
-/

namespace GapB
open D4

/-- Exact 64-bit plus-rail mask of `W50` (`verification/W50.txt`). -/
def W50_mask : Nat := 11577628796297989324

/-- Pointwise knowledge order `≤_k` on `D4³ = Fin 64` (bitwise rail inclusion). -/
def rel64 (x z : Fin 64) : Bool := (x.val &&& z.val) == x.val

private def swap64Nat (n : Nat) : Nat :=
  (((n >>> 1) &&& 1) <<< 0) ||| ((n &&& 1) <<< 1) |||
  (((n >>> 3) &&& 1) <<< 2) ||| (((n >>> 2) &&& 1) <<< 3) |||
  (((n >>> 5) &&& 1) <<< 4) ||| (((n >>> 4) &&& 1) <<< 5)

/-- Rail-swap involution `s` on `D4³ = Fin 64` (`swap` of `upper_bound_W50_3gate.py`). -/
def s64 (x : Fin 64) : Fin 64 :=
  ⟨swap64Nat x.val % 64, Nat.mod_lt _ (by decide)⟩

/-- Coordinate projection `dv x i` on `D4³`: bit `2*i` is plus rail, bit `2*i + 1` is minus rail. -/
def dv (x : Fin 64) (i : Fin 3) : D4 :=
  (x.val.testBit (2 * i.val), x.val.testBit (2 * i.val + 1))

/-- Exact `W50 : Fin 64 → D4` encoded by `W50_mask` (`(testBit x, testBit (s x))`). -/
def W50 (x : Fin 64) : D4 :=
  (W50_mask.testBit x.val, W50_mask.testBit (s64 x).val)

private def listAt {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: as, n + 1, d => listAt as n d

private def W50_table_list : List Nat :=
  [0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3,
   0, 2, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1,
   0, 2, 1, 3, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2,
   0, 2, 1, 3, 0, 1, 0, 1, 0, 0, 2, 2, 0, 1, 2, 3]

theorem W50_table_parity : ∀ x : Fin 64, W50 x = dc (listAt W50_table_list x.val 0) := by
  decide

theorem s64_invol : ∀ x : Fin 64, s64 (s64 x) = x := by decide
theorem rel64_refl : ∀ x : Fin 64, rel64 x x = true := by decide
private theorem dv_of_rel64 :
    ∀ x y : Fin 64, rel64 x y = true → ∀ j : Fin 3, le (dv x j) (dv y j) = true := by
  decide

private theorem rel64_of_dv :
    ∀ x y : Fin 64, (∀ j : Fin 3, le (dv x j) (dv y j) = true) → rel64 x y = true := by
  decide

theorem rel64_trans : ∀ x y z : Fin 64, rel64 x y = true → rel64 y z = true → rel64 x z = true := by
  intro x y z hxy hyz
  exact rel64_of_dv x z (fun j =>
    le_trans' _ _ _ (dv_of_rel64 x y hxy j) (dv_of_rel64 y z hyz j))

private theorem dv_bot : ∀ x : Fin 64, (∀ j : Fin 3, dv x j = U) → x = 0 := by decide
theorem dv_s64 : ∀ x : Fin 64, ∀ i : Fin 3, dv (s64 x) i = P (dv x i) := by decide

theorem W50_equiv : ∀ x : Fin 64, W50 (s64 x) = P (W50 x) := by decide
theorem W50_extrema : W50 0 = U ∧ W50 63 = C := by decide

/-- Witness pair proving `dec_k(W50) ≥ 1`: `(TUU, TTT)` decreases from `F` to `T`. -/
theorem W50_dec_ge_one : ∃ y z : Fin 64, rel64 y z = true ∧ le (W50 y) (W50 z) = false :=
  ⟨1, 21, by decide⟩

/-! ## Kernel proof of `dec_k(W50) ≤ 1` -/

private def decBefore (b : Fin 64) : Bool :=
  (List.finRange 64).any (fun a => rel64 a b && !le (W50 a) (W50 b))

private def decAfter (c : Fin 64) : Bool :=
  (List.finRange 64).any (fun d => rel64 c d && !le (W50 c) (W50 d))

private def decBeforeList : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, true, true, true, false, true, true, true, false, true, true, true,
   false, false, false, false, false, true, true, true, false, true, true, true, false, true, true, true,
   false, false, false, false, false, true, true, true, false, true, true, true, false, true, true, false]

private def decAfterList : List Bool :=
  [false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true,
   false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false,
   false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false,
   false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false]

private theorem decBefore_eq : ∀ b : Fin 64, decBefore b = listAt decBeforeList b.val false := by decide
private theorem decAfter_eq : ∀ c : Fin 64, decAfter c = listAt decAfterList c.val false := by decide
private theorem no_dec_link :
    ∀ b c : Fin 64, rel64 b c = true →
      !(listAt decBeforeList b.val false && listAt decAfterList c.val false) = true := by decide

private theorem decBefore_of_pair {a b : Fin 64}
    (hab : rel64 a b = true) (hdec : le (W50 a) (W50 b) = false) :
    decBefore b = true := by
  simp only [decBefore, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  exact ⟨a, hab, by simp [hdec]⟩

private theorem decAfter_of_pair {c d : Fin 64}
    (hcd : rel64 c d = true) (hdec : le (W50 c) (W50 d) = false) :
    decAfter c = true := by
  simp only [decAfter, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  exact ⟨d, hcd, by simp [hdec]⟩

/-- No `≤_k`-chain `a ≤ b ≤ c ≤ d` in `D4³` can drop `W50` twice. -/
theorem W50_no_two_decreases (a b c d : Fin 64)
    (hab : rel64 a b = true) (hbc : rel64 b c = true) (hcd : rel64 c d = true)
    (h1 : le (W50 a) (W50 b) = false) (h2 : le (W50 c) (W50 d) = false) : False := by
  have hb := decBefore_of_pair hab h1
  have hc := decAfter_of_pair hcd h2
  rw [decBefore_eq] at hb
  rw [decAfter_eq] at hc
  have hn := no_dec_link b c hbc
  rw [hb, hc] at hn
  exact absurd hn (by decide)

/-- Inductive `≤_k`-chains on `Fin 64`. -/
inductive Rel64Chain : List (Fin 64) → Prop
  | nil : Rel64Chain []
  | single (x : Fin 64) : Rel64Chain [x]
  | cons {x y : Fin 64} {xs : List (Fin 64)} :
      rel64 x y = true → Rel64Chain (y :: xs) → Rel64Chain (x :: y :: xs)

/-- Number of non-monotone steps along a chain `xs : List (Fin 64)`. -/
def chainDecreases (f : Fin 64 → D4) : List (Fin 64) → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if le (f x) (f y) = true then 0 else 1) + chainDecreases f (y :: xs)

private theorem rel64Chain_first_dec {a : Fin 64} {xs : List (Fin 64)}
    (hc : Rel64Chain (a :: xs)) (hd : 1 ≤ chainDecreases W50 (a :: xs)) :
    ∃ c d : Fin 64, rel64 a c = true ∧ rel64 c d = true ∧ le (W50 c) (W50 d) = false := by
  induction xs generalizing a with
  | nil => simp [chainDecreases] at hd
  | cons b ys ih =>
    cases hc with
    | cons hab htail =>
      by_cases hstep : le (W50 a) (W50 b) = true
      · have hd' : 1 ≤ chainDecreases W50 (b :: ys) := by
          simpa [chainDecreases, hstep] using hd
        rcases ih htail hd' with ⟨c, d, hbc, hcd, hcd_dec⟩
        exact ⟨c, d, rel64_trans a b c hab hbc, hcd, hcd_dec⟩
      · have hfalse : le (W50 a) (W50 b) = false := Bool.eq_false_iff.2 hstep
        exact ⟨a, b, rel64_refl a, hab, hfalse⟩

private theorem rel64Chain_dec_le_one_aux :
    ∀ xs : List (Fin 64), Rel64Chain xs → chainDecreases W50 xs ≤ 1 := by
  intro xs hc
  induction hc with
  | nil => simp [chainDecreases]
  | @single x => simp [chainDecreases]
  | @cons x y ys hxy htail ih =>
    by_cases hstep : le (W50 x) (W50 y) = true
    · simpa [chainDecreases, hstep] using ih
    · have hfalse : le (W50 x) (W50 y) = false := Bool.eq_false_iff.2 hstep
      have hzero : chainDecreases W50 (y :: ys) = 0 := by
        cases hpos : chainDecreases W50 (y :: ys) with
        | zero => rfl
        | succ k =>
          have hge : 1 ≤ chainDecreases W50 (y :: ys) := by omega
          rcases rel64Chain_first_dec htail hge with ⟨c, d, hyc, hcd, hdec2⟩
          exact False.elim (W50_no_two_decreases x y c d hxy hyc hcd hfalse hdec2)
      simp [chainDecreases, hstep, hzero]

/-- **`dec_k(W50) ≤ 1` in the Lean kernel:** every `≤_k`-chain drops `W50` at most once. -/
theorem W50_dec_le_one : ∀ xs : List (Fin 64), Rel64Chain xs → chainDecreases W50 xs ≤ 1 :=
  rel64Chain_dec_le_one_aux

/-! ## Constructive 3-IG-gate upper bound for `W50` -/

private def cWire (a : D4) : D4 := meet a (P a)

/-- Gate 1 `g₁` of `upper_bound_W50_3gate.py`: `P(v₁) ∧ c₂ ∧ c₃`. -/
def g1_W50 (x : Fin 64) : D4 :=
  meet (P (dv x 0)) (meet (cWire (dv x 1)) (cWire (dv x 2)))

/-- Gate 2 `g₂` of `upper_bound_W50_3gate.py`: `P(v₂) ∧ c₃`. -/
def g2_W50 (x : Fin 64) : D4 :=
  meet (P (dv x 1)) (cWire (dv x 2))

/-- Shared `hmax` input for Gates 1 and 2: `U` at `⊥ = 0` and `C` elsewhere. -/
def hmax_W50 (x : Fin 64) : D4 :=
  join (join (dv x 0) (P (dv x 0)))
       (join (join (dv x 1) (P (dv x 1))) (join (dv x 2) (P (dv x 2))))

theorem hmax_W50_eq_if : ∀ x : Fin 64, hmax_W50 x = if x.val == 0 then U else C := by decide

private def g3_W50_list : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
   0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]

private def h3_W50_list : List Nat :=
  [0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3,
   0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3,
   0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3,
   0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]

/-- Gate 3 inputs `(g₃, h₃)` of `upper_bound_W50_3gate.py`. -/
def g3_W50 (x : Fin 64) : D4 := dc (listAt g3_W50_list x.val 0)
def h3_W50 (x : Fin 64) : D4 := dc (listAt h3_W50_list x.val 0)

/-- Outputs of the 3 `IG` gates on `x : Fin 64`. -/
def r1_W50 (x : Fin 64) : D4 := IG (g1_W50 x) (hmax_W50 x)
def r2_W50 (x : Fin 64) : D4 := IG (g2_W50 x) (hmax_W50 x)
def r3_W50 (x : Fin 64) : D4 := IG (g3_W50 x) (h3_W50 x)

/-- Preorder refined after Gates 1–2 and after Gates 1–3. -/
def rel12_W50 (x z : Fin 64) : Bool :=
  rel64 x z && le (r1_W50 x) (r1_W50 z) && le (r2_W50 x) (r2_W50 z)

def rel123_W50 (x z : Fin 64) : Bool :=
  rel12_W50 x z && le (r3_W50 x) (r3_W50 z)

/-- Preservation form of the 3-IG-gate realisation of `W50`. -/
theorem W50_three_IG_gate_pres :
    (∀ x z : Fin 64, rel64 x z = true →
      le (g1_W50 x) (g1_W50 z) = true ∧ le (g2_W50 x) (g2_W50 z) = true ∧
      le (hmax_W50 x) (hmax_W50 z) = true) ∧
    (∀ x z : Fin 64, rel12_W50 x z = true →
      le (g3_W50 x) (g3_W50 z) = true ∧ le (h3_W50 x) (h3_W50 z) = true) ∧
    (∀ x : Fin 64,
      g1_W50 (s64 x) = P (g1_W50 x) ∧ g2_W50 (s64 x) = P (g2_W50 x) ∧
      hmax_W50 (s64 x) = P (hmax_W50 x) ∧
      g3_W50 (s64 x) = P (g3_W50 x) ∧ h3_W50 (s64 x) = P (h3_W50 x)) ∧
    (g1_W50 0 = U ∧ g2_W50 0 = U ∧ hmax_W50 0 = U ∧ g3_W50 0 = U ∧ h3_W50 0 = U) ∧
    (g1_W50 63 = C ∧ g2_W50 63 = C ∧ hmax_W50 63 = C ∧ g3_W50 63 = C ∧ h3_W50 63 = C) ∧
    (∀ x z : Fin 64, rel123_W50 x z = true → le (W50 x) (W50 z) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 5-wire intermediate tuple `(v₁, v₂, v₃, r₁, r₂)` feeding Gate 3's `G`-combiners. -/
def w12_W50 (x : Fin 64) : Fin 5 → D4
  | ⟨0, _⟩ => dv x 0
  | ⟨1, _⟩ => dv x 1
  | ⟨2, _⟩ => dv x 2
  | ⟨3, _⟩ => r1_W50 x
  | ⟨4, _⟩ => r2_W50 x

/-- 6-wire tuple `(v₁, v₂, v₃, r₁, r₂, r₃)` feeding the final postprocessor `M_W50`. -/
def w_W50 (x : Fin 64) : Fin 6 → D4
  | ⟨0, _⟩ => dv x 0
  | ⟨1, _⟩ => dv x 1
  | ⟨2, _⟩ => dv x 2
  | ⟨3, _⟩ => r1_W50 x
  | ⟨4, _⟩ => r2_W50 x
  | ⟨5, _⟩ => r3_W50 x

/-- Constructive `G`-combiners for Gate 3 inputs from `(v₁, v₂, v₃, r₁, r₂)`. -/
def g3_wire_W50 : (Fin 5 → D4) → D4 := joinExt g3_W50 w12_W50
def h3_wire_W50 : (Fin 5 → D4) → D4 := joinExt h3_W50 w12_W50

/-- Constructive monotone, `P`-equivariant, extremal postprocessor `M_W50 : (Fin 6 → D4) → D4`
computing `W50` from `(v₁, v₂, v₃, r₁, r₂, r₃)` via `joinExt`. -/
def M_W50 : (Fin 6 → D4) → D4 := joinExt W50 w_W50

private theorem w12_W50_equiv : ∀ x : Fin 64, ∀ j : Fin 5, w12_W50 (s64 x) j = P (w12_W50 x j) := by
  decide
private theorem w12_W50_le_rel12 (x y : Fin 64)
    (h : ∀ j : Fin 5, le (w12_W50 x j) (w12_W50 y j) = true) : rel12_W50 x y = true := by
  have hdv : ∀ j : Fin 3, le (dv x j) (dv y j) = true := by
    intro j
    rcases j with ⟨_ | _ | _ | k, hk⟩
    · exact h 0
    · exact h 1
    · exact h 2
    · omega
  have hrel : rel64 x y = true := rel64_of_dv x y hdv
  have h1 : le (r1_W50 x) (r1_W50 y) = true := h 3
  have h2 : le (r2_W50 x) (r2_W50 y) = true := h 4
  simp [rel12_W50, hrel, h1, h2]

private theorem w12_W50_bot (x : Fin 64) (h : ∀ j : Fin 5, w12_W50 x j = U) : x = 0 := by
  apply dv_bot x
  intro j
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · exact h 0
  · exact h 1
  · exact h 2
  · omega

private theorem w_W50_equiv : ∀ x : Fin 64, ∀ j : Fin 6, w_W50 (s64 x) j = P (w_W50 x j) := by
  decide
private theorem w_W50_le_rel123 (x y : Fin 64)
    (h : ∀ j : Fin 6, le (w_W50 x j) (w_W50 y j) = true) : rel123_W50 x y = true := by
  have hw12 : ∀ j : Fin 5, le (w12_W50 x j) (w12_W50 y j) = true := by
    intro j
    rcases j with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · omega
  have h12 : rel12_W50 x y = true := w12_W50_le_rel12 x y hw12
  have h3 : le (r3_W50 x) (r3_W50 y) = true := h 5
  simp [rel123_W50, h12, h3]

private theorem w_W50_bot (x : Fin 64) (h : ∀ j : Fin 6, w_W50 x j = U) : x = 0 := by
  apply dv_bot x
  intro j
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · exact h 0
  · exact h 1
  · exact h 2
  · omega

/-- **Constructive 3-IG-gate circuit realisation of `W50`.**
Obtained by applying `d4_join_extension` to `(v₁, v₂, v₃, r₁, r₂, r₃)` (and to `(v₁, v₂, v₃, r₁, r₂)`
for Gate 3 wires `g3_wire_W50, h3_wire_W50`), giving explicit `G`-wires and monotone, `P`-equivariant,
extremal `M_W50 : (Fin 6 → D4) → D4` realising `W50` in 3 `IG` gates. -/
theorem W50_three_IG_gate_circuit :
    (∀ x : Fin 64, M_W50 (w_W50 x) = W50 x) ∧
    (∀ u v : Fin 6 → D4, (∀ j : Fin 6, le (u j) (v j) = true) →
      le (M_W50 u) (M_W50 v) = true) ∧
    (∀ v : Fin 6 → D4, M_W50 (fun j => P (v j)) = P (M_W50 v)) ∧
    M_W50 (fun _ => U) = U ∧
    M_W50 (fun _ => C) = C ∧
    (∀ x : Fin 64, g3_wire_W50 (w12_W50 x) = g3_W50 x ∧ h3_wire_W50 (w12_W50 x) = h3_W50 x) := by
  have hM := d4_join_extension s64 W50 w_W50 W50_equiv w_W50_equiv
    (fun x y h => W50_three_IG_gate_pres.2.2.2.2.2 x y (w_W50_le_rel123 x y h))
    (fun x h => by rw [w_W50_bot x h]; exact W50_extrema.1)
    ⟨63, W50_extrema.2⟩
  have hg3 := d4_join_extension s64 g3_W50 w12_W50
    (fun x => W50_three_IG_gate_pres.2.2.1 x |>.2.2.2.1) w12_W50_equiv
    (fun x y h => (W50_three_IG_gate_pres.2.1 x y (w12_W50_le_rel12 x y h)).1)
    (fun x h => by rw [w12_W50_bot x h]; exact W50_three_IG_gate_pres.2.2.2.1.2.2.2.1)
    ⟨63, W50_three_IG_gate_pres.2.2.2.2.1.2.2.2.1⟩
  have hh3 := d4_join_extension s64 h3_W50 w12_W50
    (fun x => W50_three_IG_gate_pres.2.2.1 x |>.2.2.2.2) w12_W50_equiv
    (fun x y h => (W50_three_IG_gate_pres.2.1 x y (w12_W50_le_rel12 x y h)).2)
    (fun x h => by rw [w12_W50_bot x h]; exact W50_three_IG_gate_pres.2.2.2.1.2.2.2.2)
    ⟨63, W50_three_IG_gate_pres.2.2.2.2.1.2.2.2.2⟩
  exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2, fun x => ⟨hg3.1 x, hh3.1 x⟩⟩

end GapB
