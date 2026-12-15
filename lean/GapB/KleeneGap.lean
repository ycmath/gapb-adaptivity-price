import GapB.KleeneComplete

/-!
# GapB.KleeneGap — Resolution of `CAR-O04` (`H-3`) for all `n = m + 3 ≥ 3`
Separates 1-gate Kleene preservation (`K3Preservation`) from 1-gate Kleene circuits (`K3OneGateCircuitN`)
across every arity `n = m + 3 ≥ 3` cleanly inside core Lean 4 (zero `Classical.choice`, zero `sorry`):
* Target `fH3 m x = (IG (x 0) (x 1) ⊓ IG (x 1) (x 0)) ⊓ ⋀_{i ≤ m} (x (i + 2) ⊔ P (x (i + 2)))`
* All `m + 3` coordinates are essential on `K3^{m+3}` (`fH3_essential`).
* `fH3_one_gate_K3_preservation`: 1-gate `K3` preservation witness `(gH3, hH3)` holds for all `m`.
* `fH3_one_gate_D4_circuit_C_free_gate`: `(gH3, hH3, M_D_H3)` computes `fH3 m` with `C`-free gate
  inputs and output across all of `K3^{m+3}`, yet `M_D_H3` outputs `C` at an off-graph `K3^{m+4}` point.
* `fH3_every_one_gate_postprocessor_routes_through_C`: EVERY monotone `D4`-postprocessor realising
  `fH3 m` from ANY 1-gate `K3` `IG`-circuit must output `C` at an off-graph `K3^{m+4}` point.
* `fH3_no_one_gate_K3_circuit`: `κ ≥ 2` for every `m`.
* `fH3_two_gate_K3_circuit`: constructive 2-gate `K3`-preserving circuit (`κ = 2`) for every `m`.
* `car_o04_preservation_circuit_gap`: headline all-`m` separation theorem.
-/

namespace GapB
open D4

private theorem isK3_U : isK3 U = true := rfl
private theorem isK3_T : isK3 T = true := rfl
private theorem isK3_F : isK3 F = true := rfl
private theorem isK3_P : ∀ a : D4, isK3 (P a) = isK3 a := by decide
private theorem isK3_meet_left : ∀ a b : D4, isK3 a = true → isK3 (meet a b) = true := by decide
private theorem isK3_meet_right : ∀ a b : D4, isK3 b = true → isK3 (meet a b) = true := by decide
private theorem isK3_IG : ∀ a b : D4, isK3 a = true → isK3 b = true → isK3 (IG a b) = true := by decide
private theorem isK3_ne_C : ∀ a : D4, isK3 a = true → a ≠ C := by decide
private theorem meet_P : ∀ a b : D4, meet (P a) (P b) = P (meet a b) := by decide
private theorem join_P : ∀ a b : D4, join (P a) (P b) = P (join a b) := by decide
private theorem meet_assoc : ∀ a b c : D4, meet (meet a b) c = meet a (meet b c) := by decide
private theorem meet_idem : ∀ a : D4, meet a a = a := by decide
private theorem meet_mono : ∀ a b c d : D4, le a b = true → le c d = true →
    le (meet a c) (meet b d) = true := by decide
private theorem join_mono : ∀ a b c d : D4, le a b = true → le c d = true →
    le (join a c) (join b d) = true := by decide
private theorem meet_C_left : ∀ a : D4, meet C a = a := by decide
private theorem meet_C_right : ∀ a : D4, meet a C = a := by decide
private theorem meet_U_right : ∀ a : D4, meet a U = U := by decide
private theorem meet_U_left : ∀ a : D4, meet U a = U := by decide
private theorem le_above_T_F : ∀ d : D4, le T d = true → le F d = true → d = C := by decide
private theorem T_ne_U : T ≠ U := by decide

private theorem fin_val_0 (k : Nat) : (0 : Fin (k + 3)).1 = 0 := rfl
private theorem fin_val_1 (k : Nat) : (1 : Fin (k + 3)).1 = 1 :=
  Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ (k + 1)))
private theorem fin_val_2 (k : Nat) : (2 : Fin (k + 3)).1 = 2 :=
  Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k)))

/-- Constructive subtype of `K3`-valued input vectors `K3^k ⊆ D4^k`. -/
abbrev K3Vec (k : Nat) : Type := {x : Fin k → D4 // ∀ j : Fin k, isK3 (x j) = true}

/-- Pointwise knowledge order `≤_k` on `K3Vec k`. -/
def relK3Vec {k : Nat} (x y : K3Vec k) : Prop :=
  ∀ j : Fin k, le (x.1 j) (y.1 j) = true

/-- Rail-swap involution `s` on `K3Vec k`. -/
def sK3Vec {k : Nat} (x : K3Vec k) : K3Vec k :=
  ⟨fun j => P (x.1 j), fun j => by rw [isK3_P]; exact x.2 j⟩

/-- Appends one wire value `r` to `x : Fin k → D4`, producing `Fin (k + 1) → D4`. -/
def snocVec {k : Nat} (x : Fin k → D4) (r : D4) (j : Fin (k + 1)) : D4 :=
  if h : j.1 < k then x ⟨j.1, h⟩ else r

/-- Drops the last wire from `v : Fin (k + 1) → D4`. -/
def initVec {k : Nat} (v : Fin (k + 1) → D4) (j : Fin k) : D4 :=
  v ⟨j.1, Nat.lt_succ_of_lt j.2⟩

/-- Appends two gate outputs `(r₁, r₂)` to `x : Fin k → D4`. -/
def snoc2Vec {k : Nat} (x : Fin k → D4) (r₁ r₂ : D4) : Fin (k + 2) → D4 :=
  snocVec (snocVec x r₁) r₂

private theorem snocVec_at_lt {k : Nat} (x : Fin k → D4) (r : D4)
    (j : Fin (k + 1)) (hj : j.1 < k) :
    snocVec x r j = x ⟨j.1, hj⟩ := by
  simp [snocVec, hj]

private theorem snocVec_at_last {k : Nat} (x : Fin k → D4) (r : D4) :
    snocVec x r ⟨k, Nat.lt_succ_self k⟩ = r := by
  simp [snocVec]

private theorem initVec_snocVec {k : Nat} (x : Fin k → D4) (r : D4) :
    initVec (snocVec x r) = x := by
  funext j
  simp [initVec, snocVec, j.2]

/-- `K3` two-source abstaining merge `IG(a, b) ⊓ IG(b, a)` (coincides with `f0` on `K3²`). -/
def mergeZero (a b : D4) : D4 := meet (IG a b) (IG b a)

/-- Split detector `a ⊔ P a`: equals `U` at `U` and `C` on `{T, F, C}`. -/
def splitD4 (a : D4) : D4 := join a (P a)

/-- Inductive conjunction `⋀_{i < r} splitD4 (g i)`. -/
def tailPrefix (g : Nat → D4) : Nat → D4
  | 0 => C
  | r + 1 => meet (tailPrefix g r) (splitD4 (g r))

/-- Conjunction over all tail coordinates `x 2, ..., x (m + 2)` (`m + 1` factors). -/
def tailSplit (m : Nat) (x : Fin (m + 3) → D4) : D4 :=
  tailPrefix (fun i => if _ : i < m + 1 then x ⟨i + 2, by omega⟩ else C) (m + 1)

/-- All-`m` family `fH3 m : D4^{m+3} → D4` separating `K3` preservation from `K3` circuit cost. -/
def fH3 (m : Nat) (x : Fin (m + 3) → D4) : D4 :=
  meet (mergeZero (x 0) (x 1)) (tailSplit m x)

private theorem splitD4_P : ∀ a : D4, splitD4 (P a) = P (splitD4 a) := by decide
private theorem splitD4_U : splitD4 U = U := by decide
private theorem splitD4_C : splitD4 C = C := by decide
private theorem splitD4_mono {a b : D4} (hab : le a b = true) :
    le (splitD4 a) (splitD4 b) = true :=
  join_mono _ _ _ _ hab (P_mono a b hab)

private theorem tailPrefix_P (g : Nat → D4) (r : Nat) :
    tailPrefix (fun i => P (g i)) r = P (tailPrefix g r) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [tailPrefix, ih, splitD4_P, meet_P]

private theorem tailPrefix_mono {g₁ g₂ : Nat → D4} (r : Nat)
    (h : ∀ i, i < r → le (g₁ i) (g₂ i) = true) :
    le (tailPrefix g₁ r) (tailPrefix g₂ r) = true := by
  induction r with
  | zero => exact le_refl' C
  | succ r ih =>
    simp only [tailPrefix]
    exact meet_mono _ _ _ _
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (splitD4_mono (h r (Nat.lt_succ_self r)))

private theorem splitD4_C_of_ne_U : ∀ a : D4, isK3 a = true → a ≠ U → splitD4 a = C := by decide

private theorem tailPrefix_C_of_all {g : Nat → D4} (r : Nat)
    (h : ∀ i, i < r → isK3 (g i) = true ∧ g i ≠ U) :
    tailPrefix g r = C := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hsp := splitD4_C_of_ne_U _ (h r (Nat.lt_succ_self r)).1 (h r (Nat.lt_succ_self r)).2
    simp only [tailPrefix, hprev, hsp, meet_C_right]

private theorem tailPrefix_U_of_hit {g : Nat → D4} {r i : Nat} (hi : i < r) (hU : g i = U) :
    tailPrefix g r = U := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases heq : i = r
    · subst heq
      simp only [tailPrefix, hU, splitD4_U, meet_U_right]
    · have hi' : i < r := by omega
      simp only [tailPrefix, ih hi', meet_U_left]

private theorem tailPrefix_top (r : Nat) : tailPrefix (fun _ => C) r = C := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [tailPrefix, ih, splitD4_C, meet_C_right]

private theorem tailPrefix_absorb_zero (g : Nat → D4) (r : Nat) :
    meet (splitD4 (g 0)) (tailPrefix g (r + 1)) = tailPrefix g (r + 1) := by
  induction r with
  | zero =>
    simp only [tailPrefix, meet_C_left, meet_idem]
  | succ r ih =>
    change meet (splitD4 (g 0)) (meet (tailPrefix g (r + 1)) (splitD4 (g (r + 1)))) =
      meet (tailPrefix g (r + 1)) (splitD4 (g (r + 1)))
    rw [← meet_assoc, ih]

private theorem tailSplit_P (m : Nat) (x : Fin (m + 3) → D4) :
    tailSplit m (fun j => P (x j)) = P (tailSplit m x) := by
  unfold tailSplit
  have heq : (fun i => if _ : i < m + 1 then P (x ⟨i + 2, by omega⟩) else C) =
      fun i => P (if _ : i < m + 1 then x ⟨i + 2, by omega⟩ else C) := by
    funext i
    by_cases hi : i < m + 1
    · simp [hi]
    · simp [hi, P, C]
  rw [heq, tailPrefix_P]

private theorem tailSplit_mono (m : Nat) {x y : Fin (m + 3) → D4}
    (h : ∀ j : Fin (m + 3), le (x j) (y j) = true) :
    le (tailSplit m x) (tailSplit m y) = true := by
  unfold tailSplit
  apply tailPrefix_mono
  intro i hi
  simp only [hi, dite_true]
  exact h ⟨i + 2, by omega⟩

private theorem tailSplit_cases (m : Nat) (x : K3Vec (m + 3)) :
    (tailSplit m x.1 = U ∧ ∃ i : Fin (m + 1), x.1 ⟨i.1 + 2, by omega⟩ = U) ∨
    (tailSplit m x.1 = C ∧ ∀ i : Fin (m + 1), x.1 ⟨i.1 + 2, by omega⟩ ≠ U) := by
  by_cases hU : ∃ i : Fin (m + 1), x.1 ⟨i.1 + 2, by omega⟩ = U
  · left
    rcases hU with ⟨i, hi⟩
    refine ⟨?_, ⟨i, hi⟩⟩
    unfold tailSplit
    exact tailPrefix_U_of_hit i.2 (by simp [i.2, hi])
  · right
    have hno : ∀ i : Fin (m + 1), x.1 ⟨i.1 + 2, by omega⟩ ≠ U := by
      intro i heq; exact hU ⟨i, heq⟩
    refine ⟨?_, hno⟩
    unfold tailSplit
    apply tailPrefix_C_of_all
    intro i hi
    simp only [hi, dite_true]
    exact ⟨x.2 ⟨i + 2, by omega⟩, hno ⟨i, hi⟩⟩

private theorem tailSplit_bot (m : Nat) : tailSplit m (fun _ => U) = U := by
  unfold tailSplit
  exact tailPrefix_U_of_hit (Nat.zero_lt_succ m) (by simp)

private theorem tailSplit_top (m : Nat) : tailSplit m (fun _ => C) = C := by
  unfold tailSplit
  have heq : (fun i => if _ : i < m + 1 then C else C) = fun _ => C := by
    funext i; split <;> rfl
  rw [heq, tailPrefix_top]

private theorem tailSplit_absorb_two (m : Nat) (x : Fin (m + 3) → D4) :
    meet (splitD4 (x 2)) (tailSplit m x) = tailSplit m x := by
  unfold tailSplit
  have h := tailPrefix_absorb_zero (fun i => if _ : i < m + 1 then x ⟨i + 2, by omega⟩ else C) m
  have h2 : (⟨2, by omega⟩ : Fin (m + 3)) = (2 : Fin (m + 3)) :=
    Fin.ext (fin_val_2 m).symm
  have h0 : (if _ : 0 < m + 1 then x ⟨0 + 2, by omega⟩ else C) = x 2 := by
    simp only [Nat.zero_lt_succ, dite_true, Nat.zero_add]
    exact congrArg x h2
  rw [h0] at h
  exact h

/-- **`fH3_isK3`:** `fH3 m` is `K3`-valued on all of `K3^{m+3}`. -/
theorem fH3_isK3 (m : Nat) (x : K3Vec (m + 3)) : isK3 (fH3 m x.1) = true := by
  have hm : isK3 (mergeZero (x.1 0) (x.1 1)) = true := by
    simp only [mergeZero]
    exact isK3_meet_left _ _ (isK3_IG _ _ (x.2 0) (x.2 1))
  exact isK3_meet_left _ _ hm

private theorem mergeZero_P : ∀ a b : D4, mergeZero (P a) (P b) = P (mergeZero a b) := by decide

/-- **`fH3_equiv`:** `fH3 m` is `P`-equivariant on all of `D4^{m+3}`. -/
theorem fH3_equiv (m : Nat) (x : Fin (m + 3) → D4) :
    fH3 m (fun j => P (x j)) = P (fH3 m x) := by
  simp only [fH3, mergeZero_P, tailSplit_P, meet_P]

/-- **`fH3_bot`:** `fH3 m` preserves bottom `U`. -/
theorem fH3_bot (m : Nat) : fH3 m (fun _ => U) = U := by
  simp [fH3, mergeZero, IG, U, meet]

private def allTVec (m : Nat) : K3Vec (m + 3) :=
  ⟨fun _ => T, fun _ => isK3_T⟩

private def setK3Coord {m : Nat} (x : K3Vec (m + 3)) (j : Fin (m + 3)) (d : D4)
    (hd : isK3 d = true) : K3Vec (m + 3) :=
  ⟨fun i => if i = j then d else x.1 i, fun i => by
    by_cases h : i = j
    · simp only [h, ↓reduceIte, hd]
    · simp only [h, ↓reduceIte]; exact x.2 i⟩

private theorem setK3Coord_same {m : Nat} (x : K3Vec (m + 3)) (j : Fin (m + 3)) (d : D4)
    (hd : isK3 d = true) : (setK3Coord x j d hd).1 j = d := by
  simp only [setK3Coord, ↓reduceIte]

private theorem setK3Coord_ne {m : Nat} (x : K3Vec (m + 3)) {i j : Fin (m + 3)} (d : D4)
    (hd : isK3 d = true) (h : i ≠ j) : (setK3Coord x j d hd).1 i = x.1 i := by
  simp only [setK3Coord, h, ↓reduceIte]

private theorem tailSplit_allT (m : Nat) : tailSplit m (allTVec m).1 = C := by
  unfold tailSplit
  apply tailPrefix_C_of_all
  intro i hi
  simp only [hi, dite_true, allTVec]
  exact ⟨isK3_T, T_ne_U⟩

/-- **`fH3_essential`:** every coordinate `j : Fin (m + 3)` is essential for `fH3 m` on `K3^{m+3}`. -/
theorem fH3_essential (m : Nat) (j : Fin (m + 3)) :
    ∃ x y : K3Vec (m + 3),
      (∀ i : Fin (m + 3), i ≠ j → x.1 i = y.1 i) ∧ fH3 m x.1 ≠ fH3 m y.1 := by
  have hTT : mergeZero T T = T := by decide
  have hFT : mergeZero F T = U := by decide
  have hTF : mergeZero T F = U := by decide
  have hy_val : fH3 m (allTVec m).1 = T := by
    unfold fH3
    rw [tailSplit_allT m, meet_C_right]
    exact hTT
  rcases j with ⟨_ | _ | k, hk⟩
  · refine ⟨setK3Coord (allTVec m) ⟨0, hk⟩ F isK3_F, allTVec m,
      fun i hi => setK3Coord_ne (allTVec m) F isK3_F hi, ?_⟩
    have htail : tailSplit m (setK3Coord (allTVec m) ⟨0, hk⟩ F isK3_F).1 = C := by
      unfold tailSplit
      apply tailPrefix_C_of_all
      intro i hi
      have hne : (⟨i + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨0, hk⟩ := by
        intro heq; cases heq
      simp only [hi, dite_true]
      rw [setK3Coord_ne (allTVec m) F isK3_F hne]
      exact ⟨isK3_T, T_ne_U⟩
    have hx0 : (setK3Coord (allTVec m) ⟨0, hk⟩ F isK3_F).1 0 = F := by
      have h0 : (0 : Fin (m + 3)) = ⟨0, hk⟩ := Fin.ext (fin_val_0 m)
      rw [h0]; exact setK3Coord_same _ _ _ _
    have hx1 : (setK3Coord (allTVec m) ⟨0, hk⟩ F isK3_F).1 1 = T := by
      have hne : (1 : Fin (m + 3)) ≠ ⟨0, hk⟩ := by
        intro heq
        have := congrArg Fin.val heq
        rw [fin_val_1 m] at this
        dsimp at this; omega
      rw [setK3Coord_ne _ _ _ hne]; rfl
    rw [fH3, htail, meet_C_right, hx0, hx1, hFT, hy_val]
    exact T_ne_U.symm
  · refine ⟨setK3Coord (allTVec m) ⟨1, hk⟩ F isK3_F, allTVec m,
      fun i hi => setK3Coord_ne (allTVec m) F isK3_F hi, ?_⟩
    have htail : tailSplit m (setK3Coord (allTVec m) ⟨1, hk⟩ F isK3_F).1 = C := by
      unfold tailSplit
      apply tailPrefix_C_of_all
      intro i hi
      have hne : (⟨i + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨1, hk⟩ := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      simp only [hi, dite_true]
      rw [setK3Coord_ne (allTVec m) F isK3_F hne]
      exact ⟨isK3_T, T_ne_U⟩
    have hx0 : (setK3Coord (allTVec m) ⟨1, hk⟩ F isK3_F).1 0 = T := by
      have hne : (0 : Fin (m + 3)) ≠ ⟨1, hk⟩ := by
        intro heq
        have := congrArg Fin.val heq
        rw [fin_val_0 m] at this
        dsimp at this; omega
      rw [setK3Coord_ne _ _ _ hne]; rfl
    have hx1 : (setK3Coord (allTVec m) ⟨1, hk⟩ F isK3_F).1 1 = F := by
      have h1 : (1 : Fin (m + 3)) = ⟨1, hk⟩ := Fin.ext (fin_val_1 m)
      rw [h1]; exact setK3Coord_same _ _ _ _
    rw [fH3, htail, meet_C_right, hx0, hx1, hTF, hy_val]
    exact T_ne_U.symm
  · refine ⟨setK3Coord (allTVec m) ⟨k + 2, hk⟩ U isK3_U, allTVec m,
      fun i hi => setK3Coord_ne (allTVec m) U isK3_U hi, ?_⟩
    have htail : tailSplit m (setK3Coord (allTVec m) ⟨k + 2, hk⟩ U isK3_U).1 = U := by
      unfold tailSplit
      have hk' : k < m + 1 := by omega
      exact tailPrefix_U_of_hit hk' (by
        simp only [hk', dite_true]
        exact setK3Coord_same _ _ _ _)
    rw [fH3, htail, meet_U_right, hy_val]
    exact T_ne_U.symm

/-! ## Explicit 1-gate `K3` preservation witness and `C`-free-gate `D4` circuit -/

/-- First input wire of the 1-gate witness: `((x₀ ⊓ P x₁) ⊔ (P x₀ ⊓ x₁)) ⊓ x₂`. -/
def gH3 {m : Nat} (x : Fin (m + 3) → D4) : D4 :=
  meet (join (meet (x 0) (P (x 1))) (meet (P (x 0)) (x 1))) (x 2)

/-- Second input wire of the 1-gate witness: `(x₀ ⊔ P x₀ ⊔ x₁ ⊔ P x₁) ⊓ P x₂`. -/
def hH3 {m : Nat} (x : Fin (m + 3) → D4) : D4 :=
  meet (join (join (x 0) (P (x 0))) (join (x 1) (P (x 1)))) (P (x 2))

private def gH3Core (a b c : D4) : D4 :=
  meet (join (meet a (P b)) (meet (P a) b)) c

private def hH3Core (a b c : D4) : D4 :=
  meet (join (join a (P a)) (join b (P b))) (P c)

private theorem gH3Core_mono : ∀ a b c a' b' c' : D4,
    le a a' = true → le b b' = true → le c c' = true →
    le (gH3Core a b c) (gH3Core a' b' c') = true := by decide

private theorem hH3Core_mono : ∀ a b c a' b' c' : D4,
    le a a' = true → le b b' = true → le c c' = true →
    le (hH3Core a b c) (hH3Core a' b' c') = true := by decide

private theorem gH3Core_P : ∀ a b c : D4, gH3Core (P a) (P b) (P c) = P (gH3Core a b c) := by
  decide
private theorem hH3Core_P : ∀ a b c : D4, hH3Core (P a) (P b) (P c) = P (hH3Core a b c) := by
  decide
private theorem gH3Core_U : gH3Core U U U = U := by decide
private theorem hH3Core_U : hH3Core U U U = U := by decide
private theorem gH3Core_C : gH3Core C C C = C := by decide
private theorem hH3Core_C : hH3Core C C C = C := by decide

private theorem K3_le_eq_of_ne_U :
    ∀ a b : D4, isK3 a = true → isK3 b = true → a ≠ U → le a b = true → a = b := by decide

private theorem mergeZero_pres_core_bool :
    ∀ a₁ b₁ c₁ a₂ b₂ : D4,
      (isK3 a₁ && isK3 b₁ && isK3 c₁ && isK3 a₂ && isK3 b₂ && isR c₁ &&
       le a₁ a₂ && le b₁ b₂ &&
       le (IG (gH3Core a₁ b₁ c₁) (hH3Core a₁ b₁ c₁))
          (IG (gH3Core a₂ b₂ c₁) (hH3Core a₂ b₂ c₁))) = true →
      le (mergeZero a₁ b₁) (mergeZero a₂ b₂) = true := by decide

private theorem le_U_all : ∀ a : D4, le U a = true := by decide
private theorem le_U_eq_U : ∀ a : D4, le a U = true → a = U := by decide
private theorem isR_of_K3_ne_U : ∀ a : D4, isK3 a = true → a ≠ U → isR a = true := by decide

/-- **`fH3_one_gate_K3_preservation`:** for every `m : Nat`, `fH3 m` admits an explicit 1-gate
`K3` preservation witness `(gH3, hH3)` on `K3^{m+3}`. -/
theorem fH3_one_gate_K3_preservation (m : Nat) :
    K3Preservation relK3Vec sK3Vec (fun x : K3Vec (m + 3) => fH3 m x.1) := by
  refine ⟨fun x => gH3 x.1, fun x => hH3 x.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact isK3_meet_right _ _ (x.2 2)
  · intro x
    exact isK3_meet_right _ _ (by rw [isK3_P]; exact x.2 2)
  · intro x y hxy
    exact gH3Core_mono _ _ _ _ _ _ (hxy 0) (hxy 1) (hxy 2)
  · intro x y hxy
    exact hH3Core_mono _ _ _ _ _ _ (hxy 0) (hxy 1) (hxy 2)
  · intro x
    exact gH3Core_P (x.1 0) (x.1 1) (x.1 2)
  · intro x
    exact hH3Core_P (x.1 0) (x.1 1) (x.1 2)
  · intro y z hyz hgate
    rcases tailSplit_cases m y with ⟨hyU, _⟩ | ⟨hyC, hy_neU⟩
    · simp only [fH3, hyU, meet_U_right, le_U_all]
    · have hz_neU : ∀ i : Fin (m + 1), z.1 ⟨i.1 + 2, by omega⟩ ≠ U := by
        intro i hzU
        have hle := hyz ⟨i.1 + 2, by omega⟩
        rw [hzU] at hle
        exact hy_neU i (le_U_eq_U _ hle)
      have hzC : tailSplit m z.1 = C := by
        unfold tailSplit
        apply tailPrefix_C_of_all
        intro i hi
        simp only [hi, dite_true]
        exact ⟨z.2 ⟨i + 2, by omega⟩, hz_neU ⟨i, hi⟩⟩
      have hy2_eq : y.1 ⟨2, by omega⟩ = y.1 2 := congrArg y.1 (Fin.ext (fin_val_2 m).symm)
      have hy2_neU : y.1 2 ≠ U := by
        rw [← hy2_eq]
        exact hy_neU ⟨0, Nat.zero_lt_succ m⟩
      have h2eq : y.1 2 = z.1 2 :=
        K3_le_eq_of_ne_U (y.1 2) (z.1 2) (y.2 2) (z.2 2) hy2_neU (hyz 2)
      simp only [fH3, hyC, hzC, meet_C_right]
      have hgate' : le (IG (gH3Core (y.1 0) (y.1 1) (y.1 2)) (hH3Core (y.1 0) (y.1 1) (y.1 2)))
                       (IG (gH3Core (z.1 0) (z.1 1) (y.1 2)) (hH3Core (z.1 0) (z.1 1) (y.1 2))) = true := by
        simpa only [gH3, hH3, gH3Core, hH3Core, h2eq] using hgate
      have hc1 : isR (y.1 2) = true := isR_of_K3_ne_U (y.1 2) (y.2 2) hy2_neU
      exact mergeZero_pres_core_bool (y.1 0) (y.1 1) (y.1 2) (z.1 0) (z.1 1)
        (by
          rw [y.2 0, y.2 1, y.2 2, z.2 0, z.2 1, hc1, hyz 0, hyz 1, hgate']
          rfl)

/-- 4-wire kernel of the 1-gate `D4`-postprocessed circuit for `fH3 m`. -/
def M4_H3 (a b c r : D4) : D4 :=
  meet (join a b) (join (meet c (P r)) (meet (P c) r))

/-- Full monotone, `P`-equivariant, extremal `D4` postprocessor `M_D_H3 m : D4^{m+4} → D4`
computing `fH3 m` from `(x, IG(gH3 x, hH3 x))`. -/
def M_D_H3 (m : Nat) (v : Fin (m + 4) → D4) : D4 :=
  meet (M4_H3 (v 0) (v 1) (v 2) (v ⟨m + 3, Nat.lt_succ_self (m + 3)⟩))
       (tailSplit m (initVec v))

/-- Off-graph `K3^{m+4}` point `[T, F, T, ..., T, F]` where `M_D_H3 m` outputs `C`. -/
def uStar_H3 (m : Nat) (j : Fin (m + 4)) : D4 :=
  match m + 3 - j.1, j.1 with
  | 0, _ => F
  | _, 1 => F
  | _, _ => T

private theorem M4_H3_mono : ∀ a b c r a' b' c' r' : D4,
    le a a' = true → le b b' = true → le c c' = true → le r r' = true →
    le (M4_H3 a b c r) (M4_H3 a' b' c' r') = true := by decide

private theorem M4_H3_P : ∀ a b c r : D4,
    M4_H3 (P a) (P b) (P c) (P r) = P (M4_H3 a b c r) := by decide

private theorem M4_H3_U : M4_H3 U U U U = U := by decide
private theorem M4_H3_C : M4_H3 C C C C = C := by decide

private theorem M4_H3_matches : ∀ a b c : D4,
    isK3 a = true → isK3 b = true → isK3 c = true →
    M4_H3 a b c (IG (gH3Core a b c) (hH3Core a b c)) = meet (mergeZero a b) (splitD4 c) := by
  decide

private theorem uStar_H3_isK3 (m : Nat) (j : Fin (m + 4)) : isK3 (uStar_H3 m j) = true := by
  unfold uStar_H3
  split <;> rfl

private theorem uStar_H3_at_T (m k : Nat) (hk : k < m + 4) (h1 : k ≠ 1) (h2 : k ≠ m + 3) :
    uStar_H3 m ⟨k, hk⟩ = T := by
  have hm : ∃ d, m + 3 - k = d + 1 := ⟨m + 2 - k, by omega⟩
  rcases hm with ⟨d, hd⟩
  unfold uStar_H3
  dsimp only
  rw [hd]
  rcases k with _ | _ | k
  · rfl
  · exact absurd rfl h1
  · rfl

private theorem uStar_H3_zero (m : Nat) : uStar_H3 m 0 = T := by
  have h0 : (0 : Fin (m + 4)) = ⟨0, Nat.zero_lt_succ (m + 3)⟩ := Fin.ext (fin_val_0 (m + 1))
  rw [h0]
  exact uStar_H3_at_T m 0 _ (by decide) (by omega)

private theorem uStar_H3_one (m : Nat) : uStar_H3 m 1 = F := by
  have h1 : (1 : Fin (m + 4)) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ :=
    Fin.ext (fin_val_1 (m + 1))
  have hm : m + 3 - 1 = (m + 1) + 1 := by omega
  rw [h1]
  unfold uStar_H3
  dsimp only
  rw [hm]
  rfl

private theorem uStar_H3_two (m : Nat) : uStar_H3 m 2 = T := by
  have h2 : (2 : Fin (m + 4)) = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ :=
    Fin.ext (fin_val_2 (m + 1))
  rw [h2]
  exact uStar_H3_at_T m 2 _ (by decide) (by omega)

private theorem uStar_H3_last (m : Nat) :
    uStar_H3 m ⟨m + 3, Nat.lt_succ_self (m + 3)⟩ = F := by
  unfold uStar_H3
  dsimp only
  rw [Nat.sub_self (m + 3)]
  rfl

/-- **`fH3_one_gate_D4_circuit_C_free_gate`:** `(gH3, hH3, M_D_H3 m)` is an explicit 1-gate
`D4`-postprocessed circuit realizing `fH3 m` on `K3^{m+3}` whose gate inputs AND gate output
`IG (gH3 x) (hH3 x)` are completely `C`-free on `K3^{m+3}`, yet `M_D_H3 m` outputs `C` at the
explicit off-graph `K3^{m+4}` point `uStar_H3 m`. -/
theorem fH3_one_gate_D4_circuit_C_free_gate (m : Nat) :
    (∀ x y : Fin (m + 3) → D4, (∀ j, le (x j) (y j) = true) →
      le (gH3 x) (gH3 y) = true ∧ le (hH3 x) (hH3 y) = true) ∧
    (∀ x : Fin (m + 3) → D4,
      gH3 (fun j => P (x j)) = P (gH3 x) ∧ hH3 (fun j => P (x j)) = P (hH3 x)) ∧
    (@gH3 m (fun _ => U) = U ∧ @hH3 m (fun _ => U) = U ∧
      @gH3 m (fun _ => C) = C ∧ @hH3 m (fun _ => C) = C) ∧
    (∀ x : K3Vec (m + 3),
      gH3 x.1 ≠ C ∧ hH3 x.1 ≠ C ∧ IG (gH3 x.1) (hH3 x.1) ≠ C) ∧
    (∀ u v : Fin (m + 4) → D4, (∀ j, le (u j) (v j) = true) →
      le (M_D_H3 m u) (M_D_H3 m v) = true) ∧
    (∀ v : Fin (m + 4) → D4, M_D_H3 m (fun j => P (v j)) = P (M_D_H3 m v)) ∧
    (M_D_H3 m (fun _ => U) = U ∧ M_D_H3 m (fun _ => C) = C) ∧
    (∀ x : K3Vec (m + 3),
      M_D_H3 m (snocVec x.1 (IG (gH3 x.1) (hH3 x.1))) = fH3 m x.1) ∧
    ((∀ j : Fin (m + 4), isK3 (uStar_H3 m j) = true) ∧
      uStar_H3 m ⟨m + 3, Nat.lt_succ_self (m + 3)⟩ ≠
        IG (gH3 (initVec (uStar_H3 m))) (hH3 (initVec (uStar_H3 m))) ∧
      M_D_H3 m (uStar_H3 m) = C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ⟨gH3Core_mono _ _ _ _ _ _ (hxy 0) (hxy 1) (hxy 2),
           hH3Core_mono _ _ _ _ _ _ (hxy 0) (hxy 1) (hxy 2)⟩
  · intro x
    exact ⟨gH3Core_P (x 0) (x 1) (x 2), hH3Core_P (x 0) (x 1) (x 2)⟩
  · exact ⟨gH3Core_U, hH3Core_U, gH3Core_C, hH3Core_C⟩
  · intro x
    have hgK : isK3 (gH3 x.1) = true := isK3_meet_right _ _ (x.2 2)
    have hhK : isK3 (hH3 x.1) = true := isK3_meet_right _ _ (by rw [isK3_P]; exact x.2 2)
    have hrK : isK3 (IG (gH3 x.1) (hH3 x.1)) = true := isK3_IG _ _ hgK hhK
    exact ⟨isK3_ne_C _ hgK, isK3_ne_C _ hhK, isK3_ne_C _ hrK⟩
  · intro u v huv
    exact meet_mono _ _ _ _
      (M4_H3_mono _ _ _ _ _ _ _ _ (huv 0) (huv 1) (huv 2) (huv ⟨m + 3, Nat.lt_succ_self (m + 3)⟩))
      (tailSplit_mono m (fun j => huv ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
  · intro v
    unfold M_D_H3
    have hinit : initVec (fun j => P (v j)) = fun j => P (initVec v j) := rfl
    rw [hinit, M4_H3_P, tailSplit_P, meet_P]
  · refine ⟨?_, ?_⟩
    · have hiU : initVec (fun _ : Fin (m + 4) => U) = fun _ => U := rfl
      unfold M_D_H3
      rw [hiU, tailSplit_bot m, M4_H3_U, meet_U_right]
    · have hiC : initVec (fun _ : Fin (m + 4) => C) = fun _ => C := rfl
      unfold M_D_H3
      rw [hiC, tailSplit_top m, M4_H3_C, meet_C_right]
  · intro x
    let r := IG (gH3 x.1) (hH3 x.1)
    have h0 : snocVec x.1 r 0 = x.1 0 := by
      have hk0 : (0 : Fin (m + 4)).1 < m + 3 := by rw [fin_val_0 (m + 1)]; omega
      rw [snocVec_at_lt x.1 r 0 hk0]
      exact congrArg x.1 (Fin.ext (by rw [fin_val_0 (m + 1), fin_val_0 m]))
    have h1 : snocVec x.1 r 1 = x.1 1 := by
      have hk1 : (1 : Fin (m + 4)).1 < m + 3 := by rw [fin_val_1 (m + 1)]; omega
      rw [snocVec_at_lt x.1 r 1 hk1]
      exact congrArg x.1 (Fin.ext (by rw [fin_val_1 (m + 1), fin_val_1 m]))
    have h2 : snocVec x.1 r 2 = x.1 2 := by
      have hk2 : (2 : Fin (m + 4)).1 < m + 3 := by rw [fin_val_2 (m + 1)]; omega
      rw [snocVec_at_lt x.1 r 2 hk2]
      exact congrArg x.1 (Fin.ext (by rw [fin_val_2 (m + 1), fin_val_2 m]))
    have hlast : snocVec x.1 r ⟨m + 3, Nat.lt_succ_self (m + 3)⟩ = r :=
      snocVec_at_last x.1 r
    unfold M_D_H3
    change meet (M4_H3 (snocVec x.1 r 0) (snocVec x.1 r 1) (snocVec x.1 r 2)
      (snocVec x.1 r ⟨m + 3, Nat.lt_succ_self (m + 3)⟩)) (tailSplit m (initVec (snocVec x.1 r))) =
      fH3 m x.1
    rw [h0, h1, h2, hlast, initVec_snocVec]
    change meet (M4_H3 (x.1 0) (x.1 1) (x.1 2)
      (IG (gH3Core (x.1 0) (x.1 1) (x.1 2)) (hH3Core (x.1 0) (x.1 1) (x.1 2))))
      (tailSplit m x.1) = fH3 m x.1
    rw [M4_H3_matches (x.1 0) (x.1 1) (x.1 2) (x.2 0) (x.2 1) (x.2 2), meet_assoc,
        tailSplit_absorb_two m x.1]
    rfl
  · refine ⟨uStar_H3_isK3 m, ?_, ?_⟩
    · have h0 : initVec (uStar_H3 m) 0 = T := by
        have hz : (⟨(0 : Fin (m + 3)).1, Nat.lt_succ_of_lt (0 : Fin (m + 3)).2⟩ : Fin (m + 4)) = 0 :=
          Fin.ext (by rw [fin_val_0 m, fin_val_0 (m + 1)])
        change uStar_H3 m ⟨(0 : Fin (m + 3)).1, _⟩ = T
        rw [hz]
        exact uStar_H3_zero m
      have h1 : initVec (uStar_H3 m) 1 = F := by
        have ho : (⟨(1 : Fin (m + 3)).1, Nat.lt_succ_of_lt (1 : Fin (m + 3)).2⟩ : Fin (m + 4)) = 1 :=
          Fin.ext (by rw [fin_val_1 m, fin_val_1 (m + 1)])
        change uStar_H3 m ⟨(1 : Fin (m + 3)).1, _⟩ = F
        rw [ho]
        exact uStar_H3_one m
      have h2 : initVec (uStar_H3 m) 2 = T := by
        have ht : (⟨(2 : Fin (m + 3)).1, Nat.lt_succ_of_lt (2 : Fin (m + 3)).2⟩ : Fin (m + 4)) = 2 :=
          Fin.ext (by rw [fin_val_2 m, fin_val_2 (m + 1)])
        change uStar_H3 m ⟨(2 : Fin (m + 3)).1, _⟩ = T
        rw [ht]
        exact uStar_H3_two m
      have hlast : uStar_H3 m ⟨m + 3, Nat.lt_succ_self (m + 3)⟩ = F := uStar_H3_last m
      rw [gH3, hH3, h0, h1, h2, hlast]
      decide
    · have htail : tailSplit m (initVec (uStar_H3 m)) = C := by
        unfold tailSplit
        apply tailPrefix_C_of_all
        intro i hi
        simp only [hi, dite_true, initVec]
        refine ⟨uStar_H3_isK3 m ⟨i + 2, by omega⟩, ?_⟩
        rw [uStar_H3_at_T m (i + 2) (by omega) (by omega) (by omega)]
        exact T_ne_U
      unfold M_D_H3
      rw [uStar_H3_zero m, uStar_H3_one m, uStar_H3_two m, uStar_H3_last m, htail, meet_C_right]
      decide

/-! ## Universal 1-gate `C`-routing lower bound and 2-gate `K3` circuit (`κ = 2`) -/

/-- Monotone `D4` 1-gate `K3` `IG`-circuit class on `K3^{m+3}` (`M` arbitrary monotone `D4`-valued). -/
def K3OneGateD4CircuitN (m : Nat) (f : K3Vec (m + 3) → D4) : Prop :=
  ∃ (g h : K3Vec (m + 3) → D4) (M : K3Vec (m + 3) → D4 → D4),
    (∀ x, isK3 (g x) = true) ∧ (∀ x, isK3 (h x) = true) ∧
    (∀ x y, relK3Vec x y → le (g x) (g y) = true) ∧
    (∀ x y, relK3Vec x y → le (h x) (h y) = true) ∧
    (∀ x, g (sK3Vec x) = P (g x)) ∧ (∀ x, h (sK3Vec x) = P (h x)) ∧
    (∀ x y v w, relK3Vec x y → le v w = true → le (M x v) (M y w) = true) ∧
    (∀ x, M x (IG (g x) (h x)) = f x)

/-- Genuine 1-gate `K3` circuit class (`M` preserves `K3` on `K3^{m+4}`). -/
def K3OneGateCircuitN (m : Nat) (f : K3Vec (m + 3) → D4) : Prop :=
  ∃ (g h : K3Vec (m + 3) → D4) (M : K3Vec (m + 3) → D4 → D4),
    (∀ x, isK3 (g x) = true) ∧ (∀ x, isK3 (h x) = true) ∧
    (∀ x y, relK3Vec x y → le (g x) (g y) = true) ∧
    (∀ x y, relK3Vec x y → le (h x) (h y) = true) ∧
    (∀ x, g (sK3Vec x) = P (g x)) ∧ (∀ x, h (sK3Vec x) = P (h x)) ∧
    (∀ x y v w, relK3Vec x y → le v w = true → le (M x v) (M y w) = true) ∧
    (∀ x v, isK3 v = true → isK3 (M x v) = true) ∧
    (∀ x, M x (IG (g x) (h x)) = f x)

/-- Two parallel `K3` `IG`-gates with `G`-inputs extending to `D4^{m+3}` followed by a monotone,
`P`-equivariant, extremal, `K3`-preserving `D4` postprocessor `M : (Fin (m + 5) → D4) → D4`. -/
def K3TwoGateCircuitN (m : Nat) (f : K3Vec (m + 3) → D4) : Prop :=
  ∃ (g₁ h₁ g₂ h₂ : (Fin (m + 3) → D4) → D4) (M : (Fin (m + 5) → D4) → D4),
    (∀ x y : Fin (m + 3) → D4, (∀ j, le (x j) (y j) = true) →
      le (g₁ x) (g₁ y) = true ∧ le (h₁ x) (h₁ y) = true ∧
      le (g₂ x) (g₂ y) = true ∧ le (h₂ x) (h₂ y) = true) ∧
    (∀ x : Fin (m + 3) → D4,
      g₁ (fun j => P (x j)) = P (g₁ x) ∧ h₁ (fun j => P (x j)) = P (h₁ x) ∧
      g₂ (fun j => P (x j)) = P (g₂ x) ∧ h₂ (fun j => P (x j)) = P (h₂ x)) ∧
    (g₁ (fun _ => U) = U ∧ h₁ (fun _ => U) = U ∧ g₂ (fun _ => U) = U ∧ h₂ (fun _ => U) = U) ∧
    (g₁ (fun _ => C) = C ∧ h₁ (fun _ => C) = C ∧ g₂ (fun _ => C) = C ∧ h₂ (fun _ => C) = C) ∧
    (∀ x : K3Vec (m + 3),
      isK3 (g₁ x.1) = true ∧ isK3 (h₁ x.1) = true ∧
      isK3 (g₂ x.1) = true ∧ isK3 (h₂ x.1) = true) ∧
    (∀ u v : Fin (m + 5) → D4, (∀ j, le (u j) (v j) = true) → le (M u) (M v) = true) ∧
    (∀ u : Fin (m + 5) → D4, M (fun j => P (u j)) = P (M u)) ∧
    (∀ u : Fin (m + 5) → D4, (∀ j, isK3 (u j) = true) → isK3 (M u) = true) ∧
    (M (fun _ => U) = U ∧ M (fun _ => C) = C) ∧
    (∀ x : K3Vec (m + 3),
      M (snoc2Vec x.1 (IG (g₁ x.1) (h₁ x.1)) (IG (g₂ x.1) (h₂ x.1))) = f x)

private def mkH3Pt (m : Nat) (a b : D4) (ha : isK3 a = true) (hb : isK3 b = true) :
    K3Vec (m + 3) :=
  ⟨fun j => if j.1 = 0 then a else if j.1 = 1 then b else T,
   fun j => by
     by_cases h0 : j.1 = 0
     · simp only [h0, ↓reduceIte, ha]
     · by_cases h1 : j.1 = 1
       · simp [h1, hb]
       · simp [h0, h1, isK3_T]⟩

private theorem mkH3Pt_0 (m : Nat) (a b : D4) (ha : isK3 a = true) (hb : isK3 b = true) :
    (mkH3Pt m a b ha hb).1 0 = a := by
  simp only [mkH3Pt, fin_val_0 m, ↓reduceIte]

private theorem mkH3Pt_1 (m : Nat) (a b : D4) (ha : isK3 a = true) (hb : isK3 b = true) :
    (mkH3Pt m a b ha hb).1 1 = b := by
  simp [mkH3Pt]

private theorem fH3_mkH3Pt (m : Nat) (a b : D4) (ha : isK3 a = true) (hb : isK3 b = true) :
    fH3 m (mkH3Pt m a b ha hb).1 = mergeZero a b := by
  have htail : tailSplit m (mkH3Pt m a b ha hb).1 = C := by
    unfold tailSplit
    apply tailPrefix_C_of_all
    intro i hi
    simp only [hi, dite_true, mkH3Pt, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega, ↓reduceIte]
    exact ⟨isK3_T, T_ne_U⟩
  unfold fH3
  rw [htail, meet_C_right, mkH3Pt_0, mkH3Pt_1]

/-- **`fH3_every_one_gate_postprocessor_routes_through_C`:** for every `m : Nat`, EVERY monotone
`D4`-valued postprocessor `M` realising `fH3 m` from ANY 1-gate `K3` `IG`-circuit `(g, h)` must
output `C` at some off-graph `K3^{m+4}` point `(x₀, v₀)`. -/
theorem fH3_every_one_gate_postprocessor_routes_through_C (m : Nat)
    (g h : K3Vec (m + 3) → D4) (M : K3Vec (m + 3) → D4 → D4)
    (hgK : ∀ x, isK3 (g x) = true) (hhK : ∀ x, isK3 (h x) = true)
    (hg : ∀ x y, relK3Vec x y → le (g x) (g y) = true)
    (hh : ∀ x y, relK3Vec x y → le (h x) (h y) = true)
    (hMm : ∀ x y v w, relK3Vec x y → le v w = true → le (M x v) (M y w) = true)
    (hrealise : ∀ x, M x (IG (g x) (h x)) = fH3 m x.1) :
    ∃ (x₀ : K3Vec (m + 3)) (v₀ : D4),
      isK3 v₀ = true ∧ v₀ ≠ IG (g x₀) (h x₀) ∧ M x₀ v₀ = C := by
  let x₂ := mkH3Pt m U F isK3_U isK3_F
  let x₃ := mkH3Pt m T U isK3_T isK3_U
  let x₅ := mkH3Pt m T F isK3_T isK3_F
  have hx₂₅ : relK3Vec x₂ x₅ := by
    intro j
    by_cases h0 : j.1 = 0
    · simp only [x₂, x₅, mkH3Pt, h0, ↓reduceIte]; exact le_U_all T
    · by_cases h1 : j.1 = 1
      · simp only [x₂, x₅, mkH3Pt, h1, ↓reduceIte]; exact le_refl' F
      · simp only [x₂, x₅, mkH3Pt, h0, h1, ↓reduceIte]; exact le_refl' T
  have hx₃₅ : relK3Vec x₃ x₅ := by
    intro j
    by_cases h0 : j.1 = 0
    · simp only [x₃, x₅, mkH3Pt, h0, ↓reduceIte]; exact le_refl' T
    · by_cases h1 : j.1 = 1
      · simp only [x₃, x₅, mkH3Pt, h1, ↓reduceIte]; exact le_U_all F
      · simp only [x₃, x₅, mkH3Pt, h0, h1, ↓reduceIte]; exact le_refl' T
  have hf₂ : fH3 m x₂.1 = F := by
    change fH3 m (mkH3Pt m U F isK3_U isK3_F).1 = F
    rw [fH3_mkH3Pt]; decide
  have hf₃ : fH3 m x₃.1 = T := by
    change fH3 m (mkH3Pt m T U isK3_T isK3_U).1 = T
    rw [fH3_mkH3Pt]; decide
  have hf₅ : fH3 m x₅.1 = U := by
    change fH3 m (mkH3Pt m T F isK3_T isK3_F).1 = U
    rw [fH3_mkH3Pt]; decide
  have hcut₃ : le (IG (g x₃) (h x₃)) (IG (g x₅) (h x₅)) = false := by
    cases hc : le (IG (g x₃) (h x₃)) (IG (g x₅) (h x₅))
    · rfl
    · have hle := hMm x₃ x₅ _ _ hx₃₅ hc
      rw [hrealise x₃, hrealise x₅, hf₃, hf₅] at hle
      exact absurd hle (by decide)
  have hk₃ := K3_cut _ _ _ _ (hgK x₃) (hgK x₅) (hhK x₃) (hhK x₅)
    (hg x₃ x₅ hx₃₅) (hh x₃ x₅ hx₃₅) hcut₃
  have hcut₂ : le (IG (g x₂) (h x₂)) (IG (g x₅) (h x₅)) = false := by
    cases hc : le (IG (g x₂) (h x₂)) (IG (g x₅) (h x₅))
    · rfl
    · have hle := hMm x₂ x₅ _ _ hx₂₅ hc
      rw [hrealise x₂, hrealise x₅, hf₂, hf₅] at hle
      exact absurd hle (by decide)
  have hk₂ := K3_cut _ _ _ _ (hgK x₂) (hgK x₅) (hhK x₂) (hhK x₅)
    (hg x₂ x₅ hx₂₅) (hh x₂ x₅ hx₂₅) hcut₂
  let v₀ := P (g x₅)
  have hr₃ : IG (g x₃) (h x₃) = v₀ := by
    simp only [hk₃.1, IG, ↓reduceIte, hk₃.2.2, v₀]
  have hr₂ : IG (g x₂) (h x₂) = v₀ := by
    simp only [hk₂.1, IG, ↓reduceIte, hk₂.2.2, v₀]
  have hT_le : le T (M x₅ v₀) = true := by
    have hle := hMm x₃ x₅ (IG (g x₃) (h x₃)) v₀ hx₃₅ (by rw [hr₃]; exact le_refl' v₀)
    rw [hrealise x₃, hf₃] at hle
    exact hle
  have hF_le : le F (M x₅ v₀) = true := by
    have hle := hMm x₂ x₅ (IG (g x₂) (h x₂)) v₀ hx₂₅ (by rw [hr₂]; exact le_refl' v₀)
    rw [hrealise x₂, hf₂] at hle
    exact hle
  have hM_C : M x₅ v₀ = C := le_above_T_F _ hT_le hF_le
  have hvK : isK3 v₀ = true := by
    dsimp [v₀]; rw [isK3_P]; exact hgK x₅
  have hoff : v₀ ≠ IG (g x₅) (h x₅) := by
    intro heq
    have hU := hrealise x₅
    rw [← heq, hM_C, hf₅] at hU
    exact absurd hU (by decide)
  exact ⟨x₅, v₀, hvK, hoff, hM_C⟩

/-- **`fH3_no_one_gate_K3_circuit`:** no 1-gate `K3`-preserving circuit can realise `fH3 m` (`κ ≥ 2`). -/
theorem fH3_no_one_gate_K3_circuit (m : Nat) :
    ¬ K3OneGateCircuitN m (fun x => fH3 m x.1) := by
  rintro ⟨g, h, M, hgK, hhK, hg, hh, _, _, hMm, hMK, hrealise⟩
  rcases fH3_every_one_gate_postprocessor_routes_through_C m g h M hgK hhK hg hh hMm hrealise with
    ⟨x₀, v₀, hvK, _, hMC⟩
  have hk3 := hMK x₀ v₀ hvK
  rw [hMC] at hk3
  exact absurd hk3 (by decide)

private theorem post2_D4_matches_mergeZero :
    ∀ a b : D4, isK3 a = true → isK3 b = true →
      f0_two_gate_D4_extension a b = mergeZero a b := by decide

/-- Explicit 2-gate `K3`-preserving postprocessor for `fH3 m` on `m + 5` wires
`(x₀, ..., x_{m+2}, r₁, r₂)`. -/
def M2_H3 (m : Nat) (u : Fin (m + 5) → D4) : D4 :=
  meet (post₂ (u 0) (u 1)
          (u ⟨m + 3, by omega⟩)
          (u ⟨m + 4, Nat.lt_succ_self (m + 4)⟩))
       (tailSplit m (initVec (initVec u)))

private theorem M2_H3_mono (m : Nat) (u v : Fin (m + 5) → D4)
    (huv : ∀ j, le (u j) (v j) = true) :
    le (M2_H3 m u) (M2_H3 m v) = true :=
  meet_mono _ _ _ _
    (post₂_mono _ _ _ _ _ _ _ _
      (huv 0) (huv 1) (huv ⟨m + 3, by omega⟩) (huv ⟨m + 4, Nat.lt_succ_self (m + 4)⟩))
    (tailSplit_mono m (fun j => huv ⟨j.1, by omega⟩))

private theorem M2_H3_equiv (m : Nat) (u : Fin (m + 5) → D4) :
    M2_H3 m (fun j => P (u j)) = P (M2_H3 m u) := by
  unfold M2_H3
  have hinit : initVec (initVec (fun j => P (u j))) = fun j => P (initVec (initVec u) j) := rfl
  rw [hinit, post₂_equiv, tailSplit_P, meet_P]

private theorem M2_H3_K3 (m : Nat) (u : Fin (m + 5) → D4)
    (hK : ∀ j, isK3 (u j) = true) : isK3 (M2_H3 m u) = true :=
  isK3_meet_left _ _
    (post₂_K3 _ _ _ _ (hK 0) (hK 1) (hK ⟨m + 3, by omega⟩) (hK ⟨m + 4, Nat.lt_succ_self (m + 4)⟩))

/-- **`fH3_two_gate_K3_circuit`:** constructive 2-gate `K3`-preserving circuit realisation of `fH3 m`
(`κ = 2` for every `m : Nat`). -/
theorem fH3_two_gate_K3_circuit (m : Nat) :
    K3TwoGateCircuitN m (fun x => fH3 m x.1) := by
  refine ⟨fun x => g₁D (x 0) (x 1), fun x => h₁D (x 0) (x 1),
         fun x => g₂D (x 0) (x 1), fun x => h₂D (x 0) (x 1), M2_H3 m,
         ?_, ?_, ?_, ?_, ?_, M2_H3_mono m, M2_H3_equiv m, M2_H3_K3 m, ?_, ?_⟩
  · intro x y hxy
    exact gate_inputs_extend_G.2.1 _ _ _ _ (hxy 0) (hxy 1)
  · intro x
    exact gate_inputs_extend_G.2.2.1 (x 0) (x 1)
  · exact ⟨gate_inputs_extend_G.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.2.2.1⟩
  · exact ⟨gate_inputs_extend_G.2.2.2.2.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.2.2.2.2.2.1,
           gate_inputs_extend_G.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro x
    exact gate_inputs_extend_G.2.2.2.1 (x.1 0) (x.1 1) (x.2 0) (x.2 1)
  · refine ⟨?_, ?_⟩
    · have hiU : initVec (initVec (fun _ : Fin (m + 5) => U)) = fun _ => U := rfl
      unfold M2_H3
      rw [hiU, post₂_extrema.1, tailSplit_bot m, meet_U_right]
    · have hiC : initVec (initVec (fun _ : Fin (m + 5) => C)) = fun _ => C := rfl
      unfold M2_H3
      rw [hiC, post₂_extrema.2, tailSplit_top m, meet_C_right]
  · intro x
    let r₁ := IG (g₁D (x.1 0) (x.1 1)) (h₁D (x.1 0) (x.1 1))
    let r₂ := IG (g₂D (x.1 0) (x.1 1)) (h₂D (x.1 0) (x.1 1))
    have h0 : snoc2Vec x.1 r₁ r₂ 0 = x.1 0 := by
      have hk0a : (0 : Fin (m + 5)).1 < m + 4 := by rw [fin_val_0 (m + 2)]; omega
      have hk0b : (0 : Fin (m + 4)).1 < m + 3 := by rw [fin_val_0 (m + 1)]; omega
      rw [snoc2Vec, snocVec_at_lt _ r₂ 0 hk0a]
      change snocVec x.1 r₁ ⟨(0 : Fin (m + 5)).1, hk0a⟩ = x.1 0
      rw [snocVec_at_lt x.1 r₁ ⟨(0 : Fin (m + 5)).1, hk0a⟩ (by rw [fin_val_0 (m + 2)]; omega)]
      exact congrArg x.1 (Fin.ext (by rw [fin_val_0 (m + 2), fin_val_0 m]))
    have h1 : snoc2Vec x.1 r₁ r₂ 1 = x.1 1 := by
      have hk1a : (1 : Fin (m + 5)).1 < m + 4 := by rw [fin_val_1 (m + 2)]; omega
      rw [snoc2Vec, snocVec_at_lt _ r₂ 1 hk1a]
      change snocVec x.1 r₁ ⟨(1 : Fin (m + 5)).1, hk1a⟩ = x.1 1
      rw [snocVec_at_lt x.1 r₁ ⟨(1 : Fin (m + 5)).1, hk1a⟩ (by rw [fin_val_1 (m + 2)]; omega)]
      exact congrArg x.1 (Fin.ext (by rw [fin_val_1 (m + 2), fin_val_1 m]))
    have h3 : snoc2Vec x.1 r₁ r₂ ⟨m + 3, by omega⟩ = r₁ := by
      have hk3 : (⟨m + 3, by omega⟩ : Fin (m + 5)).1 < m + 4 := by dsimp; omega
      rw [snoc2Vec, snocVec_at_lt _ r₂ _ hk3]
      exact snocVec_at_last x.1 r₁
    have h4 : snoc2Vec x.1 r₁ r₂ ⟨m + 4, Nat.lt_succ_self (m + 4)⟩ = r₂ :=
      snocVec_at_last _ r₂
    have hinit : initVec (initVec (snoc2Vec x.1 r₁ r₂)) = x.1 := by
      rw [snoc2Vec, initVec_snocVec, initVec_snocVec]
    unfold M2_H3
    change meet (post₂ (snoc2Vec x.1 r₁ r₂ 0) (snoc2Vec x.1 r₁ r₂ 1)
        (snoc2Vec x.1 r₁ r₂ ⟨m + 3, by omega⟩)
        (snoc2Vec x.1 r₁ r₂ ⟨m + 4, Nat.lt_succ_self (m + 4)⟩))
      (tailSplit m (initVec (initVec (snoc2Vec x.1 r₁ r₂)))) = fH3 m x.1
    rw [h0, h1, h3, h4, hinit]
    change meet (f0_two_gate_D4_extension (x.1 0) (x.1 1)) (tailSplit m x.1) = fH3 m x.1
    rw [post2_D4_matches_mergeZero (x.1 0) (x.1 1) (x.2 0) (x.2 1)]
    rfl

/-- **Resolution of `CAR-O04` (`H-3`) for all `n = m + 3 ≥ 3`:**
`fH3 m` depends essentially on all `m + 3` coordinates on `K3^{m+3}`, has 1-gate `K3` preservation
cost `1` (`K3Preservation`) and 1-gate `C`-free-gate `D4`-postprocessed circuit `M_D_H3`, yet has
strictly greater `K3` circuit cost `κ = 2` because every monotone 1-gate `K3` postprocessor must
output `C` at an off-graph `K3^{m+4}` point. -/
theorem car_o04_preservation_circuit_gap (m : Nat) :
    (∀ j : Fin (m + 3), ∃ x y : K3Vec (m + 3),
      (∀ i : Fin (m + 3), i ≠ j → x.1 i = y.1 i) ∧ fH3 m x.1 ≠ fH3 m y.1) ∧
    K3Preservation relK3Vec sK3Vec (fun x : K3Vec (m + 3) => fH3 m x.1) ∧
    ¬ K3OneGateCircuitN m (fun x => fH3 m x.1) ∧
    K3TwoGateCircuitN m (fun x => fH3 m x.1) :=
  ⟨fH3_essential m, fH3_one_gate_K3_preservation m,
   fH3_no_one_gate_K3_circuit m, fH3_two_gate_K3_circuit m⟩

end GapB
