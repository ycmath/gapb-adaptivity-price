/-!
# GapB.Basic — the four-state dual-rail carrier D4 and the adaptive gates IG / DG
Core Lean 4 only (no Mathlib). All facts in this file are finite and closed by `decide`.
Encoding: a value is a pair of rails (plus, minus):  U=(0,0)  T=(1,0)  F=(0,1)  C=(1,1).
-/
namespace GapB

abbrev D4 := Bool × Bool

instance forallD4Dec (p : D4 → Prop) [DecidablePred p] : Decidable (∀ a : D4, p a) :=
  decidable_of_iff (∀ a b : Bool, p (a, b)) ⟨fun h x => h x.1 x.2, fun h a b => h (a, b)⟩

namespace D4
def U : D4 := (false, false)
def T : D4 := (true, false)
def F : D4 := (false, true)
def C : D4 := (true, true)
/-- knowledge order ≤_k, rail-wise -/
def le (a b : D4) : Bool := (!a.1 || b.1) && (!a.2 || b.2)
/-- rail swap (the monotone involution P) -/
def P (a : D4) : D4 := (a.2, a.1)
def meet (a b : D4) : D4 := (a.1 && b.1, a.2 && b.2)
def join (a b : D4) : D4 := (a.1 || b.1, a.2 || b.2)
/-- resolved face R = {T, F} -/
def isR (a : D4) : Bool := a.1 != a.2
/-- order-reversing rail complement (τ) -/
def tau (a : D4) : D4 := (!a.1, !a.2)
/-- interpretive gate: resolve an UNKNOWN by the criterion c -/
def IG (v c : D4) : D4 := if v = U then c else v
/-- decisive gate: resolve a CONFLICT by the criterion c -/
def DG (v c : D4) : D4 := if v = C then c else v
/-- lattice median (a majority term inside the monotone clone G) -/
def med (x y z : D4) : D4 := join (join (meet x y) (meet y z)) (meet x z)
end D4

open D4

/-! ## order and symmetry -/
theorem le_refl' : ∀ a : D4, le a a = true := by decide
theorem le_trans' : ∀ a b c : D4, le a b = true → le b c = true → le a c = true := by decide
theorem le_antisymm' : ∀ a b : D4, le a b = true → le b a = true → a = b := by decide
theorem P_mono : ∀ a b : D4, le a b = true → le (P a) (P b) = true := by decide
theorem P_invol : ∀ a : D4, P (P a) = a := by decide
theorem tau_antitone : ∀ a b : D4, le a b = le (tau b) (tau a) := by decide
theorem isR_P : ∀ a : D4, isR (P a) = isR a := by decide

/-! ## the gates are P-equivariant; τ exchanges IG and DG -/
theorem IG_equiv : ∀ v c : D4, P (IG v c) = IG (P v) (P c) := by decide
theorem DG_equiv : ∀ v c : D4, P (DG v c) = DG (P v) (P c) := by decide
theorem tau_IG : ∀ v c : D4, tau (IG v c) = DG (tau v) (tau c) := by decide

/-! ## cut lemmas: every pair an adaptive gate "cuts" has an endpoint in R_g
(used for the one-gate theorem, the max-cut dominance and the general puncture lemma) -/
theorem IG_cut : ∀ gx gz hx hz : D4, le gx gz = true → le hx hz = true →
    le (IG gx hx) (IG gz hz) = false → gx = U ∧ isR gz = true := by decide
theorem DG_cut : ∀ gx gz hx hz : D4, le gx gz = true → le hx hz = true →
    le (DG gx hx) (DG gz hz) = false → isR gx = true ∧ gz = C := by decide

/-! ## max-cut dominance: replacing h by (U at ⊥, C elsewhere) [IG] or (C at ⊤, U elsewhere) [DG]
only adds cuts. `hx'` may equal `hx` (the ⊥ case, where both are U) or C. -/
theorem IG_dominance : ∀ gx gz hx hz hx' hz' : D4, le gx gz = true → le hx hz = true →
    (hx' = C ∨ hx' = hx) → le (IG gx hx) (IG gz hz) = false →
    le (IG gx hx') (IG gz hz') = false := by decide
theorem DG_dominance : ∀ gx gz hx hz hx' hz' : D4, le gx gz = true → le hx hz = true →
    (hz' = U ∨ hz' = hz) → le (DG gx hx) (DG gz hz) = false →
    le (DG gx hx') (DG gz hz') = false := by decide

/-! ## closed forms of the max-cut preorders (justify the replay's bitmask formulas)
IG: with hmax = U at ⊥ (flag bx/bz) and C elsewhere, a pair x ≤ z is cut iff g x = U, x ≠ ⊥, g z ∈ R.
DG: with hmax = C at ⊤ (flag tx/tz) and U elsewhere, a pair x ≤ z is cut iff g x ∈ R, g z = C, z ≠ ⊤. -/
theorem maxcut_IG_char : ∀ gx gz : D4, ∀ bx bz : Bool, le gx gz = true → (bz = true → bx = true) →
    (bx = true → gx = U) →
    le (IG gx (if bx then U else C)) (IG gz (if bz then U else C)) = !(decide (gx = U) && !bx && isR gz) := by
  decide
theorem maxcut_DG_char : ∀ gx gz : D4, ∀ tx tz : Bool, le gx gz = true → (tx = true → tz = true) →
    (tz = true → gz = C) →
    le (DG gx (if tx then C else U)) (DG gz (if tz then C else U)) = !(isR gx && decide (gz = C) && !tz) := by
  decide

/-! ## small facts used by the band argument -/
theorem plus_drop_notle : ∀ a b : D4, a.1 = true → b.1 = false → le a b = false := by decide
theorem band_isR : ∀ a b c : D4, isR c = true → le c a = true → isR b = true → le a b = true →
    isR a = true := by decide
theorem R_le_eq : ∀ a b : D4, isR a = true → isR b = true → le a b = true → a = b := by decide
theorem R_notle_U : ∀ a : D4, isR a = true → le a U = false := by decide
theorem C_notle_R : ∀ a : D4, isR a = true → le C a = false := by decide
theorem R_flip : ∀ a : D4, isR a = true → (P a).1 = !a.1 := by decide

/-! ## D1 combinatorial core: along a ≤_k step an input's sign never flips T ↔ F,
and P negates it. (Topological step — Z₂-map to S^{n-1}, index bound — is cited, not formalised.) -/
theorem sign_no_flip : ∀ a b : D4, le a b = true → ¬ (a = T ∧ b = F) ∧ ¬ (a = F ∧ b = T) := by decide
theorem sign_P : ∀ a : D4, (a = T ↔ P a = F) ∧ (a = F ↔ P a = T) := by decide

/-! ## median: in the monotone clone, majority on R³, corrects any single fault -/
theorem med_mono : ∀ x y z x' y' z' : D4, le x x' = true → le y y' = true → le z z' = true →
    le (med x y z) (med x' y' z') = true := by decide
theorem med_equiv : ∀ x y z : D4, P (med x y z) = med (P x) (P y) (P z) := by decide
theorem med_single_fault : ∀ t e : D4, isR t = true →
    med e t t = t ∧ med t e t = t ∧ med t t e = t := by decide

end GapB
