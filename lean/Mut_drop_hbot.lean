import GapB

/-!
# Negative control: `Mut_drop_hbot`
Verifies that dropping `hbot : h₁ bot = U` from `TwoGateIG` causes `two_gate_IG_first`
to fail compilation with a nonzero exit code. Not imported by `GapB.lean` or `lakefile.lean`.
-/

namespace GapB
open D4

structure TwoGateIGNoHbot {α : Type} (rel : α → α → Prop) (s : α → α) (f : α → D4) where
  g₁ : α → D4
  h₁ : α → D4
  hg₁ : ∀ x z, rel x z → le (g₁ x) (g₁ z) = true
  hh₁ : ∀ x z, rel x z → le (h₁ x) (h₁ z) = true
  hgs₁ : ∀ x, g₁ (s x) = P (g₁ x)
  g₂ : α → D4
  h₂ : α → D4
  hg₂ : ∀ x z, (rel x z ∧ le (IG (g₁ x) (h₁ x)) (IG (g₁ z) (h₁ z)) = true) → le (g₂ x) (g₂ z) = true
  hh₂ : ∀ x z, (rel x z ∧ le (IG (g₁ x) (h₁ x)) (IG (g₁ z) (h₁ z)) = true) → le (h₂ x) (h₂ z) = true
  hgs₂ : ∀ x, g₂ (s x) = P (g₂ x)
  second_is_IG : Bool
  hf : ∀ y z, (rel y z ∧ le (IG (g₁ y) (h₁ y)) (IG (g₁ z) (h₁ z)) = true) →
        le ((if second_is_IG then IG else DG) (g₂ y) (h₂ y))
           ((if second_is_IG then IG else DG) (g₂ z) (h₂ z)) = true →
        le (f y) (f z) = true

theorem two_gate_IG_first_drop_hbot {α : Type} [DecidableEq α]
    (rel : α → α → Prop) (bot : α) (s : α → α) (f : α → D4)
    (W : TwoGateIGNoHbot rel s f) :
    (W.second_is_IG = true → CritIG (relIG rel bot W.g₁) s f) ∧
    (W.second_is_IG = false → CritDG (relIG rel bot W.g₁) s f) := by
  exact two_gate_IG_first rel bot s f
    ⟨W.g₁, W.h₁, W.hg₁, W.hh₁, (by simp), W.hgs₁, W.g₂, W.h₂, W.hg₂, W.hh₂, W.hgs₂, W.second_is_IG, W.hf⟩

end GapB
