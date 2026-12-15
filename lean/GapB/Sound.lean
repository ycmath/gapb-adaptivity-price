import GapB.Basic
/-!
# GapB.Sound — the one-gate criterion is necessary (over any preorder-like relation)
and the two-gate reduction used by the n = 3 certificate.
No finiteness, transitivity or antisymmetry of `rel` is needed for soundness.
-/
namespace GapB
open D4

section Defs
variable {α : Type} (rel : α → α → Prop) (s : α → α) (f : α → D4)
/-- plus-rail decrease along `rel` -/
def Dec (y z : α) : Prop := rel y z ∧ (f y).1 = true ∧ (f z).1 = false
def InY (y : α) : Prop := ∃ z, Dec rel f y z
def InZ (z : α) : Prop := ∃ y, Dec rel f y z
def InZS (w : α) : Prop := InZ rel f w ∨ InZ rel f (s w)
def InYS (w : α) : Prop := InY rel f w ∨ InY rel f (s w)
/-- IG-side transition band  N = ↑(Z ∪ sZ) ∩ ↓(Z ∪ sZ) -/
def BandZ (w : α) : Prop := (∃ z, InZS rel s f z ∧ rel z w) ∧ (∃ z, InZS rel s f z ∧ rel w z)
/-- DG-side (mirror) band  ↑(Y ∪ sY) ∩ ↓(Y ∪ sY) -/
def BandY (w : α) : Prop := (∃ y, InYS rel s f y ∧ rel y w) ∧ (∃ y, InYS rel s f y ∧ rel w y)
/-- an R-labelling of a set B, constant along `rel`, flipped by `s` -/
def Labelable (B : α → Prop) : Prop :=
  ∃ ℓ : α → Bool, (∀ w w', B w → B w' → rel w w' → ℓ w = ℓ w') ∧ (∀ w, B w → ℓ (s w) = !ℓ w)
def CritIG : Prop :=
  (∀ y, InY rel f y → ∀ z, InZS rel s f z → ¬ rel z y) ∧ Labelable rel s (BandZ rel s f)
def CritDG : Prop :=
  (∀ z, InZ rel f z → ∀ y, InYS rel s f y → ¬ rel z y) ∧ Labelable rel s (BandY rel s f)
end Defs

/-- **One-gate soundness, IG form.** If `f` preserves the preorder cut by one gate
`IG (g ·) (h ·)` with `g, h` monotone along `rel` and `g` P-equivariant, the IG criterion holds. -/
theorem one_gate_sound_IG {α : Type} (rel : α → α → Prop) (s : α → α) (f g h : α → D4)
    (hg : ∀ x z, rel x z → le (g x) (g z) = true)
    (hh : ∀ x z, rel x z → le (h x) (h z) = true)
    (hgs : ∀ x, g (s x) = P (g x))
    (hf : ∀ y z, rel y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true → le (f y) (f z) = true) :
    CritIG rel s f := by
  have key : ∀ y z, Dec rel f y z → g y = U ∧ isR (g z) = true := by
    intro y z hd
    obtain ⟨hr, h1, h0⟩ := hd
    have hcut : le (IG (g y) (h y)) (IG (g z) (h z)) = false := by
      cases hc : le (IG (g y) (h y)) (IG (g z) (h z))
      · rfl
      · have hle := hf y z hr hc
        rw [plus_drop_notle _ _ h1 h0] at hle
        exact absurd hle (by decide)
    exact IG_cut _ _ _ _ (hg y z hr) (hh y z hr) hcut
  have zsR : ∀ z, InZS rel s f z → isR (g z) = true := by
    intro z hz
    rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact (key y z hy).2
    · have hR := (key y (s z) hy).2
      rw [hgs, isR_P] at hR
      exact hR
  have bandR : ∀ w, BandZ rel s f w → isR (g w) = true := by
    intro w hw
    obtain ⟨⟨z1, hz1, r1⟩, ⟨z2, hz2, r2⟩⟩ := hw
    exact band_isR (g w) (g z2) (g z1) (zsR z1 hz1) (hg z1 w r1) (zsR z2 hz2) (hg w z2 r2)
  refine ⟨?_, ?_⟩
  · intro y hy z hz hr
    obtain ⟨z0, hd⟩ := hy
    have hU := (key y z0 hd).1
    have hle := hg z y hr
    rw [hU, R_notle_U _ (zsR z hz)] at hle
    exact absurd hle (by decide)
  · refine ⟨fun w => (g w).1, ?_, ?_⟩
    · intro w w' hw hw' hr
      have he := R_le_eq _ _ (bandR w hw) (bandR w' hw') (hg w w' hr)
      show (g w).1 = (g w').1
      rw [he]
    · intro w hw
      show (g (s w)).1 = !(g w).1
      rw [hgs]
      exact R_flip _ (bandR w hw)

/-- **One-gate soundness, DG (mirror) form.** -/
theorem one_gate_sound_DG {α : Type} (rel : α → α → Prop) (s : α → α) (f g h : α → D4)
    (hg : ∀ x z, rel x z → le (g x) (g z) = true)
    (hh : ∀ x z, rel x z → le (h x) (h z) = true)
    (hgs : ∀ x, g (s x) = P (g x))
    (hf : ∀ y z, rel y z → le (DG (g y) (h y)) (DG (g z) (h z)) = true → le (f y) (f z) = true) :
    CritDG rel s f := by
  have key : ∀ y z, Dec rel f y z → isR (g y) = true ∧ g z = C := by
    intro y z hd
    obtain ⟨hr, h1, h0⟩ := hd
    have hcut : le (DG (g y) (h y)) (DG (g z) (h z)) = false := by
      cases hc : le (DG (g y) (h y)) (DG (g z) (h z))
      · rfl
      · have hle := hf y z hr hc
        rw [plus_drop_notle _ _ h1 h0] at hle
        exact absurd hle (by decide)
    exact DG_cut _ _ _ _ (hg y z hr) (hh y z hr) hcut
  have ysR : ∀ y, InYS rel s f y → isR (g y) = true := by
    intro y hy
    rcases hy with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact (key y z hz).1
    · have hR := (key (s y) z hz).1
      rw [hgs, isR_P] at hR
      exact hR
  have bandR : ∀ w, BandY rel s f w → isR (g w) = true := by
    intro w hw
    obtain ⟨⟨y1, hy1, r1⟩, ⟨y2, hy2, r2⟩⟩ := hw
    exact band_isR (g w) (g y2) (g y1) (ysR y1 hy1) (hg y1 w r1) (ysR y2 hy2) (hg w y2 r2)
  refine ⟨?_, ?_⟩
  · intro z hz y hy hr
    obtain ⟨y0, hd⟩ := hz
    have hC := (key y0 z hd).2
    have hle := hg z y hr
    rw [hC, C_notle_R _ (ysR y hy)] at hle
    exact absurd hle (by decide)
  · refine ⟨fun w => (g w).1, ?_, ?_⟩
    · intro w w' hw hw' hr
      have he := R_le_eq _ _ (bandR w hw) (bandR w' hw') (hg w w' hr)
      show (g w).1 = (g w').1
      rw [he]
    · intro w hw
      show (g (s w)).1 = !(g w).1
      rw [hgs]
      exact R_flip _ (bandR w hw)

/-! ## Labelability rules out an s-invariant connected piece (what the replay checks) -/
inductive Conn {α : Type} (rel : α → α → Prop) (B : α → Prop) : α → α → Prop
  | refl (w : α) : Conn rel B w w
  | step {w u v : α} : Conn rel B w u → B u → B v → (rel u v ∨ rel v u) → Conn rel B w v

theorem label_const_on_conn {α : Type} (rel : α → α → Prop) (B : α → Prop) (ℓ : α → Bool)
    (hℓ : ∀ w w', B w → B w' → rel w w' → ℓ w = ℓ w') {w v : α} (hc : Conn rel B w v) :
    ℓ v = ℓ w := by
  induction hc with
  | refl => rfl
  | step _ hu hv hr ih =>
    rcases hr with hr | hr
    · rw [← ih]; exact (hℓ _ _ hu hv hr).symm
    · rw [← ih]; exact hℓ _ _ hv hu hr

theorem not_labelable_of_invariant {α : Type} (rel : α → α → Prop) (s : α → α) (B : α → Prop)
    {w : α} (hw : B w) (hc : Conn rel B w (s w)) : ¬ Labelable rel s B := by
  intro ⟨ℓ, hconst, hflip⟩
  have h1 := label_const_on_conn rel B ℓ hconst hc
  rw [hflip w hw] at h1
  cases h : ℓ w <;> simp [h] at h1

/-! ## Two-gate reduction (max-cut dominance) -/
section Reduction
variable {α : Type} [DecidableEq α] (rel : α → α → Prop) (bot top : α)

def hmaxIG (x : α) : D4 := if x = bot then U else C
def hmaxDG (x : α) : D4 := if x = top then C else U
/-- preorder after a max-cut first IG gate with plus/minus data `g` (what the replay enumerates) -/
def relIG (g : α → D4) (x z : α) : Prop :=
  rel x z ∧ le (IG (g x) (hmaxIG bot x)) (IG (g z) (hmaxIG bot z)) = true
def relDG (g : α → D4) (x z : α) : Prop :=
  rel x z ∧ le (DG (g x) (hmaxDG top x)) (DG (g z) (hmaxDG top z)) = true

theorem relIG_sub (g h : α → D4) (hg : ∀ x z, rel x z → le (g x) (g z) = true)
    (hh : ∀ x z, rel x z → le (h x) (h z) = true) (hbot : h bot = U) {x z : α}
    (hxz : relIG rel bot g x z) : rel x z ∧ le (IG (g x) (h x)) (IG (g z) (h z)) = true := by
  obtain ⟨hr, hm⟩ := hxz
  refine ⟨hr, ?_⟩
  cases hc : le (IG (g x) (h x)) (IG (g z) (h z))
  · have hx' : hmaxIG bot x = C ∨ hmaxIG bot x = h x := by
      unfold hmaxIG
      by_cases hb : x = bot
      · right; simp [hb, hbot]
      · left; simp [hb]
    have := IG_dominance _ _ _ _ (hmaxIG bot x) (hmaxIG bot z) (hg x z hr) (hh x z hr) hx' hc
    rw [this] at hm; exact absurd hm (by decide)
  · rfl

theorem relDG_sub (g h : α → D4) (hg : ∀ x z, rel x z → le (g x) (g z) = true)
    (hh : ∀ x z, rel x z → le (h x) (h z) = true) (htop : h top = C) {x z : α}
    (hxz : relDG rel top g x z) : rel x z ∧ le (DG (g x) (h x)) (DG (g z) (h z)) = true := by
  obtain ⟨hr, hm⟩ := hxz
  refine ⟨hr, ?_⟩
  cases hc : le (DG (g x) (h x)) (DG (g z) (h z))
  · have hz' : hmaxDG top z = U ∨ hmaxDG top z = h z := by
      unfold hmaxDG
      by_cases hb : z = top
      · right; simp [hb, htop]
      · left; simp [hb]
    have := DG_dominance _ _ _ _ (hmaxDG top x) (hmaxDG top z) (hg x z hr) (hh x z hr) hz' hc
    rw [this] at hm; exact absurd hm (by decide)
  · rfl

/-- A two-gate realisation with first gate `IG (g₁,h₁)`: the second gate sees the preorder
`rel₁ = rel ∧ (IG-output order)`; `f` preserves `rel₁ ∧ (second-gate output order)`. -/
structure TwoGateIG (s : α → α) (f : α → D4) where
  g₁ : α → D4
  h₁ : α → D4
  hg₁ : ∀ x z, rel x z → le (g₁ x) (g₁ z) = true
  hh₁ : ∀ x z, rel x z → le (h₁ x) (h₁ z) = true
  hbot : h₁ bot = U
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

theorem two_gate_IG_first (s : α → α) (f : α → D4) (W : TwoGateIG rel bot s f) :
    (W.second_is_IG = true → CritIG (relIG rel bot W.g₁) s f) ∧
    (W.second_is_IG = false → CritDG (relIG rel bot W.g₁) s f) := by
  have sub := fun x z (h : relIG rel bot W.g₁ x z) => relIG_sub rel bot W.g₁ W.h₁ W.hg₁ W.hh₁ W.hbot h
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · apply one_gate_sound_IG (relIG rel bot W.g₁) s f W.g₂ W.h₂
      (fun x z h => W.hg₂ x z (sub x z h)) (fun x z h => W.hh₂ x z (sub x z h)) W.hgs₂
    intro y z h hle
    have := W.hf y z (sub y z h)
    rw [hk] at this; exact this hle
  · apply one_gate_sound_DG (relIG rel bot W.g₁) s f W.g₂ W.h₂
      (fun x z h => W.hg₂ x z (sub x z h)) (fun x z h => W.hh₂ x z (sub x z h)) W.hgs₂
    intro y z h hle
    have := W.hf y z (sub y z h)
    rw [hk] at this; exact this hle

structure TwoGateDG (s : α → α) (f : α → D4) where
  g₁ : α → D4
  h₁ : α → D4
  hg₁ : ∀ x z, rel x z → le (g₁ x) (g₁ z) = true
  hh₁ : ∀ x z, rel x z → le (h₁ x) (h₁ z) = true
  htop : h₁ top = C
  hgs₁ : ∀ x, g₁ (s x) = P (g₁ x)
  g₂ : α → D4
  h₂ : α → D4
  hg₂ : ∀ x z, (rel x z ∧ le (DG (g₁ x) (h₁ x)) (DG (g₁ z) (h₁ z)) = true) → le (g₂ x) (g₂ z) = true
  hh₂ : ∀ x z, (rel x z ∧ le (DG (g₁ x) (h₁ x)) (DG (g₁ z) (h₁ z)) = true) → le (h₂ x) (h₂ z) = true
  hgs₂ : ∀ x, g₂ (s x) = P (g₂ x)
  second_is_IG : Bool
  hf : ∀ y z, (rel y z ∧ le (DG (g₁ y) (h₁ y)) (DG (g₁ z) (h₁ z)) = true) →
        le ((if second_is_IG then IG else DG) (g₂ y) (h₂ y))
           ((if second_is_IG then IG else DG) (g₂ z) (h₂ z)) = true →
        le (f y) (f z) = true

theorem two_gate_DG_first (s : α → α) (f : α → D4) (W : TwoGateDG rel top s f) :
    (W.second_is_IG = true → CritIG (relDG rel top W.g₁) s f) ∧
    (W.second_is_IG = false → CritDG (relDG rel top W.g₁) s f) := by
  have sub := fun x z (h : relDG rel top W.g₁ x z) => relDG_sub rel top W.g₁ W.h₁ W.hg₁ W.hh₁ W.htop h
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · apply one_gate_sound_IG (relDG rel top W.g₁) s f W.g₂ W.h₂
      (fun x z h => W.hg₂ x z (sub x z h)) (fun x z h => W.hh₂ x z (sub x z h)) W.hgs₂
    intro y z h hle
    have := W.hf y z (sub y z h)
    rw [hk] at this; exact this hle
  · apply one_gate_sound_DG (relDG rel top W.g₁) s f W.g₂ W.h₂
      (fun x z h => W.hg₂ x z (sub x z h)) (fun x z h => W.hh₂ x z (sub x z h)) W.hgs₂
    intro y z h hle
    have := W.hf y z (sub y z h)
    rw [hk] at this; exact this hle

/-- **Certificate form.** If for every candidate first-gate datum `g` (monotone) all four
criteria fail on the corresponding max-cut preorders, no two-gate realisation exists.
The n = 3 replay (`verification/`) discharges the hypothesis for the witness `f` by
exhaustive computation over all 7 828 352 monotone `g`. -/
theorem no_two_gate_of_certificate (s : α → α) (f : α → D4)
    (cert : ∀ g : α → D4, (∀ x z, rel x z → le (g x) (g z) = true) → (∀ x, g (s x) = P (g x)) →
      ¬ CritIG (relIG rel bot g) s f ∧ ¬ CritDG (relIG rel bot g) s f ∧
      ¬ CritIG (relDG rel top g) s f ∧ ¬ CritDG (relDG rel top g) s f) :
    (TwoGateIG rel bot s f → False) ∧ (TwoGateDG rel top s f → False) := by
  refine ⟨fun W => ?_, fun W => ?_⟩
  · have c := cert W.g₁ W.hg₁ W.hgs₁
    have t := two_gate_IG_first rel bot s f W
    cases hk : W.second_is_IG
    · exact c.2.1 (t.2 hk)
    · exact c.1 (t.1 hk)
  · have c := cert W.g₁ W.hg₁ W.hgs₁
    have t := two_gate_DG_first rel top s f W
    cases hk : W.second_is_IG
    · exact c.2.2.2 (t.2 hk)
    · exact c.2.2.1 (t.1 hk)
end Reduction
end GapB
