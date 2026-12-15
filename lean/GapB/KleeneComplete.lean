import GapB.Kleene

/-! A converse to `one_gate_sound_K3` under the order and symmetry
assumptions needed to turn the two orientations into K3-valued gate inputs. -/

namespace GapB
open D4

private def oriented {α : Type} (B : α → Prop) [DecidablePred B]
    (ℓ : α → Bool) (x : α) : D4 :=
  if B x then if ℓ x then T else F else U

private theorem oriented_K3 {α : Type} (B : α → Prop) [DecidablePred B]
    (ℓ : α → Bool) (x : α) : isK3 (oriented B ℓ x) = true := by
  by_cases hx : B x
  · cases hℓ : ℓ x <;> simp [oriented, hx, hℓ, isK3, T, F]
  · simp [oriented, hx, isK3, U]

private theorem oriented_mono {α : Type} (rel : α → α → Prop)
    (B : α → Prop) [DecidablePred B] (ℓ : α → Bool)
    (hup : ∀ x z, rel x z → B x → B z)
    (hconst : ∀ x z, B x → B z → rel x z → ℓ x = ℓ z) :
    ∀ x z, rel x z → le (oriented B ℓ x) (oriented B ℓ z) = true := by
  intro x z hxz
  by_cases hx : B x
  · have hz := hup x z hxz hx
    have he := hconst x z hx hz hxz
    simp [oriented, hx, hz, he, le_refl']
  · by_cases hz : B z
    · cases hℓ : ℓ z <;> simp [oriented, hx, hz, hℓ, le, U, T, F]
    · simp [oriented, hx, hz, le_refl']

private theorem oriented_equiv {α : Type} (s : α → α)
    (B : α → Prop) [DecidablePred B] (ℓ : α → Bool)
    (hinv : ∀ x, s (s x) = x)
    (hswap : ∀ x, B x → B (s x))
    (hflip : ∀ x, B x → ℓ (s x) = !ℓ x) :
    ∀ x, oriented B ℓ (s x) = P (oriented B ℓ x) := by
  intro x
  by_cases hx : B x
  · have hsx := hswap x hx
    have hf := hflip x hx
    cases hℓ : ℓ x <;> simp [oriented, hx, hsx, hf, hℓ, P, T, F]
  · have hsx : ¬ B (s x) := by
      intro h
      have hh := hswap (s x) h
      rw [hinv x] at hh
      exact hx hh
    simp [oriented, hx, hsx, P, U]

private theorem inZS_swap {α : Type} (rel : α → α → Prop) (s : α → α)
    (f : α → D4) (hinv : ∀ x, s (s x) = x) :
    ∀ x, InZS rel s f x → InZS rel s f (s x) := by
  intro x hx
  rcases hx with hx | hx
  · right; simpa [hinv x] using hx
  · exact Or.inl hx

private theorem inYS_swap {α : Type} (rel : α → α → Prop) (s : α → α)
    (f : α → D4) (hinv : ∀ x, s (s x) = x) :
    ∀ x, InYS rel s f x → InYS rel s f (s x) := by
  intro x hx
  rcases hx with hx | hx
  · right; simpa [hinv x] using hx
  · exact Or.inl hx

private theorem P_R_notle : ∀ a : D4, isR a = true → le (P a) a = false := by decide
private theorem le_false_cases : ∀ a b : D4, le a b = false →
    (a.1 = true ∧ b.1 = false) ∨ (a.2 = true ∧ b.2 = false) := by decide
private theorem le_P_iff : ∀ a b : D4, le (P a) (P b) = le a b := by decide

/-- Under a preorder, a symmetry preserving the relation, and an equivariant
target, the coupled K3 orientation criterion is also sufficient for a single
COALESCE gate in the preservation formulation used by `one_gate_sound_K3`. -/
theorem critK3_complete {α : Type} (rel : α → α → Prop) (s : α → α)
    (f : α → D4) [DecidablePred (UpZS rel s f)] [DecidablePred (UpYS rel s f)]
    (hrefl : ∀ x, rel x x)
    (htrans : ∀ x y z, rel x y → rel y z → rel x z)
    (hinv : ∀ x, s (s x) = x)
    (hsrel : ∀ x z, rel x z → rel (s x) (s z))
    (hfs : ∀ x, f (s x) = P (f x))
    (hc : CritK3 rel s f) :
    ∃ g h : α → D4,
      (∀ x, isK3 (g x) = true) ∧ (∀ x, isK3 (h x) = true) ∧
      (∀ x z, rel x z → le (g x) (g z) = true) ∧
      (∀ x z, rel x z → le (h x) (h z) = true) ∧
      (∀ x, g (s x) = P (g x)) ∧ (∀ x, h (s x) = P (h x)) ∧
      (∀ y z, rel y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true →
        le (f y) (f z) = true) := by
  obtain ⟨hsep, ℓZ, ℓY, hZconst, hZflip, hYconst, hYflip, hcouple⟩ := hc
  have zup : ∀ x z, rel x z → UpZS rel s f x → UpZS rel s f z := by
    intro x z hxz ⟨w, hw, hwx⟩
    exact ⟨w, hw, htrans w x z hwx hxz⟩
  have yup : ∀ x z, rel x z → UpYS rel s f x → UpYS rel s f z := by
    intro x z hxz ⟨w, hw, hwx⟩
    exact ⟨w, hw, htrans w x z hwx hxz⟩
  have zswap : ∀ x, UpZS rel s f x → UpZS rel s f (s x) := by
    intro x ⟨w, hw, hwx⟩
    exact ⟨s w, inZS_swap rel s f hinv w hw, hsrel w x hwx⟩
  have yswap : ∀ x, UpYS rel s f x → UpYS rel s f (s x) := by
    intro x ⟨w, hw, hwx⟩
    exact ⟨s w, inYS_swap rel s f hinv w hw, hsrel w x hwx⟩
  let g := oriented (UpZS rel s f) ℓZ
  let h := oriented (UpYS rel s f) ℓY
  have gK : ∀ x, isK3 (g x) = true := oriented_K3 _ _
  have hK : ∀ x, isK3 (h x) = true := oriented_K3 _ _
  have gm := oriented_mono rel (UpZS rel s f) ℓZ zup hZconst
  have hm := oriented_mono rel (UpYS rel s f) ℓY yup hYconst
  have gs := oriented_equiv s (UpZS rel s f) ℓZ hinv zswap hZflip
  have hs := oriented_equiv s (UpYS rel s f) ℓY hinv yswap hYflip
  have cut : ∀ y z, Dec rel f y z → le (IG (g y) (h y)) (IG (g z) (h z)) = false := by
    intro y z hd
    have hy : InY rel f y := ⟨z, hd⟩
    have hz : InZS rel s f z := Or.inl ⟨y, hd⟩
    have huZz : UpZS rel s f z := ⟨z, hz, hrefl z⟩
    have huYy : UpYS rel s f y := ⟨y, Or.inl hy, hrefl y⟩
    have huZy : ¬ UpZS rel s f y := by
      intro ⟨w, hw, hwy⟩
      exact hsep y hy w hw hwy
    have hcpl := hcouple y z hd
    cases hzlab : ℓZ z <;>
      simp [g, h, oriented, huZy, huZz, huYy, hcpl, hzlab, IG, le, U, T, F]
  have gate_s : ∀ x, IG (g (s x)) (h (s x)) = P (IG (g x) (h x)) := by
    intro x
    dsimp only [g, h]
    rw [gs x, hs x]
    exact (IG_equiv (g x) (h x)).symm
  refine ⟨g, h, gK, hK, gm, hm, gs, hs, ?_⟩
  intro y z hyz hgate
  by_cases hfyz : le (f y) (f z) = true
  · exact hfyz
  · rcases le_false_cases (f y) (f z) (by simpa using hfyz) with hplus | hminus
    · have hdec : Dec rel f y z := ⟨hyz, hplus.1, hplus.2⟩
      have hc := cut y z hdec
      rw [hgate] at hc
      contradiction
    · have hdec : Dec rel f (s y) (s z) := by
        refine ⟨hsrel y z hyz, ?_, ?_⟩
        · rw [hfs y]; exact hminus.1
        · rw [hfs z]; exact hminus.2
      have hc := cut (s y) (s z) hdec
      rw [gate_s y, gate_s z, le_P_iff] at hc
      rw [hgate] at hc
      contradiction

/-- The preservation formulation of a one-gate K3 realisation. This does not
assert the existence of a postprocessing circuit `M`. -/
def K3Preservation {α : Type} (rel : α → α → Prop) (s : α → α)
    (f : α → D4) : Prop :=
  ∃ g h : α → D4,
    (∀ x, isK3 (g x) = true) ∧ (∀ x, isK3 (h x) = true) ∧
    (∀ x z, rel x z → le (g x) (g z) = true) ∧
    (∀ x z, rel x z → le (h x) (h z) = true) ∧
    (∀ x, g (s x) = P (g x)) ∧ (∀ x, h (s x) = P (h x)) ∧
    (∀ y z, rel y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true →
      le (f y) (f z) = true)

/-- Exact K3 criterion for the preservation formulation, assuming that `rel`
is a preorder and `s` is a relation-preserving involution. -/
theorem critK3_iff_preservation {α : Type} (rel : α → α → Prop) (s : α → α)
    (f : α → D4) [DecidablePred (UpZS rel s f)] [DecidablePred (UpYS rel s f)]
    (hrefl : ∀ x, rel x x)
    (htrans : ∀ x y z, rel x y → rel y z → rel x z)
    (hinv : ∀ x, s (s x) = x)
    (hsrel : ∀ x z, rel x z → rel (s x) (s z))
    (hfs : ∀ x, f (s x) = P (f x)) :
    CritK3 rel s f ↔ K3Preservation rel s f := by
  constructor
  · intro hc
    exact critK3_complete rel s f hrefl htrans hinv hsrel hfs hc
  · rintro ⟨g, h, hgK, hhK, hg, hh, hgs, hhs, hf⟩
    exact one_gate_sound_K3 rel s f g h hgK hhK hg hh hgs hhs hf

private theorem emb_order : ∀ i j : Fin 9,
    relP i j → rel16 (emb i) (emb j) = true := by decide

private theorem emb_swap : ∀ i : Fin 9, s16 (emb i) = emb (sK i) := by decide

private theorem not_C_isK3 : ∀ a : D4, a ≠ C → isK3 a = true := by decide

/-- Every monotone, equivariant one-IG-gate circuit on D4² extending `f0`
must use the conflict value C at some K3² input. This upgrades the particular
witness `routes_through_C` to a necessity statement for the stated circuit
class. No assumption on the output at non-K3 inputs is needed. -/
theorem every_D4_one_gate_routes_through_C
    (gx hx : Fin 16 → D4) (Mx : Fin 16 → D4 → D4)
    (hgm : ∀ x z, rel16 x z = true → le (gx x) (gx z) = true)
    (hhm : ∀ x z, rel16 x z = true → le (hx x) (hx z) = true)
    (hgs : ∀ x, gx (s16 x) = P (gx x))
    (hhs : ∀ x, hx (s16 x) = P (hx x))
    (hMm : ∀ x z v w, rel16 x z = true → le v w = true → le (Mx x v) (Mx z w) = true)
    (hrealise : ∀ i : Fin 9, f0 i = Mx (emb i) (IG (gx (emb i)) (hx (emb i)))) :
    ∃ i : Fin 9, gx (emb i) = C ∨ hx (emb i) = C := by
  by_cases hnone : ∃ i : Fin 9, gx (emb i) = C ∨ hx (emb i) = C
  · exact hnone
  have hno : ∀ i : Fin 9, gx (emb i) ≠ C ∧ hx (emb i) ≠ C := by
    intro i
    constructor
    · intro h; exact hnone ⟨i, Or.inl h⟩
    · intro h; exact hnone ⟨i, Or.inr h⟩
  have gK : ∀ i : Fin 9, isK3 (gx (emb i)) = true := by
    intro i; exact not_C_isK3 _ (hno i).1
  have hK : ∀ i : Fin 9, isK3 (hx (emb i)) = true := by
    intro i; exact not_C_isK3 _ (hno i).2
  have gm : ∀ i j : Fin 9, relP i j → le (gx (emb i)) (gx (emb j)) = true := by
    intro i j hij; exact hgm _ _ (emb_order i j hij)
  have hm : ∀ i j : Fin 9, relP i j → le (hx (emb i)) (hx (emb j)) = true := by
    intro i j hij; exact hhm _ _ (emb_order i j hij)
  have gs : ∀ i : Fin 9, gx (emb (sK i)) = P (gx (emb i)) := by
    intro i; rw [← emb_swap i]; exact hgs _
  have hs : ∀ i : Fin 9, hx (emb (sK i)) = P (hx (emb i)) := by
    intro i; rw [← emb_swap i]; exact hhs _
  have hf : ∀ y z : Fin 9, relP y z →
      le (IG (gx (emb y)) (hx (emb y))) (IG (gx (emb z)) (hx (emb z))) = true →
      le (f0 y) (f0 z) = true := by
    intro y z hyz hgate
    have hh := hMm (emb y) (emb z)
      (IG (gx (emb y)) (hx (emb y))) (IG (gx (emb z)) (hx (emb z)))
      (emb_order y z hyz) hgate
    rw [← hrealise y, ← hrealise z] at hh
    exact hh
  exact False.elim ((k3_no_one_gate (fun i => gx (emb i)) (fun i => hx (emb i))
    gK hK gm hm gs hs) hf)

/-! ## The finite two-gate upper bound in the same preservation model -/

/-- A two-IG-gate K3 preservation factorisation. The second gate's inputs are
monotone on the preorder refined by the first gate. -/
def K3TwoGatePreservation (f : Fin 9 → D4) : Prop :=
  ∃ g₁ h₁ g₂ h₂ : Fin 9 → D4,
    (∀ i, isK3 (g₁ i) = true ∧ isK3 (h₁ i) = true ∧
      isK3 (g₂ i) = true ∧ isK3 (h₂ i) = true) ∧
    (∀ i j, relP i j → le (g₁ i) (g₁ j) = true ∧ le (h₁ i) (h₁ j) = true) ∧
    (∀ i, g₁ (sK i) = P (g₁ i) ∧ h₁ (sK i) = P (h₁ i) ∧
      g₂ (sK i) = P (g₂ i) ∧ h₂ (sK i) = P (h₂ i)) ∧
    (∀ i j, relP i j → le (IG (g₁ i) (h₁ i)) (IG (g₁ j) (h₁ j)) = true →
      le (g₂ i) (g₂ j) = true ∧ le (h₂ i) (h₂ j) = true) ∧
    (∀ i j, relP i j → le (IG (g₁ i) (h₁ i)) (IG (g₁ j) (h₁ j)) = true →
      le (IG (g₂ i) (h₂ i)) (IG (g₂ j) (h₂ j)) = true → le (f i) (f j) = true)

private def gW (i : Fin 9) : D4 :=
  k3c (([0, 0, 0, 0, 0, 1, 0, 2, 0] : List Nat).getD i.val 0)
private def h₁W (i : Fin 9) : D4 :=
  k3c (([0, 0, 0, 2, 2, 2, 1, 1, 1] : List Nat).getD i.val 0)
private def g₂W (i : Fin 9) : D4 :=
  k3c (([0, 0, 0, 1, 1, 1, 2, 2, 2] : List Nat).getD i.val 0)
private def h₂W (i : Fin 9) : D4 :=
  k3c (([0, 1, 2, 0, 1, 2, 0, 1, 2] : List Nat).getD i.val 0)

/-- A concrete two-gate K3 preservation witness for `f0`, checked by the kernel. -/
theorem f0_two_K3_preservation : K3TwoGatePreservation f0 := by
  refine ⟨gW, h₁W, g₂W, h₂W, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The abstaining merge has exact cost two in the preservation factorisation
model. An actual postprocessing circuit is a separate construction. -/
theorem f0_exactly_two_K3_preservation :
    ¬ K3Preservation relP sK f0 ∧ K3TwoGatePreservation f0 := by
  refine ⟨?_, f0_two_K3_preservation⟩
  rintro ⟨g, h, hgK, hhK, hg, hh, hgs, hhs, hf⟩
  exact (k3_no_one_gate g h hgK hhK hg hh hgs hhs) hf

/-! ## A genuine two-IG-gate K3 circuit -/

def leftK (i : Fin 9) : D4 := k3c (i.val / 3)
def rightK (i : Fin 9) : D4 := k3c (i.val % 3)
private def r₁W (i : Fin 9) : D4 := IG (gW i) (h₁W i)
private def r₂W (i : Fin 9) : D4 := IG (g₂W i) (h₂W i)

private def sourceBelowB (i : Fin 9) (a b c d : D4) : Bool :=
  le (leftK i) a && le (rightK i) b && le (r₁W i) c && le (r₂W i) d

/-- Monotone extension by upward closures of the T and F output sources. -/
def post₂ (a b c d : D4) : D4 :=
  ((List.finRange 9).any (fun i => decide (f0 i = T) && sourceBelowB i a b c d),
   (List.finRange 9).any (fun i => decide (f0 i = F) && sourceBelowB i a b c d))

theorem post₂_matches : ∀ i : Fin 9,
    post₂ (leftK i) (rightK i) (r₁W i) (r₂W i) = f0 i := by decide

theorem post₂_equiv : ∀ a b c d : D4,
    post₂ (P a) (P b) (P c) (P d) = P (post₂ a b c d) := by decide

theorem post₂_K3 : ∀ a b c d : D4,
    isK3 a = true → isK3 b = true → isK3 c = true → isK3 d = true →
    isK3 (post₂ a b c d) = true := by decide

theorem post₂_mono : ∀ a b c d a' b' c' d' : D4,
    le a a' = true → le b b' = true → le c c' = true → le d d' = true →
    le (post₂ a b c d) (post₂ a' b' c' d') = true := by decide

theorem post₂_extrema : post₂ U U U U = U ∧ post₂ C C C C = C := by decide

theorem f0_two_gate_circuit :
    (∀ i : Fin 9, post₂ (leftK i) (rightK i)
      (IG (gW i) (h₁W i)) (IG (g₂W i) (h₂W i)) = f0 i) ∧
    (∀ i : Fin 9, isK3 (gW i) = true ∧ isK3 (h₁W i) = true ∧
      isK3 (g₂W i) = true ∧ isK3 (h₂W i) = true) ∧
    (∀ i j : Fin 9, relP i j →
      le (gW i) (gW j) = true ∧ le (h₁W i) (h₁W j) = true ∧
      le (g₂W i) (g₂W j) = true ∧ le (h₂W i) (h₂W j) = true) ∧
    (∀ i : Fin 9, gW (sK i) = P (gW i) ∧ h₁W (sK i) = P (h₁W i) ∧
      g₂W (sK i) = P (g₂W i) ∧ h₂W (sK i) = P (h₂W i)) := by decide

/-- A single K3 gate followed by arbitrary monotone postprocessing on the
input and gate output. This broad class strengthens the lower bound. -/
def K3OneGateCircuit (f : Fin 9 → D4) : Prop :=
  ∃ (g h : Fin 9 → D4) (M : Fin 9 → D4 → D4),
    (∀ i, isK3 (g i) = true) ∧ (∀ i, isK3 (h i) = true) ∧
    (∀ i j, relP i j → le (g i) (g j) = true) ∧
    (∀ i j, relP i j → le (h i) (h j) = true) ∧
    (∀ i, g (sK i) = P (g i)) ∧ (∀ i, h (sK i) = P (h i)) ∧
    (∀ i j v w, relP i j → le v w = true → le (M i v) (M j w) = true) ∧
    (∀ i, M i (IG (g i) (h i)) = f i)

/-- Two parallel K3 IG gates followed by a K3-preserving member of the
monotone, P-equivariant D4 clone. -/
def K3TwoGateCircuit (f : Fin 9 → D4) : Prop :=
  ∃ (g₁ h₁ g₂ h₂ : Fin 9 → D4) (M : D4 → D4 → D4 → D4 → D4),
    (∀ i, isK3 (g₁ i) = true ∧ isK3 (h₁ i) = true ∧
      isK3 (g₂ i) = true ∧ isK3 (h₂ i) = true) ∧
    (∀ i j, relP i j →
      le (g₁ i) (g₁ j) = true ∧ le (h₁ i) (h₁ j) = true ∧
      le (g₂ i) (g₂ j) = true ∧ le (h₂ i) (h₂ j) = true) ∧
    (∀ i, g₁ (sK i) = P (g₁ i) ∧ h₁ (sK i) = P (h₁ i) ∧
      g₂ (sK i) = P (g₂ i) ∧ h₂ (sK i) = P (h₂ i)) ∧
    (∀ a b c d a' b' c' d',
      le a a' = true → le b b' = true → le c c' = true → le d d' = true →
      le (M a b c d) (M a' b' c' d') = true) ∧
    (∀ a b c d, M (P a) (P b) (P c) (P d) = P (M a b c d)) ∧
    (∀ a b c d, isK3 a = true → isK3 b = true → isK3 c = true →
      isK3 d = true → isK3 (M a b c d) = true) ∧
    M U U U U = U ∧ M C C C C = C ∧
    (∀ i, M (leftK i) (rightK i)
      (IG (g₁ i) (h₁ i)) (IG (g₂ i) (h₂ i)) = f i)

/-- The concrete abstaining merge has exact K3 IG-gate cost two in this
circuit class; the D4 extension in `contradiction_is_a_resource` uses one. -/
theorem f0_exactly_two_K3_circuit :
    ¬ K3OneGateCircuit f0 ∧ K3TwoGateCircuit f0 := by
  constructor
  · rintro ⟨g, h, M, hgK, hhK, hg, hh, hgs, hhs, hMm, hrealise⟩
    apply (k3_no_one_gate g h hgK hhK hg hh hgs hhs)
    intro y z hyz hgate
    have hh := hMm y z (IG (g y) (h y)) (IG (g z) (h z)) hyz hgate
    rw [hrealise y, hrealise z] at hh
    exact hh
  · rcases f0_two_gate_circuit with ⟨hcorrect, hK, hmono, hequiv⟩
    exact ⟨gW, h₁W, g₂W, h₂W, post₂, hK, hmono, hequiv,
      post₂_mono, post₂_equiv, post₂_K3, post₂_extrema.1,
      post₂_extrema.2, hcorrect⟩

/-! The four K3 input tables themselves extend to the full D4 monotone
clone, so the construction is compatible with the original G language. -/

private def liftK3 (q : Fin 9 → D4) (a b : D4) : D4 :=
  ((List.finRange 9).any (fun i => (q i).1 && le (leftK i) a && le (rightK i) b),
   (List.finRange 9).any (fun i => (q i).2 && le (leftK i) a && le (rightK i) b))

def g₁D (a b : D4) : D4 := liftK3 gW a b
def h₁D (a b : D4) : D4 := liftK3 h₁W a b
def g₂D (a b : D4) : D4 := liftK3 g₂W a b
def h₂D (a b : D4) : D4 := liftK3 h₂W a b

/-- Each lifted input is in G on D4², restricts to the required K3 table,
and maps K3² back to K3. -/
theorem gate_inputs_extend_G :
    (∀ i : Fin 9,
      g₁D (leftK i) (rightK i) = gW i ∧
      h₁D (leftK i) (rightK i) = h₁W i ∧
      g₂D (leftK i) (rightK i) = g₂W i ∧
      h₂D (leftK i) (rightK i) = h₂W i) ∧
    (∀ a b a' b' : D4, le a a' = true → le b b' = true →
      le (g₁D a b) (g₁D a' b') = true ∧
      le (h₁D a b) (h₁D a' b') = true ∧
      le (g₂D a b) (g₂D a' b') = true ∧
      le (h₂D a b) (h₂D a' b') = true) ∧
    (∀ a b : D4,
      g₁D (P a) (P b) = P (g₁D a b) ∧
      h₁D (P a) (P b) = P (h₁D a b) ∧
      g₂D (P a) (P b) = P (g₂D a b) ∧
      h₂D (P a) (P b) = P (h₂D a b)) ∧
    (∀ a b : D4, isK3 a = true → isK3 b = true →
      isK3 (g₁D a b) = true ∧ isK3 (h₁D a b) = true ∧
      isK3 (g₂D a b) = true ∧ isK3 (h₂D a b) = true) ∧
    g₁D U U = U ∧ h₁D U U = U ∧ g₂D U U = U ∧ h₂D U U = U ∧
    g₁D C C = C ∧ h₁D C C = C ∧ g₂D C C = C ∧ h₂D C C = C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def f0_two_gate_D4_extension (a b : D4) : D4 :=
  post₂ a b (IG (g₁D a b) (h₁D a b)) (IG (g₂D a b) (h₂D a b))

theorem f0_two_gate_D4_extends : ∀ i : Fin 9,
    f0_two_gate_D4_extension (leftK i) (rightK i) = f0 i := by decide

end GapB
