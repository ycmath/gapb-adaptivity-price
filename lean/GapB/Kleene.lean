import GapB.Sound
/-!
# GapB.Kleene — "contradiction is a resource for commits"
Kleene K3 = D4 without C (dual rail with (1,1) forbidden); the only adaptive gate is IG (= SQL COALESCE).
* `one_gate_sound_K3`: a one-gate K3 realisation forces an orientation of the whole up-closure of Z ∪ sZ (by g),
  of the up-closure of Y ∪ sY (by h), **coupled** with opposite signs along every decrease (h y = P (g z)).
* `critK3_imp_critIG`: at the criterion level K3 is never cheaper than D4.
* `contradiction_is_a_resource`: the two-source merge with abstention on conflict
  f₀(v₁,v₂) = (agree → value, one unknown → the other, disagree → U) has no one-gate K3 realisation,
  while an explicit one-gate D4 circuit (which may pass through C internally) computes an extension of it.
-/
namespace GapB
open D4

def isK3 (a : D4) : Bool := !(a.1 && a.2)

theorem K3_cut : ∀ gx gz hx hz : D4, isK3 gx = true → isK3 gz = true → isK3 hx = true → isK3 hz = true →
    le gx gz = true → le hx hz = true → le (IG gx hx) (IG gz hz) = false →
    gx = U ∧ isR gz = true ∧ hx = P gz := by decide
theorem K3_up : ∀ a c : D4, isR c = true → le c a = true → isK3 a = true → a = c := by decide

section
variable {α : Type} (rel : α → α → Prop) (s : α → α) (f : α → D4)
def UpZS (w : α) : Prop := ∃ z, InZS rel s f z ∧ rel z w
def UpYS (w : α) : Prop := ∃ y, InYS rel s f y ∧ rel y w
/-- one-gate criterion in Kleene logic: two orientations, coupled -/
def CritK3 : Prop :=
  (∀ y, InY rel f y → ∀ z, InZS rel s f z → ¬ rel z y) ∧
  ∃ ℓZ ℓY : α → Bool,
    (∀ w w', UpZS rel s f w → UpZS rel s f w' → rel w w' → ℓZ w = ℓZ w') ∧
    (∀ w, UpZS rel s f w → ℓZ (s w) = !ℓZ w) ∧
    (∀ w w', UpYS rel s f w → UpYS rel s f w' → rel w w' → ℓY w = ℓY w') ∧
    (∀ w, UpYS rel s f w → ℓY (s w) = !ℓY w) ∧
    (∀ y z, Dec rel f y z → ℓY y = !ℓZ z)
end

theorem one_gate_sound_K3 {α : Type} (rel : α → α → Prop) (s : α → α) (f g h : α → D4)
    (hgK : ∀ x, isK3 (g x) = true) (hhK : ∀ x, isK3 (h x) = true)
    (hg : ∀ x z, rel x z → le (g x) (g z) = true)
    (hh : ∀ x z, rel x z → le (h x) (h z) = true)
    (hgs : ∀ x, g (s x) = P (g x)) (hhs : ∀ x, h (s x) = P (h x))
    (hf : ∀ y z, rel y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true → le (f y) (f z) = true) :
    CritK3 rel s f := by
  have key : ∀ y z, Dec rel f y z → g y = U ∧ isR (g z) = true ∧ h y = P (g z) := by
    intro y z hd
    obtain ⟨hr, h1, h0⟩ := hd
    have hcut : le (IG (g y) (h y)) (IG (g z) (h z)) = false := by
      cases hc : le (IG (g y) (h y)) (IG (g z) (h z))
      · rfl
      · have hle := hf y z hr hc
        rw [plus_drop_notle _ _ h1 h0] at hle
        exact absurd hle (by decide)
    exact K3_cut _ _ _ _ (hgK y) (hgK z) (hhK y) (hhK z) (hg y z hr) (hh y z hr) hcut
  have zsR : ∀ z, InZS rel s f z → isR (g z) = true := by
    intro z hz
    rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact (key y z hy).2.1
    · have hR := (key y (s z) hy).2.1
      rw [hgs, isR_P] at hR
      exact hR
  have ysR : ∀ y, InYS rel s f y → isR (h y) = true := by
    intro y hy
    rcases hy with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [(key y z hz).2.2, isR_P]; exact (key y z hz).2.1
    · have hR : isR (h (s y)) = true := by rw [(key (s y) z hz).2.2, isR_P]; exact (key (s y) z hz).2.1
      rw [hhs, isR_P] at hR
      exact hR
  have upZ : ∀ w, UpZS rel s f w → isR (g w) = true := by
    intro w hw
    obtain ⟨z, hz, r⟩ := hw
    rw [K3_up (g w) (g z) (zsR z hz) (hg z w r) (hgK w)]; exact zsR z hz
  have upY : ∀ w, UpYS rel s f w → isR (h w) = true := by
    intro w hw
    obtain ⟨y, hy, r⟩ := hw
    rw [K3_up (h w) (h y) (ysR y hy) (hh y w r) (hhK w)]; exact ysR y hy
  refine ⟨?_, fun w => (g w).1, fun w => (h w).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz hr
    obtain ⟨z0, hd⟩ := hy
    have hle := hg z y hr
    rw [(key y z0 hd).1, R_notle_U _ (zsR z hz)] at hle
    exact absurd hle (by decide)
  · intro w w' hw hw' hr
    show (g w).1 = (g w').1
    rw [R_le_eq _ _ (upZ w hw) (upZ w' hw') (hg w w' hr)]
  · intro w hw
    show (g (s w)).1 = !(g w).1
    rw [hgs]; exact R_flip _ (upZ w hw)
  · intro w w' hw hw' hr
    show (h w).1 = (h w').1
    rw [R_le_eq _ _ (upY w hw) (upY w' hw') (hh w w' hr)]
  · intro w hw
    show (h (s w)).1 = !(h w).1
    rw [hhs]; exact R_flip _ (upY w hw)
  · intro y z hd
    show (h y).1 = !(g z).1
    rw [(key y z hd).2.2]; exact R_flip _ (key y z hd).2.1

theorem critK3_imp_critIG {α : Type} (rel : α → α → Prop) (s : α → α) (f : α → D4) :
    CritK3 rel s f → CritIG rel s f := by
  intro h
  obtain ⟨hi, ℓZ, _, hc, hfl, _, _, _⟩ := h
  exact ⟨hi, ℓZ, fun w w' hw hw' hr => hc w w' hw.1 hw'.1 hr, fun w hw => hfl w hw.1⟩

/-! ## the concrete separation (n = 2) -/
def k3c : Nat → D4 | 1 => T | 2 => F | _ => U
def dc : Nat → D4 | 1 => T | 2 => F | 3 => C | _ => U
def enc (v : D4) : Nat := (if v.1 then 1 else 0) + (if v.2 then 2 else 0)
/-- K3² points: i = 3·v₁ + v₂ with codes 0=U 1=T 2=F -/
def relK (i j : Fin 9) : Bool :=
  (i.val / 3 == 0 || i.val / 3 == j.val / 3) && (i.val % 3 == 0 || i.val % 3 == j.val % 3)
def relP (i j : Fin 9) : Prop := relK i j = true
instance (i j : Fin 9) : Decidable (relP i j) := inferInstanceAs (Decidable (relK i j = true))
def sK (i : Fin 9) : Fin 9 := ⟨([0, 2, 1, 6, 8, 7, 3, 5, 4] : List Nat).getD i.val 0 % 9, Nat.mod_lt _ (by decide)⟩
/-- two-source merge with abstention on conflict -/
def f0 (i : Fin 9) : D4 := k3c (([0, 1, 2, 1, 1, 0, 2, 0, 2] : List Nat).getD i.val 0)

theorem not_critK3_f0 : ¬ CritK3 relP sK f0 := by
  intro hc
  obtain ⟨_, ℓZ, ℓY, _, hZf, hYc, _, hcpl⟩ := hc
  have e1 : ℓY 1 = !ℓZ 7 := hcpl 1 7 ⟨by decide, by decide, by decide⟩
  have e2 : ℓZ (sK 5) = !ℓZ 5 := hZf 5 ⟨5, Or.inl ⟨3, by decide, by decide, by decide⟩, by decide⟩
  have hs : sK 5 = 7 := by decide
  rw [hs] at e2
  have e3 : ℓY 3 = ℓY 4 := hYc 3 4 ⟨3, Or.inl ⟨5, by decide, by decide, by decide⟩, by decide⟩
    ⟨3, Or.inl ⟨5, by decide, by decide, by decide⟩, by decide⟩ (by decide)
  have e4 : ℓY 3 = !ℓZ 5 := hcpl 3 5 ⟨by decide, by decide, by decide⟩
  have e5 : ℓY 1 = ℓY 4 := hYc 1 4 ⟨1, Or.inl ⟨7, by decide, by decide, by decide⟩, by decide⟩
    ⟨3, Or.inl ⟨5, by decide, by decide, by decide⟩, by decide⟩ (by decide)
  revert e1 e2 e3 e4 e5
  generalize ℓY 1 = a; generalize ℓY 3 = b; generalize ℓY 4 = c; generalize ℓZ 5 = d; generalize ℓZ 7 = e
  revert a b c d e; decide

/-- no one-gate K3 (COALESCE) realisation of f₀, in preservation form
(implied by any circuit form f₀ = M(x, IG(g x, h x)) with M monotone) -/
theorem k3_no_one_gate : ∀ g h : Fin 9 → D4,
    (∀ i, isK3 (g i) = true) → (∀ i, isK3 (h i) = true) →
    (∀ i j, relP i j → le (g i) (g j) = true) → (∀ i j, relP i j → le (h i) (h j) = true) →
    (∀ i, g (sK i) = P (g i)) → (∀ i, h (sK i) = P (h i)) →
    ¬ (∀ y z, relP y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true → le (f0 y) (f0 z) = true) := by
  intro g h hgK hhK hg hh hgs hhs hf
  exact not_critK3_f0 (one_gate_sound_K3 relP sK f0 g h hgK hhK hg hh hgs hhs hf)

/-- D4² as the rail cube: x ∈ Fin 16, order = bitwise inclusion -/
def rel16 (x z : Fin 16) : Bool := (x.val &&& z.val) == x.val
def s16 (x : Fin 16) : Fin 16 := ⟨([0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15] : List Nat).getD x.val 0 % 16, Nat.mod_lt _ (by decide)⟩
def emb (i : Fin 9) : Fin 16 := ⟨([0, 4, 8, 1, 5, 9, 2, 6, 10] : List Nat).getD i.val 0 % 16, Nat.mod_lt _ (by decide)⟩
def FT (x : Fin 16) : D4 := dc (([0, 1, 2, 3, 1, 1, 0, 0, 2, 0, 2, 0, 3, 0, 0, 3] : List Nat).getD x.val 0)
def gT (x : Fin 16) : D4 := dc (([0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 2, 1, 3] : List Nat).getD x.val 0)
def hT (x : Fin 16) : D4 := dc (([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List Nat).getD x.val 0)
def MT (x : Fin 16) (v : D4) : D4 := dc (([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3] : List Nat).getD (x.val * 4 + enc v) 0)

theorem g_in_G : (∀ x z : Fin 16, rel16 x z = true → le (gT x) (gT z) = true) ∧
    (∀ x, gT (s16 x) = P (gT x)) ∧ gT 0 = U ∧ gT 15 = C := by decide
theorem h_in_G : (∀ x z : Fin 16, rel16 x z = true → le (hT x) (hT z) = true) ∧
    (∀ x, hT (s16 x) = P (hT x)) ∧ hT 0 = U ∧ hT 15 = C := by decide
theorem M_in_G : (∀ x z : Fin 16, ∀ v w : D4, rel16 x z = true → le v w = true → le (MT x v) (MT z w) = true) ∧
    (∀ x : Fin 16, ∀ v : D4, MT (s16 x) (P v) = P (MT x v)) ∧ MT 0 U = U ∧ MT 15 C = C := by decide
theorem D4_one_gate : ∀ x : Fin 16, FT x = MT x (IG (gT x) (hT x)) := by decide
theorem extends_f0 : ∀ i : Fin 9, FT (emb i) = f0 i := by decide

/-- The D4 gate necessarily uses C on K3 inputs (otherwise `k3_no_one_gate` would apply to its restriction). -/
theorem routes_through_C : ∃ i : Fin 9, gT (emb i) = C ∨ hT (emb i) = C := by decide

/-- **Contradiction is a resource.** The same K3 behaviour f₀ needs ≥ 2 COALESCE-commits in Kleene logic,
but 1 commit in Belnap D4 (whose single gate and monotone wiring may route through C). -/
theorem contradiction_is_a_resource :
    (∀ g h : Fin 9 → D4,
      (∀ i, isK3 (g i) = true) → (∀ i, isK3 (h i) = true) →
      (∀ i j, relP i j → le (g i) (g j) = true) → (∀ i j, relP i j → le (h i) (h j) = true) →
      (∀ i, g (sK i) = P (g i)) → (∀ i, h (sK i) = P (h i)) →
      ¬ (∀ y z, relP y z → le (IG (g y) (h y)) (IG (g z) (h z)) = true → le (f0 y) (f0 z) = true)) ∧
    (∃ (Fx gx hx : Fin 16 → D4) (Mx : Fin 16 → D4 → D4),
      (∀ x z : Fin 16, rel16 x z = true → le (gx x) (gx z) = true) ∧ (∀ x, gx (s16 x) = P (gx x)) ∧
      (∀ x z : Fin 16, rel16 x z = true → le (hx x) (hx z) = true) ∧ (∀ x, hx (s16 x) = P (hx x)) ∧
      (∀ x z : Fin 16, ∀ v w : D4, rel16 x z = true → le v w = true → le (Mx x v) (Mx z w) = true) ∧
      (∀ x : Fin 16, ∀ v : D4, Mx (s16 x) (P v) = P (Mx x v)) ∧
      (∀ x, Fx x = Mx x (IG (gx x) (hx x))) ∧ (∀ i : Fin 9, Fx (emb i) = f0 i)) :=
  ⟨k3_no_one_gate, FT, gT, hT, MT, g_in_G.1, g_in_G.2.1, h_in_G.1, h_in_G.2.1, M_in_G.1, M_in_G.2.1,
    D4_one_gate, extends_f0⟩

end GapB
