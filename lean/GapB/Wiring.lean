import GapB.Sound

/-!
# GapB.Wiring — General 2-gate DAG soundness and finite D4 join-extension
1. `TwoGateDAG` / `TwoGateParallel`: arbitrary 2-gate adaptive DAGs over `G ∪ {IG, DG}`
   (all 4 gate pairs `first_is_IG, second_is_IG : Bool`, sharing input `x` and `r₁` arbitrarily
   into `(g₂, h₂, M)`), proved sound (`two_gate_dag_sound`) and discharged by `cert`
   (`no_two_gate_dag_of_certificate`).
2. `joinExt` / `d4_join_extension`: constructive finite preservation-to-circuit join extension
   yielding an explicit monotone, `P`-equivariant, extremal postprocessor `M : (Fin k → D4) → D4`.
-/

namespace GapB
open D4

/-- Adaptive gate operator indexed by `isIG : Bool` (`true ↦ IG`, `false ↦ DG`). -/
def gateOp (isIG : Bool) (v c : D4) : D4 :=
  if isIG then IG v c else DG v c

theorem gateOp_equiv (isIG : Bool) (v c : D4) :
    P (gateOp isIG v c) = gateOp isIG (P v) (P c) := by
  cases isIG <;> simp [gateOp, IG_equiv, DG_equiv]

private theorem le_P_eq : ∀ a b : D4, le (P a) (P b) = le a b := by decide
private theorem le_C_true : ∀ a : D4, le a C = true := by decide
private theorem le_U_eq : ∀ a : D4, le a U = true → a = U := by decide
private theorem le_fst_of_le : ∀ a b : D4, le a b = true → a.1 = true → b.1 = true := by decide
private theorem le_snd_of_le : ∀ a b : D4, le a b = true → a.2 = true → b.2 = true := by decide

section Wiring
variable {α : Type} [DecidableEq α] (rel : α → α → Prop) (bot top : α)

/-- General 2-gate adaptive `gapB-circuit` DAG over `G ∪ {IG, DG}`:
gate 1 receives `G`-wires `(g₁ x, h₁ x)` and emits `r₁ x`;
gate 2 receives `G`-combiners `(g₂ x (r₁ x), h₂ x (r₁ x))` and emits `r₂ x`;
postprocessor `M` combines `(x, r₁ x, r₂ x)` monotonically. -/
structure TwoGateDAG (s : α → α) (f : α → D4) where
  first_is_IG : Bool
  second_is_IG : Bool
  g₁ : α → D4
  h₁ : α → D4
  hg₁ : ∀ x z, rel x z → le (g₁ x) (g₁ z) = true
  hh₁ : ∀ x z, rel x z → le (h₁ x) (h₁ z) = true
  hbot₁ : h₁ bot = U
  htop₁ : h₁ top = C
  hgs₁ : ∀ x, g₁ (s x) = P (g₁ x)
  hhs₁ : ∀ x, h₁ (s x) = P (h₁ x)
  g₂ : α → D4 → D4
  h₂ : α → D4 → D4
  hg₂ : ∀ x z v w, rel x z → le v w = true → le (g₂ x v) (g₂ z w) = true
  hh₂ : ∀ x z v w, rel x z → le v w = true → le (h₂ x v) (h₂ z w) = true
  hgs₂ : ∀ x v, g₂ (s x) (P v) = P (g₂ x v)
  M : α → D4 → D4 → D4
  hM : ∀ x z v₁ w₁ v₂ w₂, rel x z → le v₁ w₁ = true → le v₂ w₂ = true →
    le (M x v₁ v₂) (M z w₁ w₂) = true
  hrealise : ∀ x,
    let r₁ := gateOp first_is_IG (g₁ x) (h₁ x)
    let r₂ := gateOp second_is_IG (g₂ x r₁) (h₂ x r₁)
    f x = M x r₁ r₂

/-- Parallel 2-gate `gapB-circuit` where gate 2 reads only the primary input `x`. -/
structure TwoGateParallel (s : α → α) (f : α → D4) where
  first_is_IG : Bool
  second_is_IG : Bool
  g₁ : α → D4
  h₁ : α → D4
  hg₁ : ∀ x z, rel x z → le (g₁ x) (g₁ z) = true
  hh₁ : ∀ x z, rel x z → le (h₁ x) (h₁ z) = true
  hbot₁ : h₁ bot = U
  htop₁ : h₁ top = C
  hgs₁ : ∀ x, g₁ (s x) = P (g₁ x)
  hhs₁ : ∀ x, h₁ (s x) = P (h₁ x)
  g₂ : α → D4
  h₂ : α → D4
  hg₂ : ∀ x z, rel x z → le (g₂ x) (g₂ z) = true
  hh₂ : ∀ x z, rel x z → le (h₂ x) (h₂ z) = true
  hgs₂ : ∀ x, g₂ (s x) = P (g₂ x)
  M : α → D4 → D4 → D4
  hM : ∀ x z v₁ w₁ v₂ w₂, rel x z → le v₁ w₁ = true → le v₂ w₂ = true →
    le (M x v₁ v₂) (M z w₁ w₂) = true
  hrealise : ∀ x,
    let r₁ := gateOp first_is_IG (g₁ x) (h₁ x)
    let r₂ := gateOp second_is_IG (g₂ x) (h₂ x)
    f x = M x r₁ r₂

/-- Every parallel 2-gate circuit embeds cleanly into `TwoGateDAG`. -/
def two_gate_parallel_to_dag {s : α → α} {f : α → D4}
    (C : TwoGateParallel rel bot top s f) : TwoGateDAG rel bot top s f where
  first_is_IG := C.first_is_IG
  second_is_IG := C.second_is_IG
  g₁ := C.g₁
  h₁ := C.h₁
  hg₁ := C.hg₁
  hh₁ := C.hh₁
  hbot₁ := C.hbot₁
  htop₁ := C.htop₁
  hgs₁ := C.hgs₁
  hhs₁ := C.hhs₁
  g₂ := fun x _ => C.g₂ x
  h₂ := fun x _ => C.h₂ x
  hg₂ := fun x z _ _ hxz _ => C.hg₂ x z hxz
  hh₂ := fun x z _ _ hxz _ => C.hh₂ x z hxz
  hgs₂ := fun x _ => C.hgs₂ x
  M := C.M
  hM := C.hM
  hrealise := C.hrealise

/-- Reduction of any 2-gate DAG with `first_is_IG = true` to `TwoGateIG`. -/
def dagToTwoGateIG {s : α → α} {f : α → D4}
    (D : TwoGateDAG rel bot top s f) (hIG : D.first_is_IG = true) :
    TwoGateIG rel bot s f where
  g₁ := D.g₁
  h₁ := D.h₁
  hg₁ := D.hg₁
  hh₁ := D.hh₁
  hbot := D.hbot₁
  hgs₁ := D.hgs₁
  g₂ := fun x => D.g₂ x (IG (D.g₁ x) (D.h₁ x))
  h₂ := fun x => D.h₂ x (IG (D.g₁ x) (D.h₁ x))
  hg₂ := fun x z h => D.hg₂ x z _ _ h.1 h.2
  hh₂ := fun x z h => D.hh₂ x z _ _ h.1 h.2
  hgs₂ := fun x => by
    have hr : IG (D.g₁ (s x)) (D.h₁ (s x)) = P (IG (D.g₁ x) (D.h₁ x)) := by
      rw [D.hgs₁ x, D.hhs₁ x, IG_equiv]
    rw [hr, D.hgs₂]
  second_is_IG := D.second_is_IG
  hf := fun y z hyz h2 => by
    have hfy := D.hrealise y
    have hfz := D.hrealise z
    dsimp only at hfy hfz
    simp only [gateOp, hIG] at hfy hfz
    rw [hfy, hfz]
    have hg₂' : (if D.second_is_IG then IG else DG) = gateOp D.second_is_IG := by
      cases D.second_is_IG <;> rfl
    rw [hg₂'] at h2
    exact D.hM y z _ _ _ _ hyz.1 hyz.2 h2

/-- Reduction of any 2-gate DAG with `first_is_IG = false` to `TwoGateDG`. -/
def dagToTwoGateDG {s : α → α} {f : α → D4}
    (D : TwoGateDAG rel bot top s f) (hDG : D.first_is_IG = false) :
    TwoGateDG rel top s f where
  g₁ := D.g₁
  h₁ := D.h₁
  hg₁ := D.hg₁
  hh₁ := D.hh₁
  htop := D.htop₁
  hgs₁ := D.hgs₁
  g₂ := fun x => D.g₂ x (DG (D.g₁ x) (D.h₁ x))
  h₂ := fun x => D.h₂ x (DG (D.g₁ x) (D.h₁ x))
  hg₂ := fun x z h => D.hg₂ x z _ _ h.1 h.2
  hh₂ := fun x z h => D.hh₂ x z _ _ h.1 h.2
  hgs₂ := fun x => by
    have hr : DG (D.g₁ (s x)) (D.h₁ (s x)) = P (DG (D.g₁ x) (D.h₁ x)) := by
      rw [D.hgs₁ x, D.hhs₁ x, DG_equiv]
    rw [hr, D.hgs₂]
  second_is_IG := D.second_is_IG
  hf := fun y z hyz h2 => by
    have hfy := D.hrealise y
    have hfz := D.hrealise z
    dsimp only at hfy hfz
    simp only [gateOp, hDG] at hfy hfz
    rw [hfy, hfz]
    have hg₂' : (if D.second_is_IG then IG else DG) = gateOp D.second_is_IG := by
      cases D.second_is_IG <;> rfl
    rw [hg₂'] at h2
    exact D.hM y z _ _ _ _ hyz.1 hyz.2 h2

/-- **Two-gate DAG soundness (all 4 gate pairs).** Any `TwoGateDAG` realisation of `f`
satisfies the corresponding one-gate criterion over the max-cut preorder `relIG` or `relDG`. -/
theorem two_gate_dag_sound (s : α → α) (f : α → D4) (D : TwoGateDAG rel bot top s f) :
    (D.first_is_IG = true → D.second_is_IG = true → CritIG (relIG rel bot D.g₁) s f) ∧
    (D.first_is_IG = true → D.second_is_IG = false → CritDG (relIG rel bot D.g₁) s f) ∧
    (D.first_is_IG = false → D.second_is_IG = true → CritIG (relDG rel top D.g₁) s f) ∧
    (D.first_is_IG = false → D.second_is_IG = false → CritDG (relDG rel top D.g₁) s f) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact (two_gate_IG_first rel bot s f (dagToTwoGateIG rel bot top D h1)).1 h2
  · exact (two_gate_IG_first rel bot s f (dagToTwoGateIG rel bot top D h1)).2 h2
  · exact (two_gate_DG_first rel top s f (dagToTwoGateDG rel bot top D h1)).1 h2
  · exact (two_gate_DG_first rel top s f (dagToTwoGateDG rel bot top D h1)).2 h2

/-- **Certificate form for all 2-gate DAGs.** Discharging the exact 4-criterion hypothesis
`cert` of `no_two_gate_of_certificate` rules out EVERY 2-gate DAG over `G ∪ {IG, DG}`. -/
theorem no_two_gate_dag_of_certificate (s : α → α) (f : α → D4)
    (cert : ∀ g : α → D4, (∀ x z, rel x z → le (g x) (g z) = true) → (∀ x, g (s x) = P (g x)) →
      ¬ CritIG (relIG rel bot g) s f ∧ ¬ CritDG (relIG rel bot g) s f ∧
      ¬ CritIG (relDG rel top g) s f ∧ ¬ CritDG (relDG rel top g) s f) :
    TwoGateDAG rel bot top s f → False := by
  intro D
  have c := cert D.g₁ D.hg₁ D.hgs₁
  have s := two_gate_dag_sound rel bot top s f D
  cases h1 : D.first_is_IG <;> cases h2 : D.second_is_IG
  · exact c.2.2.2 (s.2.2.2 h1 h2)
  · exact c.2.2.1 (s.2.2.1 h1 h2)
  · exact c.2.1 (s.2.1 h1 h2)
  · exact c.1 (s.1 h1 h2)

end Wiring

/-! ## Finite D4 preservation-to-circuit join extension -/

/-- Pointwise `≤_k` comparison on finite `D4` wire vectors `Fin k → D4`. -/
def wireLe {k : Nat} (u v : Fin k → D4) : Bool :=
  (List.finRange k).all (fun j => le (u j) (v j))

private theorem wireLe_iff {k : Nat} (u v : Fin k → D4) :
    wireLe u v = true ↔ ∀ j : Fin k, le (u j) (v j) = true := by
  simp [wireLe, List.all_eq_true, List.mem_finRange]

private theorem wireLe_refl {k : Nat} (u : Fin k → D4) : wireLe u u = true :=
  (wireLe_iff u u).2 (fun j => le_refl' (u j))

private theorem wireLe_mono {k : Nat} {a u v : Fin k → D4}
    (hau : wireLe a u = true) (huv : ∀ j : Fin k, le (u j) (v j) = true) :
    wireLe a v = true := by
  rw [wireLe_iff] at hau ⊢
  intro j
  exact le_trans' _ _ _ (hau j) (huv j)

private theorem wireLe_P {k : Nat} (u v : Fin k → D4) :
    wireLe (fun j => P (u j)) (fun j => P (v j)) = wireLe u v := by
  apply Bool.eq_iff_iff.2
  simp [wireLe_iff, le_P_eq]

private theorem le_iff_bits : ∀ a b : D4,
    le a b = true ↔ (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true) := by decide
private theorem le_P_left : ∀ a b : D4, le (P a) b = le a (P b) := by decide

private theorem wireLe_P_left {k : Nat} (u v : Fin k → D4) :
    wireLe (fun j => P (u j)) v = wireLe u (fun j => P (v j)) := by
  apply Bool.eq_iff_iff.2
  simp [wireLe_iff, le_P_left]

/-- Explicit monotone join-extension postprocessor from a finite domain `Fin N` with wires `w`:
`(joinExt f w v).1` fires when `v` dominates some `w x` with `(f x).1 = true`, and `.2` when `v`
dominates some `w x` with `(f x).2 = true`. -/
def joinExt {N k : Nat} (f : Fin N → D4) (w : Fin N → Fin k → D4) (v : Fin k → D4) : D4 :=
  ((List.finRange N).any (fun x => (f x).1 && wireLe (w x) v),
   (List.finRange N).any (fun x => (f x).2 && wireLe (w x) v))

/-- **General finite `D4` join extension lemma.** Any `P`-equivariant finite target `f : Fin N → D4`
that preserves the pointwise order of `P`-equivariant wires `w : Fin N → Fin k → D4` (and maps
all-`U` wires to `U` and hits `C`) extends constructively via `joinExt f w` to a monotone,
`P`-equivariant, extremal postprocessor `M : (Fin k → D4) → D4` with `M (w x) = f x`. -/
theorem d4_join_extension {N k : Nat} (s : Fin N → Fin N)
    (f : Fin N → D4) (w : Fin N → Fin k → D4)
    (hfs : ∀ x, f (s x) = P (f x))
    (hws : ∀ x j, w (s x) j = P (w x j))
    (hpres : ∀ x y : Fin N, (∀ j : Fin k, le (w x j) (w y j) = true) → le (f x) (f y) = true)
    (hbot : ∀ x : Fin N, (∀ j : Fin k, w x j = U) → f x = U)
    (htop : ∃ x : Fin N, f x = C) :
    (∀ x : Fin N, joinExt f w (w x) = f x) ∧
    (∀ u v : Fin k → D4, (∀ j : Fin k, le (u j) (v j) = true) →
      le (joinExt f w u) (joinExt f w v) = true) ∧
    (∀ v : Fin k → D4, joinExt f w (fun j => P (v j)) = P (joinExt f w v)) ∧
    joinExt f w (fun _ => U) = U ∧
    joinExt f w (fun _ => C) = C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    apply Prod.ext
    · apply Bool.eq_iff_iff.2
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor
      · rintro ⟨x, hx1, hxy⟩
        rw [wireLe_iff] at hxy
        exact le_fst_of_le _ _ (hpres x y hxy) hx1
      · intro hy1
        exact ⟨y, hy1, wireLe_refl (w y)⟩
    · apply Bool.eq_iff_iff.2
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor
      · rintro ⟨x, hx2, hxy⟩
        rw [wireLe_iff] at hxy
        exact le_snd_of_le _ _ (hpres x y hxy) hx2
      · intro hy2
        exact ⟨y, hy2, wireLe_refl (w y)⟩
  · intro u v huv
    rw [le_iff_bits]
    refine ⟨?_, ?_⟩
    · simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      rintro ⟨a, ha1, hau⟩
      exact ⟨a, ha1, wireLe_mono hau huv⟩
    · simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      rintro ⟨a, ha2, hau⟩
      exact ⟨a, ha2, wireLe_mono hau huv⟩
  · intro v
    apply Prod.ext
    · show (joinExt f w (fun j => P (v j))).1 = (joinExt f w v).2
      apply Bool.eq_iff_iff.2
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor
      · rintro ⟨x, hx1, hxv⟩
        refine ⟨s x, ?_, ?_⟩
        · rw [hfs]; exact hx1
        · have hw : w (s x) = fun j => P (w x j) := funext (hws x)
          rw [hw, wireLe_P_left]; exact hxv
      · rintro ⟨x, hx2, hxv⟩
        refine ⟨s x, ?_, ?_⟩
        · rw [hfs]; exact hx2
        · have hw : w (s x) = fun j => P (w x j) := funext (hws x)
          rw [hw, ← wireLe_P_left, funext (fun j => P_invol (w x j))]
          exact hxv
    · show (joinExt f w (fun j => P (v j))).2 = (joinExt f w v).1
      apply Bool.eq_iff_iff.2
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor
      · rintro ⟨x, hx2, hxv⟩
        refine ⟨s x, ?_, ?_⟩
        · rw [hfs]; exact hx2
        · have hw : w (s x) = fun j => P (w x j) := funext (hws x)
          rw [hw, wireLe_P_left]; exact hxv
      · rintro ⟨x, hx1, hxv⟩
        refine ⟨s x, ?_, ?_⟩
        · rw [hfs]; exact hx1
        · have hw : w (s x) = fun j => P (w x j) := funext (hws x)
          rw [hw, ← wireLe_P_left, funext (fun j => P_invol (w x j))]
          exact hxv
  · apply Prod.ext
    · cases hb : (joinExt f w (fun _ => U)).1
      · rfl
      · simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hb
        rcases hb with ⟨x, hx1, hxu⟩
        rw [wireLe_iff] at hxu
        have hfx : f x = U := hbot x (fun j => le_U_eq _ (hxu j))
        rw [hfx] at hx1
        exact absurd hx1 (by decide)
    · cases hb : (joinExt f w (fun _ => U)).2
      · rfl
      · simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hb
        rcases hb with ⟨x, hx2, hxu⟩
        rw [wireLe_iff] at hxu
        have hfx : f x = U := hbot x (fun j => le_U_eq _ (hxu j))
        rw [hfx] at hx2
        exact absurd hx2 (by decide)
  · rcases htop with ⟨xtop, hxtop⟩
    apply Prod.ext
    · show (joinExt f w (fun _ => C)).1 = true
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨xtop, by rw [hxtop]; rfl, (wireLe_iff _ _).2 (fun j => le_C_true _)⟩
    · show (joinExt f w (fun _ => C)).2 = true
      simp only [joinExt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨xtop, by rw [hxtop]; rfl, (wireLe_iff _ _).2 (fun j => le_C_true _)⟩

end GapB
