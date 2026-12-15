import GapB.KleeneComplete
/-! Non-vacuity checks for the audited statements (independent of their proofs). -/
namespace GapB
open D4
/-- the hypotheses of `every_D4_one_gate_routes_through_C` are jointly satisfiable:
the explicit v0.2 circuit instantiates them -/
theorem routes_nonvacuous : ∃ i : Fin 9, gT (emb i) = C ∨ hT (emb i) = C :=
  every_D4_one_gate_routes_through_C gT hT MT g_in_G.1 h_in_G.1 g_in_G.2.1 h_in_G.2.1 M_in_G.1
    (fun i => by rw [← extends_f0 i, D4_one_gate])
/-- the K3 preservation class is inhabited (constant-U gates), so `¬ K3Preservation relP sK f0`
is a statement about a nonempty search space -/
theorem K3Preservation_inhabited : K3Preservation relP sK (fun _ => U) :=
  ⟨fun _ => U, fun _ => U, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
/-- the one-gate circuit class of the lower bound is inhabited -/
theorem K3OneGateCircuit_inhabited : K3OneGateCircuit (fun _ => U) :=
  ⟨fun _ => U, fun _ => U, fun _ _ => U, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
end GapB
