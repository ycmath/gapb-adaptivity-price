import GapB
open GapB

-- GapB.Basic (27 theorems)
#print axioms GapB.le_refl'
#print axioms GapB.le_trans'
#print axioms GapB.le_antisymm'
#print axioms GapB.P_mono
#print axioms GapB.P_invol
#print axioms GapB.tau_antitone
#print axioms GapB.isR_P
#print axioms GapB.IG_equiv
#print axioms GapB.DG_equiv
#print axioms GapB.tau_IG
#print axioms GapB.IG_cut
#print axioms GapB.DG_cut
#print axioms GapB.IG_dominance
#print axioms GapB.DG_dominance
#print axioms GapB.maxcut_IG_char
#print axioms GapB.maxcut_DG_char
#print axioms GapB.plus_drop_notle
#print axioms GapB.band_isR
#print axioms GapB.R_le_eq
#print axioms GapB.R_notle_U
#print axioms GapB.C_notle_R
#print axioms GapB.R_flip
#print axioms GapB.sign_no_flip
#print axioms GapB.sign_P
#print axioms GapB.med_mono
#print axioms GapB.med_equiv
#print axioms GapB.med_single_fault

-- GapB.Sound (9 theorems)
#print axioms GapB.one_gate_sound_IG
#print axioms GapB.one_gate_sound_DG
#print axioms GapB.label_const_on_conn
#print axioms GapB.not_labelable_of_invariant
#print axioms GapB.relIG_sub
#print axioms GapB.relDG_sub
#print axioms GapB.two_gate_IG_first
#print axioms GapB.two_gate_DG_first
#print axioms GapB.no_two_gate_of_certificate

-- GapB.Kleene (13 theorems)
#print axioms GapB.K3_cut
#print axioms GapB.K3_up
#print axioms GapB.one_gate_sound_K3
#print axioms GapB.critK3_imp_critIG
#print axioms GapB.not_critK3_f0
#print axioms GapB.k3_no_one_gate
#print axioms GapB.g_in_G
#print axioms GapB.h_in_G
#print axioms GapB.M_in_G
#print axioms GapB.D4_one_gate
#print axioms GapB.extends_f0
#print axioms GapB.routes_through_C
#print axioms GapB.contradiction_is_a_resource

-- GapB.KleeneComplete (14 theorems)
#print axioms GapB.critK3_complete
#print axioms GapB.critK3_iff_preservation
#print axioms GapB.every_D4_one_gate_routes_through_C
#print axioms GapB.f0_two_K3_preservation
#print axioms GapB.f0_exactly_two_K3_preservation
#print axioms GapB.post₂_matches
#print axioms GapB.post₂_equiv
#print axioms GapB.post₂_K3
#print axioms GapB.post₂_mono
#print axioms GapB.post₂_extrema
#print axioms GapB.f0_two_gate_circuit
#print axioms GapB.f0_exactly_two_K3_circuit
#print axioms GapB.gate_inputs_extend_G
#print axioms GapB.f0_two_gate_D4_extends

-- GapB.Sanity (3 theorems)
#print axioms GapB.routes_nonvacuous
#print axioms GapB.K3Preservation_inhabited
#print axioms GapB.K3OneGateCircuit_inhabited

-- GapB.Wiring (1 def + 4 theorems)
#print axioms GapB.two_gate_parallel_to_dag
#print axioms GapB.gateOp_equiv
#print axioms GapB.two_gate_dag_sound
#print axioms GapB.no_two_gate_dag_of_certificate
#print axioms GapB.d4_join_extension

-- GapB.W50Upper (13 theorems)
#print axioms GapB.W50_table_parity
#print axioms GapB.s64_invol
#print axioms GapB.rel64_refl
#print axioms GapB.rel64_trans
#print axioms GapB.dv_s64
#print axioms GapB.W50_equiv
#print axioms GapB.W50_extrema
#print axioms GapB.W50_dec_ge_one
#print axioms GapB.W50_no_two_decreases
#print axioms GapB.W50_dec_le_one
#print axioms GapB.hmax_W50_eq_if
#print axioms GapB.W50_three_IG_gate_pres
#print axioms GapB.W50_three_IG_gate_circuit

-- GapB.KleeneGap (10 theorems)
#print axioms GapB.fH3_isK3
#print axioms GapB.fH3_equiv
#print axioms GapB.fH3_bot
#print axioms GapB.fH3_essential
#print axioms GapB.fH3_one_gate_K3_preservation
#print axioms GapB.fH3_one_gate_D4_circuit_C_free_gate
#print axioms GapB.fH3_every_one_gate_postprocessor_routes_through_C
#print axioms GapB.fH3_no_one_gate_K3_circuit
#print axioms GapB.fH3_two_gate_K3_circuit
#print axioms GapB.car_o04_preservation_circuit_gap
