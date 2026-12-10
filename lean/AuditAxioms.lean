/-
  AuditAxioms.lean
  Exhaustive axiom audit of all 49 headline declarations across:
    - OrderedFieldCore.lean (8)
    - StroboscopicMaintenance.lean (11)
    - SecularBreakdown.lean (10)
    - CombesThomasAndThermal.lean (10)
    - ProxyAndDimensions.lean (10)
  Every audited theorem must depend strictly on [propext, Classical.choice, Quot.sound]
  (zero sorryAx, zero Lean.ofReduceBool, zero Lean.trustCompiler).
-/

import OrderedFieldCore
import StroboscopicMaintenance
import SecularBreakdown
import CombesThomasAndThermal
import ProxyAndDimensions

open OCM

-- OrderedFieldCore (8 headline declarations)
#print axioms f_sq_nonneg
#print axioms f_inv_pos
#print axioms f_inv_le_inv
#print axioms f_two_mul_le_sq_add_sq
#print axioms f_pow_pos
#print axioms f_pow_le_pow
#print axioms el_ln_inv
#print axioms el_one_sub_inv_le_ln

-- StroboscopicMaintenance (11 headline declarations)
#print axioms entropy_production_split
#print axioms unconditional_power_bound
#print axioms diagonal_contraction_coherence_bound
#print axioms eps_efficient_extra_power_bound
#print axioms free_baseline_extra_power_bound
#print axioms unlinked_pair_arbitrarily_negative
#print axioms covariant_incoherent_battery_nogo
#print axioms covariant_single_cycle_battery_budget
#print axioms joint_work_coherence_conservation
#print axioms maclaurin_term_domination
#print axioms stroboscopic_binary_entropy_log_lower

-- SecularBreakdown (10 headline declarations)
#print axioms dimer_charpoly_roots
#print axioms overdamped_rationalization_identity
#print axioms overdamped_lower_sandwich
#print axioms overdamped_upper_sandwich
#print axioms overdamped_population_sandwich
#print axioms overdamped_strictly_below_secular_plateau
#print axioms exceptional_point_continuity
#print axioms secular_threshold_characterization
#print axioms ring_secular_delocalization_weight
#print axioms open_chain_secular_delocalization_weight

-- CombesThomasAndThermal (10 headline declarations)
#print axioms dispersion_subgap_cosh_gt_one
#print axioms dispersion_critical_mu2_cosh_eq_one
#print axioms dispersion_inband_cosh_le_one
#print axioms green_prefactor_lower_bound
#print axioms green_prefactor_upper_bound
#print axioms schur_rate_two_sided_envelope
#print axioms thermal_discriminant_norm_identity
#print axioms thermal_floor_zero_at_T0_clean
#print axioms thermal_floor_nonperturbative_lower
#print axioms thermal_floor_nonperturbative_upper

-- ProxyAndDimensions (10 headline declarations)
#print axioms dim_v1_rhs_mismatch
#print axioms dim_v2_rhs_is_power
#print axioms dim_stroboscopic_ratio_is_power
#print axioms two_sided_power_envelope_sound
#print axioms rip_upper_cannot_imply_power_lower
#print axioms proxy_admissible_homogeneous_zero
#print axioms ballistic_arrival_false_positive
#print axioms ballistic_factorial_decay_monotone
#print axioms d3_ceiling_floor_ratio_witness
#print axioms ceiling_cannot_lower_bound_minimal_power
