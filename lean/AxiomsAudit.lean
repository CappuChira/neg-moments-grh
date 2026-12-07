import MertensRH

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Standalone kernel-dependency audit of every exported theorem. -/

#print axioms MertensRH.hankelMain_one
#print axioms MertensRH.hankelMain_nat
#print axioms MertensRH.generalizedMobius_one
#print axioms MertensRH.generalizedMobius_at_one
#print axioms MertensRH.liouville_pole_margin
#print axioms MertensRH.successful_bandwidth_lower
#print axioms MertensRH.badScaleV_pos
#print axioms MertensRH.exists_bad_scale_threshold
#print axioms MertensRH.kappa_pos
#print axioms MertensRH.concave_log_bound
#print axioms MertensRH.logarithmic_block_bound
#print axioms MertensRH.floor_block_inequality
#print axioms MertensRH.high_tail_convergence
#print axioms MertensRH.z_one_add_log_inv_le_one
#print axioms MertensRH.middle_parameters_eventually
#print axioms MertensRH.middle_scale_controls
#print axioms MertensRH.scale_log_budget
#print axioms MertensRH.middle_band_deficit
#print axioms MertensRH.last_qBlock_le
#print axioms MertensRH.last_block_envelope
#print axioms MertensRH.bad_scale_lower
#print axioms MertensRH.contourScale_pos
#print axioms MertensRH.contourScale_eq_exp
#print axioms MertensRH.contour_balance_first
#print axioms MertensRH.optimalA_bounds
#print axioms MertensRH.contour_balance_upper
#print axioms MertensRH.contour_balance_optimal_lower
#print axioms MertensRH.contour_balance_lower
#print axioms MertensRH.top_edge_exponent
#print axioms MertensRH.top_edge_split
#print axioms MertensRH.zero_free_disk_geometry
#print axioms MertensRH.euler_maclaurin_numeric
#print axioms MertensRH.euler_maclaurin_disk_bound
#print axioms MertensRH.euler_maclaurin_zero_free
#print axioms MertensRH.disk_G_ne_zero
#print axioms MertensRH.euler_maclaurin_model
#print axioms MertensRH.hankel_exponent_lt
#print axioms MertensRH.hankel_sign
#print axioms MertensRH.exists_blockCriterion
#print axioms MertensRH.leastJ_spec
#print axioms MertensRH.leastJ_min
#print axioms MertensRH.leastJ_eq_four
#print axioms MertensRH.dynamic_previous
#print axioms MertensRH.dynamic_H_upper
#print axioms MertensRH.dynamic_bandwidth
#print axioms MertensRH.eventually_linear_log
#print axioms MertensRH.bandwidth_log_upper
#print axioms MertensRH.exists_bandwidth_threshold
#print axioms MertensRH.bandwidthConstant_pos
#print axioms MertensRH.exists_dynamic_log_threshold
#print axioms MertensRH.exists_uniform_slope_threshold
#print axioms MertensRH.primitiveCount_seven
#print axioms MertensRH.primitiveGram_model
#print axioms MertensRH.divisor_budget_model
#print axioms MertensRH.squarefreeMass_seven
#print axioms MertensRH.conductor_length_model
#print axioms MertensRH.normalizedGram_model
#print axioms MertensRH.normalizedGram_model_bound
#print axioms MertensRH.extension_energy
#print axioms MertensRH.normalized_primitive_gram_norm_le_two
#print axioms MertensRH.normalized_primitive_gram_log_length
#print axioms MertensRH.gram_diagonal
#print axioms MertensRH.gram_symmetric
#print axioms MertensRH.gram_abs_le
#print axioms MertensRH.residue_filter_subset
#print axioms MertensRH.gram_offdiag_row
#print axioms MertensRH.divisorMass_le_squarefreeMass
#print axioms MertensRH.gram_row_budget
#print axioms MertensRH.exp_neg_mem
#print axioms MertensRH.H_pos
#print axioms MertensRH.H_strictAnti
#print axioms MertensRH.exp_neg_H
#print axioms MertensRH.H_involutive
#print axioms MertensRH.H_le_exp_div
#print axioms MertensRH.exp_neg_lt_H
#print axioms MertensRH.H_four_lt
#print axioms MertensRH.four_sub_H_four
#print axioms MertensRH.hankel_pointwise
#print axioms MertensRH.hankel_majorant_littleO
#print axioms MertensRH.highKernel_integrable
#print axioms MertensRH.highKernel_nonneg
#print axioms MertensRH.highTailMass_nonneg
#print axioms MertensRH.layered_integral_bound
#print axioms MertensRH.absorb_layered_cost
#print axioms MertensRH.perronExponent_pos
#print axioms MertensRH.z11_generalized_mobius_rh
#print axioms MertensRH.contourScale_one
#print axioms MertensRH.z11_classical_mertens_rh
#print axioms MertensRH.z11_liouville_rh
#print axioms MertensRH.exists_log_sqrt_threshold
#print axioms MertensRH.good_moment_eventually
#print axioms MertensRH.goodThreshold_spec
#print axioms MertensRH.good_parameter_witness
#print axioms MertensRH.middleD_nonneg
#print axioms MertensRH.block_tail_controls
#print axioms MertensRH.negativeMoment_one
#print axioms MertensRH.weightedProbability_one
#print axioms MertensRH.singleLine_inputs_inhabited
#print axioms MertensRH.perron_inputs_inhabited
#print axioms MertensRH.model_parameters_nonempty
#print axioms MertensRH.perron_reduction
#print axioms MertensRH.perron_balanced_bound
#print axioms MertensRH.leftResidues_card
#print axioms MertensRH.rightResidues_card
#print axioms MertensRH.offResidues_card
#print axioms MertensRH.E_pos
#print axioms MertensRH.U_pos
#print axioms MertensRH.E_eq_U_div
#print axioms MertensRH.U_eq_exp_div_rpow
#print axioms MertensRH.E_eq_exp_div_rpow
#print axioms MertensRH.log_E
#print axioms MertensRH.log_U
#print axioms MertensRH.E_mono
#print axioms MertensRH.gram_full_row
#print axioms MertensRH.schur_gram_bound
#print axioms MertensRH.single_conductor_density_free
#print axioms MertensRH.logarithmic_length_budget
#print axioms MertensRH.shorteningMargin_pos
#print axioms MertensRH.conductor_overhead_from_log_estimates
#print axioms MertensRH.log_two_lt_four_fifths
#print axioms MertensRH.schur_quadratic
#print axioms MertensRH.schur_quadratic_on
#print axioms MertensRH.squarefree_divisor_mass
#print axioms MertensRH.floor_row_budget
#print axioms MertensRH.momentConstant_nonneg
#print axioms MertensRH.z11_single_line_negative_moment
#print axioms MertensRH.exists_perron_start
#print axioms MertensRH.fejerEnvelope_nonneg
#print axioms MertensRH.fejer_envelope_le
#print axioms MertensRH.high_fejer_envelope

-- APAllClasses
#print axioms MertensRH.zero_apCoarsePerronInputs
#print axioms MertensRH.ap_all_polylog_of_weight_bound
#print axioms MertensRH.ap_all_polylog
#print axioms MertensRH.z13_ap_liouville_all_classes_polylog

-- APArithmetic
#print axioms MertensRH.apSum_card_le
#print axioms MertensRH.abs_apSum_le

-- APMainTheorems
#print axioms MertensRH.zero_apCharacterPerronInputs
#print axioms MertensRH.ap_unit_polylog_of_weight_bound
#print axioms MertensRH.ap_unit_polylog
#print axioms MertensRH.z13_ap_mobius_polylog

-- APReduction
#print axioms MertensRH.apSum_divisor_reduction
#print axioms MertensRH.apSum_gcd_reduction
#print axioms MertensRH.liouville_apSum_gcd_reduction

-- APTransition
#print axioms MertensRH.apTransition_inputs_inhabited
#print axioms MertensRH.ap_transition_analytic_bounds
#print axioms MertensRH.ap_transition_min
#print axioms MertensRH.ap_transition_all_moduli
#print axioms MertensRH.ap_transition_unified_min
#print axioms MertensRH.polylog_conductor_exponential_bound
#print axioms MertensRH.z13_ap_subpolynomial_transition

-- CurveNonvacuity
#print axioms MertensRH.commonRareSet_measurable
#print axioms MertensRH.commonRareSet_subset
#print axioms MertensRH.commonRareSet_volume
#print axioms MertensRH.commonRareSet_volume_pos
#print axioms MertensRH.exists_common_rare_set

-- CurvedContourCeiling
#print axioms MertensRH.curved_model_pointwise
#print axioms MertensRH.Y_model_nonneg
#print axioms MertensRH.curved_model_lintegral
#print axioms MertensRH.curved_model_integral

-- CurvedEnvelope
#print axioms MertensRH.blockCriterion_log_lower
#print axioms MertensRH.curved_envelope_arithmetic

-- CurvedEnvelopeParameters
#print axioms MertensRH.rareA_tendsto_atTop
#print axioms MertensRH.rareW_pos
#print axioms MertensRH.log_rareW
#print axioms MertensRH.exp_twice_rareA
#print axioms MertensRH.rareF_ge_twenty_D
#print axioms MertensRH.eventually_curved_envelope
#print axioms MertensRH.exists_curved_envelope_threshold

-- EulerConductorAlgebra
#print axioms MertensRH.primitiveAF_eq
#print axioms MertensRH.primitiveCount_one
#print axioms MertensRH.primitiveCount_mul
#print axioms MertensRH.primitiveCount_sum
#print axioms MertensRH.eulerBase_pos
#print axioms MertensRH.A_ql_eq_div
#print axioms MertensRH.euler_divisor_weight_identity

-- EulerDivisorWeight
#print axioms MertensRH.euler_divisor_weight_le_prime_product
#print axioms MertensRH.euler_divisor_weight_lt_ten

-- EulerSmallPrimes
#print axioms MertensRH.small_euler_product_bound

-- EulerTail
#print axioms MertensRH.euler_increment_tail
#print axioms MertensRH.prime_euler_product_lt_ten

-- HybridDensityArithmetic
#print axioms MertensRH.primitiveCount_prime
#print axioms MertensRH.primitiveCount_prime_pow
#print axioms MertensRH.primitiveCount_factorization
#print axioms MertensRH.primitiveCount_nonneg
#print axioms MertensRH.omega_factorial_le
#print axioms MertensRH.primitive_density_le
#print axioms MertensRH.squarefreeMass_eq_primeFactors

-- HybridDensityThreshold
#print axioms MertensRH.omega_lt_explicit_threshold
#print axioms MertensRH.density_log_lt_explicit_threshold
#print axioms MertensRH.hybrid_density_explicit

-- HybridFejerKernel
#print axioms MertensRH.fejer_support_distance
#print axioms MertensRH.fejer_kernel_row
#print axioms MertensRH.hybrid_fejer_density_free
#print axioms MertensRH.hybridFejer_identity_inputs_inhabited
#print axioms MertensRH.hybridFejer_singleton_energy_pos
#print axioms MertensRH.hybridFejer_positive_singleton_model

-- HybridFejerSchur
#print axioms MertensRH.fejer_support_step
#print axioms MertensRH.hybrid_single_conductor_exact_budget

-- HybridFejerThreshold
#print axioms MertensRH.hybrid_normal_length_budget
#print axioms MertensRH.hybrid_single_conductor_density_free
#print axioms MertensRH.hybridGram_inputs_inhabited

-- HybridThresholdWitness
#print axioms MertensRH.hybrid_threshold_positive_witness

-- HybridWindowRows
#print axioms MertensRH.window_residues_card
#print axioms MertensRH.gram_window_offdiag_row

-- RightEdgeAsymptotics
#print axioms MertensRH.rightEdgeFactor_tendsto_zero
#print axioms MertensRH.right_edge_exp_integral
#print axioms MertensRH.right_edge_profile_integral
#print axioms MertensRH.rightEdgeScalarCost_ratio
#print axioms MertensRH.rightEdgeScalarCost_sqrt_isLittleO
#print axioms MertensRH.rightEdgeScalarCost_sqrt_log_sq_isLittleO

-- RightEdgeChord
#print axioms MertensRH.right_edge_chord
#print axioms MertensRH.right_edge_decay
#print axioms MertensRH.right_edge_budget_eventually

-- UnconditionalDischarges
#print axioms MertensRH.riemannZeta_eulerMaclaurinInputs
#print axioms MertensRH.riemannZeta_disk_zero_free
#print axioms MertensRH.primitiveGramInputs_of_coprime
#print axioms MertensRH.single_conductor_density_free_unconditional
#print axioms MertensRH.normalizedGramOperatorInputs_of_coprime
#print axioms MertensRH.normalized_primitive_gram_norm_le_two_unconditional
#print axioms MertensRH.hybridFejerIdentityInputs_of_coprime
#print axioms MertensRH.hybrid_fejer_density_free_unconditional

-- EndToEndClosures
#print axioms MertensRH.thm1_1_critical_endpoint_zeta_rh
#print axioms MertensRH.lemma3_2_zeta_single_line_rh
#print axioms MertensRH.thm1_2_critical_endpoint_dirichlet_grh
#print axioms MertensRH.thm1_2_single_modulus_hybrid_grh
#print axioms MertensRH.thm1_3_mertens_liouville_rh
#print axioms MertensRH.euler_divisor_weight_sq_and_r
#print axioms MertensRH.thm1_5_ap_all_moduli_grh
#print axioms MertensRH.thm1_6_bdh_uncentered_variance_grh
#print axioms MertensRH.thm1_7_expsum_uniform_grh

-- APDischarges
#print axioms MertensRH.mobius_apCharacterPerronInputs
#print axioms MertensRH.liouville_apCharacterPerronInputs
#print axioms MertensRH.mobius_apCoarsePerronInputs
#print axioms MertensRH.liouville_apCoarsePerronInputs
#print axioms MertensRH.mobius_apTransitionInputs_nonempty
#print axioms MertensRH.liouville_apTransitionInputs_nonempty
#print axioms MertensRH.thm1_5_mobius_unit_polylog_grh
#print axioms MertensRH.thm1_5_liouville_all_classes_polylog_grh
#print axioms MertensRH.thm1_5_subpolynomial_transition_grh

-- Theorem17Closures
#print axioms MertensRH.thm1_7_expsum_rational_grh
#print axioms MertensRH.thm1_7_expsum_rational_grh_five_fourths
#print axioms MertensRH.thm1_7_expsum_major_arc_grh
#print axioms MertensRH.thm1_7_expsum_major_arc_grh_seven_200
#print axioms MertensRH.thm1_7_expsum_short_interval_fixed_phi_grh
#print axioms MertensRH.thm1_7_expsum_short_interval_uniform_grh
#print axioms MertensRH.thm1_7_expsum_short_interval_littleO_grh

-- Harvested Conjectures.NegMoments.* (28 / 28)
#print axioms Conjectures.NegMoments.ApAllModuliGrhClosure
#print axioms Conjectures.NegMoments.BdhSmoothShortRegrouping
#print axioms Conjectures.NegMoments.BdhUncenteredVarianceClosure
#print axioms Conjectures.NegMoments.BeurlingSelbergMajorant
#print axioms Conjectures.NegMoments.CriticalEndpointDirichletMoment
#print axioms Conjectures.NegMoments.CriticalEndpointZetaMoment
#print axioms Conjectures.NegMoments.DirichletGuinandWeilInequality
#print axioms Conjectures.NegMoments.EulerDivisorWeightSqAndR
#print axioms Conjectures.NegMoments.EulerMaclaurinZetaDisk
#print axioms Conjectures.NegMoments.ExpsumRationalAndArcClosure
#print axioms Conjectures.NegMoments.ExpsumShortIntervalGrhClosure
#print axioms Conjectures.NegMoments.ExpsumUniformGrhClosure
#print axioms Conjectures.NegMoments.FejerFourierHybridIdentity
#print axioms Conjectures.NegMoments.HalvingTreeTiltedHoeffding
#print axioms Conjectures.NegMoments.ImprimitiveGaussGcdSplit
#print axioms Conjectures.NegMoments.MertensLiouvilleRhClosure
#print axioms Conjectures.NegMoments.OscillatoryMellinKernelDecay
#print axioms Conjectures.NegMoments.PrimitiveCharGramIdentity
#print axioms Conjectures.NegMoments.RationalArcTwistedWeight
#print axioms Conjectures.NegMoments.ShortIntervalMellinKernel
#print axioms Conjectures.NegMoments.ShortWindowStoppingAlgebra
#print axioms Conjectures.NegMoments.SingleModulusHybridMoment
#print axioms Conjectures.NegMoments.SupercriticalSingleModulusMoment
#print axioms Conjectures.NegMoments.TruncatedPerronMobiusR
#print axioms Conjectures.NegMoments.ZetaGuinandWeilInequality
#print axioms Conjectures.NegMoments.ZetaHadamardVerticalDeriv
#print axioms Conjectures.NegMoments.ZetaSingleLineMoment
#print axioms Conjectures.NegMoments.ZetaUnweightedGoodHeight

-- Stage 1 & Stage 2 public theorem namespace checks
#print axioms SupercriticalSingleModulus.single_modulus_supercritical_grh
#print axioms SupercriticalSingleModulus.single_modulus_subcritical_reflected_grh
#print axioms SupercriticalSingleModulus.zeta_short_subcritical_rh
#print axioms SupercriticalSingleModulus.zeta_short_supercritical_rh
#print axioms SupercriticalSingleModulus.coarse_single_line_all_moduli_grh
#print axioms SupercriticalSingleModulus.coarse_single_line_zeta_rh
#print axioms ShortIntervalKernel.V_indicator
#print axioms ShortIntervalKernel.KV_four_bounds
#print axioms ShortIntervalKernel.short_interval_contour_shift_exact
#print axioms ExpsumArc.thm1_7_expsum_rational_grh
#print axioms ExpsumArc.thm1_7_expsum_rational_grh_five_fourths
#print axioms ExpsumArc.thm1_7_expsum_major_arc_grh
#print axioms ExpsumArc.thm1_7_expsum_major_arc_grh_seven_200
#print axioms ExpsumShortInterval.thm1_7_expsum_short_interval_fixed_phi_grh
#print axioms ExpsumShortInterval.thm1_7_expsum_short_interval_uniform_grh
#print axioms ExpsumShortInterval.thm1_7_expsum_short_interval_littleO_grh
