import SpecialImaginaryPoint.EulerianJacobiResolvent
import SpecialImaginaryPoint.EulerianJacobiPadeIdentification
import SpecialImaginaryPoint.EulerianQuaternionHaar
import SpecialImaginaryPoint.EulerianQuaternionSU2
import SpecialImaginaryPoint.EulerianBetaPadeTransform
import SpecialImaginaryPoint.EulerianQuaternionBetaMoments
import SpecialImaginaryPoint.EulerianQuaternionBetaIdentification
import SpecialImaginaryPoint.EulerianCatalanMomentBridge
import SpecialImaginaryPoint.EulerianStieltjesPade
import SpecialImaginaryPoint.EulerianPisotPadeArithmetic
import SpecialImaginaryPoint.EulerianPadeChebyshevPoles
import SpecialImaginaryPoint.EulerianStieltjesJensenBounds
import SpecialImaginaryPoint.EulerianJacobiNormalization

/-! Cumulative audit of the exact 229 declarations in the Catalan–Jacobi–Padé–Haar programme. -/

-- EulerianCatalanMomentBridge
#print axioms M14.EulerianSpin.catMoment_zero
#print axioms M14.EulerianSpin.catMoment_recurrence
#print axioms M14.EulerianSpin.halfFalling_catalan
#print axioms M14.EulerianSpin.catMoment_nonneg
#print axioms M14.EulerianSpin.halfFalling_abs_catalan
#print axioms M14.EulerianSpin.spinTaylor_catalan
#print axioms M14.EulerianSpin.spin_catalan_total_error
#print axioms M14.EulerianSpin.geometric_resolvent_split
#print axioms M14.EulerianSpin.sinEven_recurrence
#print axioms M14.EulerianSpin.sinEven_central
#print axioms M14.EulerianSpin.angularMoment_eq

-- EulerianStieltjesPade
#print axioms M14.EulerianSpin.stieltjesDen_pos
#print axioms M14.EulerianSpin.weightedIntegrand_cont
#print axioms M14.EulerianSpin.weightedResolvent_nonneg
#print axioms M14.EulerianSpin.weightedResolvent_recurrence
#print axioms M14.EulerianSpin.weightedResolvent_split
#print axioms M14.EulerianSpin.resolvent_tangent
#print axioms M14.EulerianSpin.resolvent_chord
#print axioms M14.EulerianSpin.poissonD_pos
#print axioms M14.EulerianSpin.poissonV_pos
#print axioms M14.EulerianSpin.poisson_square
#print axioms M14.EulerianSpin.poisson_derivative
#print axioms M14.EulerianSpin.poisson_integral
#print axioms M14.EulerianSpin.poisson_inv_integral
#print axioms M14.EulerianSpin.angular_resolvent_exact
#print axioms M14.EulerianSpin.padeDen_pos
#print axioms M14.EulerianSpin.padeIter_closed
#print axioms M14.EulerianSpin.padeIter_error
#print axioms M14.EulerianSpin.pade_even_upper
#print axioms M14.EulerianSpin.pade_odd_lower

-- EulerianPisotPadeArithmetic
#print axioms M14.EulerianSpin.spinDisc_sq
#print axioms M14.EulerianSpin.spinDisc_pos
#print axioms M14.EulerianSpin.pisot_sum
#print axioms M14.EulerianSpin.pisot_norm
#print axioms M14.EulerianSpin.pisot_unit_gt_two
#print axioms M14.EulerianSpin.pisot_conj_eq_inv
#print axioms M14.EulerianSpin.pisot_conj_pos
#print axioms M14.EulerianSpin.pisot_conj_lt_half
#print axioms M14.EulerianSpin.pisot_unit_quadratic
#print axioms M14.EulerianSpin.pisot_conj_quadratic
#print axioms M14.EulerianSpin.spinDisc_not_square
#print axioms M14.EulerianSpin.spinDisc_irrational
#print axioms M14.EulerianSpin.pisotUnit_irrational
#print axioms M14.EulerianSpin.pisot_power_recurrence
#print axioms M14.EulerianSpin.pisotTrace_pair
#print axioms M14.EulerianSpin.pisotTrace_eq
#print axioms M14.EulerianSpin.pisotTrace_error
#print axioms M14.EulerianSpin.pisotTrace_error_lt_half
#print axioms M14.EulerianSpin.pisotTrace_nearest
#print axioms M14.EulerianSpin.pisot_parameter
#print axioms M14.EulerianSpin.pisot_uniform_rate
#print axioms M14.EulerianSpin.pade_geometric_bound
#print axioms M14.EulerianSpin.pade_spin_uniform
#print axioms M14.EulerianSpin.pisot_silver
#print axioms M14.EulerianSpin.pisot_golden

-- EulerianPadeChebyshevPoles
#print axioms M14.EulerianSpin.contEval_zero
#print axioms M14.EulerianSpin.contEval_one
#print axioms M14.EulerianSpin.contEval_rec
#print axioms M14.EulerianSpin.contEval_positive_pair
#print axioms M14.EulerianSpin.pade_continuant
#print axioms M14.EulerianSpin.contEval_cassini
#print axioms M14.EulerianSpin.contEval_no_cancel
#print axioms M14.EulerianSpin.cheb_eval_rec
#print axioms M14.EulerianSpin.contEval_cheb_pair
#print axioms M14.EulerianSpin.contEval_cheb
#print axioms M14.EulerianSpin.cheb_sine_rec
#print axioms M14.EulerianSpin.cheb_sine_pair
#print axioms M14.EulerianSpin.cheb_sine
#print axioms M14.EulerianSpin.padePole_negative
#print axioms M14.EulerianSpin.padePole_zero
#print axioms M14.EulerianSpin.padePole_uncancelled
#print axioms M14.EulerianSpin.contEval_four
#print axioms M14.EulerianSpin.golden_poles

-- EulerianStieltjesJensenBounds
#print axioms M14.EulerianSpin.momentWeight_cont
#print axioms M14.EulerianSpin.momentWeight_nonneg
#print axioms M14.EulerianSpin.momentWeight_succ
#print axioms M14.EulerianSpin.momentMean_nonneg
#print axioms M14.EulerianSpin.momentMean_le_one
#print axioms M14.EulerianSpin.momentMean_ratio
#print axioms M14.EulerianSpin.linear_angular_moment
#print axioms M14.EulerianSpin.weighted_linear_lower
#print axioms M14.EulerianSpin.weighted_linear_upper
#print axioms M14.EulerianSpin.weighted_signed_remainder
#print axioms M14.EulerianSpin.weighted_abs_remainder
#print axioms M14.EulerianSpin.weighted_remainder_two_sided

-- EulerianJacobiSpectral
#print axioms M14.EulerianSpin.finiteJacobi_symmetric
#print axioms M14.EulerianSpin.jacobiAngle_range
#print axioms M14.EulerianSpin.jacobiSine_boundary
#print axioms M14.EulerianSpin.jacobiSine_nonzero
#print axioms M14.EulerianSpin.finiteJacobi_right_sum
#print axioms M14.EulerianSpin.finiteJacobi_left_sum
#print axioms M14.EulerianSpin.finiteJacobi_sine_apply
#print axioms M14.EulerianSpin.finiteJacobi_eigenvector
#print axioms M14.EulerianSpin.jacobiAngle_injective
#print axioms M14.EulerianSpin.jacobiEigenvalue_injective
#print axioms M14.EulerianSpin.jacobi_dot_symmetric
#print axioms M14.EulerianSpin.jacobiSine_orthogonal
#print axioms M14.EulerianSpin.finiteJacobi_square_eigenvector

-- EulerianJacobiNormalization
#print axioms M14.EulerianSpin.sine_cos_telescoping
#print axioms M14.EulerianSpin.jacobi_double_boundary
#print axioms M14.EulerianSpin.jacobi_cos_sum
#print axioms M14.EulerianSpin.jacobiSine_norm_sq
#print axioms M14.EulerianSpin.jacobiSine_index_symmetric
#print axioms M14.EulerianSpin.normalizedJacobi_dot
#print axioms M14.EulerianSpin.normalizedJacobi_symmetric
#print axioms M14.EulerianSpin.normalizedJacobi_resolution
#print axioms M14.EulerianSpin.normalizedJacobi_eigenvector
#print axioms M14.EulerianSpin.normalizedJacobi_weight
#print axioms M14.EulerianSpin.jacobi_weights_sum

-- EulerianJacobiResolvent
#print axioms M14.EulerianSpin.jacobiShiftEigenvalue_pos
#print axioms M14.EulerianSpin.normalizedJacobi_square
#print axioms M14.EulerianSpin.jacobiShift_eigenvector
#print axioms M14.EulerianSpin.jacobiShift_symmetric
#print axioms M14.EulerianSpin.jacobiSpectralResolvent_symmetric
#print axioms M14.EulerianSpin.jacobiShift_mul_spectralResolvent
#print axioms M14.EulerianSpin.jacobiSpectralResolvent_mul_shift
#print axioms M14.EulerianSpin.jacobiSpectralResolvent_eq_inv
#print axioms M14.EulerianSpin.jacobi_resolvent_entry
#print axioms M14.EulerianSpin.jacobi_spectralScalar_zero
#print axioms M14.EulerianSpin.jacobi_spectralScalar_bounds

-- EulerianJacobiPadeIdentification
#print axioms M14.EulerianSpin.greenZ_sq
#print axioms M14.EulerianSpin.greenColumn_outside
#print axioms M14.EulerianSpin.greenColumn_inside
#print axioms M14.EulerianSpin.greenColumn_zero
#print axioms M14.EulerianSpin.green_cont_rec
#print axioms M14.EulerianSpin.greenColumn_first
#print axioms M14.EulerianSpin.greenColumn_interior
#print axioms M14.EulerianSpin.finiteJacobi_neighbor
#print axioms M14.EulerianSpin.greenReal_action
#print axioms M14.EulerianSpin.greenImag_action
#print axioms M14.EulerianSpin.greenColumn_equation
#print axioms M14.EulerianSpin.greenZ_re
#print axioms M14.EulerianSpin.greenZ_im
#print axioms M14.EulerianSpin.green_real_equation
#print axioms M14.EulerianSpin.green_imag_equation
#print axioms M14.EulerianSpin.green_shift_equation
#print axioms M14.EulerianSpin.green_inverse_equation
#print axioms M14.EulerianSpin.green_resolvent_continuant
#print axioms M14.EulerianSpin.jacobi_pade_exact
#print axioms M14.EulerianSpin.jacobi_matrix_pade_exact

-- EulerianQuaternionHaar
#print axioms M14.EulerianSpin.normalizedSphereVolume_invariant
#print axioms M14.EulerianSpin.quaternionSquareLaw_integral
#print axioms M14.EulerianSpin.sphereLift_continuous
#print axioms M14.EulerianSpin.sphereLift_symm_apply
#print axioms M14.EulerianSpin.sphereCone_preimage
#print axioms M14.EulerianSpin.sphereVolume_invariant
#print axioms M14.EulerianSpin.normalizedSphereVolume_univ
#print axioms M14.EulerianSpin.quaternionLeft_value
#print axioms M14.EulerianSpin.quaternionRight_value
#print axioms M14.EulerianSpin.quaternionHaar_mass
#print axioms M14.EulerianSpin.quaternionHaar_left
#print axioms M14.EulerianSpin.quaternionHaar_right
#print axioms M14.EulerianSpin.quaternion_unit_coordinates
#print axioms M14.EulerianSpin.quaternion_re_square_range
#print axioms M14.EulerianSpin.quaternionSquareLaw_mass
#print axioms M14.EulerianSpin.quaternionSquareLaw_supported

-- EulerianQuaternionSU2
#print axioms M14.EulerianSpin.quaternionMatrix_mul
#print axioms M14.EulerianSpin.quaternionMatrix_det
#print axioms M14.EulerianSpin.quaternionMatrix_unitary
#print axioms M14.EulerianSpin.quaternionToSU2_mul
#print axioms M14.EulerianSpin.quaternionToSU2_right
#print axioms M14.EulerianSpin.quaternionMatrix_injective
#print axioms M14.EulerianSpin.quaternionToSU2_injective
#print axioms M14.EulerianSpin.su2_star_eq_adjugate
#print axioms M14.EulerianSpin.su2_lower_row
#print axioms M14.EulerianSpin.su2Quaternion_matrix
#print axioms M14.EulerianSpin.su2Quaternion_norm
#print axioms M14.EulerianSpin.quaternionToSU2_surjective
#print axioms M14.EulerianSpin.quaternionToSU2_trace
#print axioms M14.EulerianSpin.quaternionMatrix_continuous
#print axioms M14.EulerianSpin.quaternionToSU2_continuous
#print axioms M14.EulerianSpin.su2Haar_mass
#print axioms M14.EulerianSpin.su2Haar_left
#print axioms M14.EulerianSpin.su2Haar_right
#print axioms M14.EulerianSpin.su2_traceSquare_law

-- EulerianBetaPadeTransform
#print axioms M14.EulerianSpin.beta_half_threeHalf
#print axioms M14.EulerianSpin.beta_density_exact
#print axioms M14.EulerianSpin.catalanBeta_probability
#print axioms M14.EulerianSpin.sinSquare_image
#print axioms M14.EulerianSpin.sinSquare_injOn
#print axioms M14.EulerianSpin.catalanBeta_sine_density
#print axioms M14.EulerianSpin.catalanBeta_setIntegral
#print axioms M14.EulerianSpin.beta_transform_half
#print axioms M14.EulerianSpin.weightedResolvent_half
#print axioms M14.EulerianSpin.beta_density_transform_exact
#print axioms M14.EulerianSpin.pade_tendsto_angular
#print axioms M14.EulerianSpin.pade_tendsto_beta_density

-- EulerianQuaternionBetaMoments
#print axioms M14.EulerianSpin.qr_continuous
#print axioms M14.EulerianSpin.qi_continuous
#print axioms M14.EulerianSpin.qr_abs_le
#print axioms M14.EulerianSpin.qi_abs_le
#print axioms M14.EulerianSpin.axisQuaternion_unit
#print axioms M14.EulerianSpin.rotation_coordinates
#print axioms M14.EulerianSpin.rotA_cont
#print axioms M14.EulerianSpin.rotB_cont
#print axioms M14.EulerianSpin.rotA_abs_le
#print axioms M14.EulerianSpin.rotB_abs_le
#print axioms M14.EulerianSpin.rotationTest_derivative
#print axioms M14.EulerianSpin.rotationDerivative_bound
#print axioms M14.EulerianSpin.quaternion_rotation_integral_constant
#print axioms M14.EulerianSpin.quaternion_rotation_derivative_zero
#print axioms M14.EulerianSpin.quaternionMixedMoment_identity
#print axioms M14.EulerianSpin.quaternionRealMoment_recurrence
#print axioms M14.EulerianSpin.quaternionSquareLaw_moments

-- EulerianQuaternionBetaIdentification
#print axioms M14.EulerianSpin.catalanBetaDensity_nonneg
#print axioms M14.EulerianSpin.catalanBeta_measureIntegral
#print axioms M14.EulerianSpin.catalanBeta_supported
#print axioms M14.EulerianSpin.quaternionSquareLaw_compl
#print axioms M14.EulerianSpin.beta_angular_moments
#print axioms M14.EulerianSpin.beta_catalan_moments
#print axioms M14.EulerianSpin.compactLaw_finite
#print axioms M14.EulerianSpin.compactLaw_map
#print axioms M14.EulerianSpin.compactLaw_moments
#print axioms M14.EulerianSpin.compactIntegral_apply
#print axioms M14.EulerianSpin.compact_power_determinacy
#print axioms M14.EulerianSpin.real_compact_moment_determinacy
#print axioms M14.EulerianSpin.quaternionSquareLaw_eq_beta
#print axioms M14.EulerianSpin.su2_traceSquare_eq_beta
#print axioms M14.EulerianSpin.haarTransform_beta
#print axioms M14.EulerianSpin.haarTransform_exact
#print axioms M14.EulerianSpin.pade_tendsto_Haar
#print axioms M14.EulerianSpin.jacobi_tendsto_Haar

#print axioms M14.EulerianSpin.haarPadeParameter_pos_lt_one
#print axioms M14.EulerianSpin.haarPadeParameter_inverse
#print axioms M14.EulerianSpin.haarTransform_zero
#print axioms M14.EulerianSpin.haarTransform_closed
#print axioms M14.EulerianSpin.padeIter_zero_parameter
#print axioms M14.EulerianSpin.pade_tendsto_Haar_nonneg
#print axioms M14.EulerianSpin.jacobi_tendsto_Haar_nonneg
