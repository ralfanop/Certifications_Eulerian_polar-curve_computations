import SpecialImaginaryPoint.EulerianCatalanMomentBridge
import SpecialImaginaryPoint.EulerianStieltjesPade
import SpecialImaginaryPoint.EulerianPisotPadeArithmetic
import SpecialImaginaryPoint.EulerianPadeChebyshevPoles
import SpecialImaginaryPoint.EulerianStieltjesJensenBounds
import SpecialImaginaryPoint.EulerianJacobiNormalization

/-! Cumulative audit of the exact 109 public declarations from PRs 741, 746, 749–751. -/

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
