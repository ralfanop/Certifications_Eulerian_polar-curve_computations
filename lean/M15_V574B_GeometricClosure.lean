import M15_V574B_RadialGeometry
import M15_V574_HarmonicFlux

noncomputable section
open MeasureTheory Set
namespace M15.CurvatureMeasure.Geometry

def actualAngularWeight (R P Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ θ in Ioo (0:ℝ) Real.pi, ∫ _φ in Ioo (0:ℝ) (2*Real.pi),
    -scalar (R x) (P x) (Q x) (Real.sin θ) (Real.cos θ) *
      Real.sqrt (determinant (R x) (Real.sin θ))

theorem actual_angular_weight (R P Q : ℝ → ℝ) (x : ℝ) (hR : 0 < R x) :
    actualAngularWeight R P Q x = 4*Real.pi*curvatureWeight R P Q x := by
  unfold actualAngularWeight
  have he : (∫ θ in Ioo (0:ℝ) Real.pi, ∫ _φ in Ioo (0:ℝ) (2*Real.pi),
      -scalar (R x) (P x) (Q x) (Real.sin θ) (Real.cos θ) *
        Real.sqrt (determinant (R x) (Real.sin θ))) =
    ∫ θ in Ioo (0:ℝ) Real.pi, ∫ _φ in Ioo (0:ℝ) (2*Real.pi),
      -scalarCurvature R P Q x * Real.sqrt (determinant (R x) (Real.sin θ)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    simp only [scalar_from_metric (R x) (P x) (Q x) θ hR.ne' (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne', scalarCurvature]
  rw [he]
  rw [← show
    (∫ θ in (0:ℝ)..Real.pi, ∫ _φ in (0:ℝ)..(2*Real.pi),
      -scalarCurvature R P Q x * Real.sqrt (determinant (R x) (Real.sin θ))) =
    (∫ θ in Ioo (0:ℝ) Real.pi, ∫ _φ in Ioo (0:ℝ) (2*Real.pi),
      -scalarCurvature R P Q x * Real.sqrt (determinant (R x) (Real.sin θ))) by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
      integral_Ioc_eq_integral_Ioo] ]
  exact angular_scalar_weight R P Q x hR

theorem actual_curvature_fraction_iff (R P Q : ℝ → ℝ) (a : ℝ)
    (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (P x) x)
    (hq : ∀ x, HasDerivAt P (Q x) x) (hqc : Continuous Q)
    (hH : Integrable (harmonicWeight R)) (hK : Integrable (actualAngularWeight R P Q))
    (hHpos : 0 < total (harmonicWeight R)) (hKpos : 0 < total (actualAngularWeight R P Q))
    (h0 : R 0 = a) (hp0 : P 0 = 0) (hq0 : Q 0 = 1/a) :
    fraction (actualAngularWeight R P Q) = fraction (harmonicWeight R) ↔ R = ellisRadius a := by
  have he : actualAngularWeight R P Q = fun x => (4*Real.pi)*curvatureWeight R P Q x :=
    funext fun x => actual_angular_weight R P Q x (hR x)
  rw [he] at hK hKpos ⊢
  have hh : Integrable (curvatureWeight R P Q) := by
    have hi := hK.const_mul ((4*Real.pi)⁻¹)
    convert hi using 1
    funext x
    field_simp [Real.pi_ne_zero]
  have hpos : 0 < total (curvatureWeight R P Q) := by
    unfold total at hKpos ⊢
    rw [integral_const_mul] at hKpos
    exact pos_of_mul_pos_right hKpos (by positivity : 0 ≤ 4*Real.pi)
  rw [fractions_scale _ _ (by positivity)]
  exact curvature_harmonic_equiv R P Q a hR hp hq hqc hH hh hHpos hpos h0 hp0 hq0

theorem actual_ellis_curvature_total {a : ℝ} (ha : 0 < a) :
    (∫ x, actualAngularWeight (ellisRadius a) (ellisSlope a) (ellisAccel a) x) =
      8*Real.pi^2*a := by
  simp_rw [actual_angular_weight _ _ _ _ (ellis_radius_pos ha _)]
  exact M15.HarmonicFlux.ellis_angular_curvature_total ha

end M15.CurvatureMeasure.Geometry
