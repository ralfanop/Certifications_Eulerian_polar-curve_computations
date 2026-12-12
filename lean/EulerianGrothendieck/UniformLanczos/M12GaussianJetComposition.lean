import UniformLanczos.M12GaussianSinhRemainder
import UniformLanczos.M12GaussianLogCubic

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.M12GaussianSinhRemainder UniformLanczos.M12GaussianLogCubic
namespace UniformLanczos.M12GaussianJetComposition

/-- The coefficients 1/6, -1/180, 1/2835 follow from exact algebra
of the even sinh jet and cubic logarithm. All omitted terms are
explicitly bounded by the eighth power. -/
theorem sinh_jet_size (x : ℝ) (hx : |x|≤1) :
    0≤sinhJet x ∧ sinhJet x≤|x|^2 := by
  have h2 : x^2=|x|^2 := by rw [sq_abs]
  have h4 : |x|^4≤|x|^2 := by
    have hh : |x|^2≤1 := pow_le_one₀ (abs_nonneg _) hx
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 2) (sub_nonneg.mpr hh)]
  have h6 : |x|^6≤|x|^2 := by
    have hh : |x|^4≤1 := pow_le_one₀ (abs_nonneg _) hx
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 2) (sub_nonneg.mpr hh)]
  unfold sinhJet
  constructor
  · positivity
  · rw [show x^4=|x|^4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs],
        show x^6=|x|^6 by rw [show (6:ℕ)=2*3 by norm_num,pow_mul,pow_mul,sq_abs],h2]
    linarith [sq_nonneg |x|]

theorem log_sinh_polynomial_remainder (x : ℝ) (hx : |x|≤1) :
    |logJet (sinhJet x)-gaussianLogPolynomial x|≤|x|^8 := by
  let Q : ℝ := 1/6+x^2/120+x^4/5040
  let B : ℝ := 1/120+x^2/5040
  have hxs : x^2≤1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  have hx4 : x^4≤1 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxs)]
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤1/4 := by dsimp [Q]; linarith
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hB : B≤1/4 := by dsimp [B]; linarith
  let A : ℝ := (1/120:ℝ)^2+2*(1/6)*(1/5040)+
    2*(1/120)*(1/5040)*x^2+(1/5040:ℝ)^2*x^4
  have hA0 : 0≤A := by dsimp [A]; positivity
  have hA : A≤1 := by dsimp [A]; linarith
  have he : logJet (sinhJet x)-gaussianLogPolynomial x =
      x^8*(-A/2+B*(Q^2+Q/6+(1/6:ℝ)^2)/3) := by
    dsimp [A,B,Q,logJet,sinhJet,gaussianLogPolynomial]
    ring
  have hQ2 : Q^2≤1/16 := by nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hQ)]
  have hS0 : 0≤Q^2+Q/6+(1/6:ℝ)^2 := by positivity
  have hS : Q^2+Q/6+(1/6:ℝ)^2≤1 := by linarith
  have hBS : B*(Q^2+Q/6+(1/6:ℝ)^2)≤1/4 :=
    (mul_le_mul hB hS hS0 (by norm_num)).trans (by norm_num)
  have hBS0 : 0≤B*(Q^2+Q/6+(1/6:ℝ)^2) := mul_nonneg hB0 hS0
  rw [he,abs_mul,abs_pow]
  apply mul_le_of_le_one_right (by positivity)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end UniformLanczos.M12GaussianJetComposition
#print axioms UniformLanczos.M12GaussianJetComposition.sinh_jet_size
#print axioms UniformLanczos.M12GaussianJetComposition.log_sinh_polynomial_remainder
