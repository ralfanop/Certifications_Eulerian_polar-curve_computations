import UniformLanczos.M12GaussianJetComposition

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.M12GaussianSinhSeries UniformLanczos.M12GaussianSinhRemainder
open UniformLanczos.M12GaussianLogCubic UniformLanczos.M12GaussianJetComposition
namespace UniformLanczos.M12GaussianUniformCompletion

/-- Combine the actual sinh tail, the imported logarithm remainder,
and the exact polynomial composition. No unproved analytic remainder
is assumed in the resulting Gaussian statement. -/
theorem gaussian_scalar_remainder :
    ∃ delta K : ℝ, 0<delta ∧ 0<K ∧ ∀ x : ℝ, |x|≤delta →
      |gaussianLogCore x-gaussianLogPolynomial x|≤K*|x|^8 := by
  obtain ⟨C,hC,hrem⟩ := sinh_remainder_eighth
  let delta := min 1 (1/(2*(C+1)))
  have hd : 0<delta := lt_min one_pos (by positivity)
  refine ⟨delta,2*(C+1)^4+2*C+1,hd,by positivity,?_⟩
  intro x hx
  have hx1 : |x|≤1 := hx.trans (min_le_left _ _)
  let u := sinhCore x-1
  let v := sinhJet x
  have huv : |u-v|≤C*|x|^8 := hrem x hx1
  have hv0 : 0≤v := (sinh_jet_size x hx1).1
  have hvb : |v|≤|x|^2 := by rw [abs_of_nonneg hv0]; exact (sinh_jet_size x hx1).2
  have hx8 : |x|^8≤|x|^2 := by
    have h6 : |x|^6≤1 := pow_le_one₀ (abs_nonneg _) hx1
    calc
      _ = |x|^2*|x|^6 := by ring
      _ ≤ |x|^2*1 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := mul_one _
  have hub : |u|≤(C+1)*|x|^2 := calc
    _ = |(u-v)+v| := by rw [sub_add_cancel]
    _ ≤ |u-v|+|v| := abs_add_le _ _
    _ ≤ C*|x|^8+|x|^2 := add_le_add huv hvb
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx8 hC.le]
  have hx2 : |x|^2≤|x| := by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx1)]
  have hxsmall : |x|≤1/(2*(C+1)) := hx.trans (min_le_right _ _)
  have hh : (C+1)*|x|^2≤1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp hxsmall
    nlinarith [mul_le_mul_of_nonneg_left hx2 (by positivity : 0≤C+1)]
  have hu : |u|≤1/2 := hub.trans hh
  have hv : |v|≤1/2 := hvb.trans (by nlinarith [mul_nonneg hC.le (pow_nonneg (abs_nonneg x) 2)])
  have hlog : gaussianLogCore x=Real.log (1+u) := by
    rw [log_core_identification]; congr 1; dsimp [u]; ring
  have hlogR := log_cubic_remainder u hu
  have hLip := log_jet_lipschitz u v hu hv
  have hpoly := log_sinh_polynomial_remainder x hx1
  have hpow : |u|^4≤(C+1)^4*|x|^8 := by
    calc
      _ ≤ ((C+1)*|x|^2)^4 := pow_le_pow_left₀ (abs_nonneg _) hub 4
      _ = _ := by ring
  rw [hlog]
  calc
    _ = |(Real.log (1+u)-logJet u)+(logJet u-logJet v)+
        (logJet v-gaussianLogPolynomial x)| := by ring_nf
    _ ≤ |(Real.log (1+u)-logJet u)+(logJet u-logJet v)|+
        |logJet v-gaussianLogPolynomial x| := abs_add_le _ _
    _ ≤ |Real.log (1+u)-logJet u|+|logJet u-logJet v|+
        |logJet v-gaussianLogPolynomial x| := add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by
      have h1 := hlogR.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
      have h2 := hLip.trans (mul_le_mul_of_nonneg_left huv (by norm_num))
      dsimp [v] at h2 ⊢
      nlinarith [h1,h2,hpoly]

theorem gaussian_complete : GaussianStatement := by
  obtain ⟨d,K,hd,hK,h⟩ := gaussian_scalar_remainder
  exact contract_gaussian_uniform_from_scalar d K hd hK h

end UniformLanczos.M12GaussianUniformCompletion
#print axioms UniformLanczos.M12GaussianUniformCompletion.gaussian_scalar_remainder
#print axioms UniformLanczos.M12GaussianUniformCompletion.gaussian_complete
