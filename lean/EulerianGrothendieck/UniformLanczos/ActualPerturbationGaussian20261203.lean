import UniformLanczos.ActualSaddlepointCoefficients20261202

noncomputable section
open Complex Polynomial Finset
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
namespace EulerianBridge.Saddle.ActualPerturbationGaussian20261203

def perturbationConstant (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, Bσ σ / (Rσ σ)^(j+3)

theorem perturbation_eval_sum (s z e : ℝ) (N : ℕ) :
    (phasePerturbation s z (N+1)).eval (e:ℂ) =
      ∑ j ∈ range N, bz (j+3) s z*(e:ℂ)^(j+1) := by
  rw [phasePerturbation,Polynomial.eval_sub,Polynomial.eval_C,phase_coeff,
    if_pos (by omega : 0<N+1),phase_eval,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,add_zero]
  have he : (∑ j ∈ range N,bz (j+1+2) s z*(e:ℂ)^(j+1)) =
      ∑ j ∈ range N,bz (j+3) s z*(e:ℂ)^(j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 2 <;> omega
  rw [he]
  ring

theorem perturbation_norm_bound {σ s e z : ℝ} (hσ : 0≤σ)
    (hs : |s|≤σ) (he : 0≤e) (hz : |e*z|≤1) (N : ℕ) :
    ‖(phasePerturbation s z (N+1)).eval (e:ℂ)‖ ≤
      perturbationConstant σ N*e*|z|^3 := by
  rw [perturbation_eval_sum]
  have hu : e*|z|≤1 := by simpa [abs_mul,abs_of_nonneg he] using hz
  have h0 : 0≤e*|z| := mul_nonneg he (abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ range N,‖bz (j+3) s z*(e:ℂ)^(j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range N,(Bσ σ/(Rσ σ)^(j+3))*e*|z|^3 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [bz,norm_mul,norm_mul,norm_pow,norm_uI,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg he]
      have hp : (e*|z|)^j≤1 := pow_le_one₀ h0 hu
      have hA : 0≤Bσ σ/(Rσ σ)^(j+3) := by
        exact div_nonneg (Bσ_pos hσ).le (pow_nonneg (Rσ_pos σ).le _)
      calc
        _ ≤ (Bσ σ/(Rσ σ)^(j+3))*|z|^(j+3)*e^(j+1) := by
          gcongr
          exact norm_ac_le hσ hs _
        _ = ((Bσ σ/(Rσ σ)^(j+3))*e*|z|^3)*(e*|z|)^j := by
          rw [pow_add,pow_succ,mul_pow]
          ring
        _ ≤ _ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
            (mul_nonneg (mul_nonneg hA he) (pow_nonneg (abs_nonneg _) _))
    _ = _ := by
      unfold perturbationConstant
      rw [Finset.sum_mul,Finset.sum_mul]

/-- Uniform Gaussian envelope for the literal exponential-polynomial
remainder, of any prescribed order, on the rescaled central region. -/
theorem gaussian_exponential_remainder {σ : ℝ} (hσ : 0≤σ) (N L : ℕ) :
    ∃ c δ D : ℝ, 0<c ∧ 0<δ ∧ 0≤D ∧ δ≤1 ∧
      ∀ s e z : ℝ, |s|≤σ → 0≤e → |e*z|≤δ →
        ‖Complex.exp (-((κ 2 s*z^2/2:ℝ):ℂ)) *
          (Complex.exp ((phasePerturbation s z (N+1)).eval (e:ℂ)) -
            (exponentialPolynomial s z (N+1) L).eval (e:ℂ))‖ ≤
          D*e^L*|z|^(3*L)*Real.exp (-c*z^2) := by
  obtain ⟨c0,hc0,hκ⟩ := exists_κ_two_lower σ
  let K := perturbationConstant σ N
  have hK : 0≤K := by
    apply Finset.sum_nonneg
    intro j hj
    exact div_nonneg (Bσ_pos hσ).le (pow_nonneg (Rσ_pos σ).le _)
  let δ := min 1 (c0/(4*(K+1)))
  have hδ : 0<δ := lt_min one_pos (by positivity)
  have hd : δ≤1 := min_le_left _ _
  have hkδ : K*δ≤c0/4 := by
    calc
      _ ≤ K*(c0/(4*(K+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      _ ≤ (K+1)*(c0/(4*(K+1))) := by gcongr <;> linarith
      _ = _ := by field_simp
  refine ⟨c0/4,δ,K^L,by positivity,hδ,pow_nonneg hK _,hd,?_⟩
  intro s e z hs he hz
  let P := (phasePerturbation s z (N+1)).eval (e:ℂ)
  have hP : ‖P‖≤K*e*|z|^3 := perturbation_norm_bound hσ hs he (hz.trans hd) N
  have hu : e*|z|≤δ := by simpa [abs_mul,abs_of_nonneg he] using hz
  have hsmall : ‖P‖≤c0/4*z^2 := by
    apply hP.trans
    calc
      _ = K*(e*|z|)*z^2 := by rw [pow_succ',sq_abs]; ring
      _ ≤ K*δ*z^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hK) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hkδ (sq_nonneg _)
  rw [norm_mul,Complex.norm_exp]
  have hRe : (-((κ 2 s*z^2/2:ℝ):ℂ)).re = -(κ 2 s*z^2/2) := by
    exact Complex.neg_re _ |>.trans (congrArg Neg.neg (Complex.ofReal_re (κ 2 s*z^2/2)))
  rw [hRe]
  have hE := exponential_polynomial_remainder s z e (N+1) L
  change ‖Complex.exp P-(exponentialPolynomial s z (N+1) L).eval (e:ℂ)‖≤_ at hE
  have hx : Real.exp (-(κ 2 s*z^2/2)+‖P‖)≤Real.exp (-(c0/4)*z^2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (hκ s hs) (sq_nonneg z)
    linarith
  calc
    _ ≤ Real.exp (-(κ 2 s*z^2/2))*(‖P‖^L*Real.exp ‖P‖) :=
      mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)
    _ = ‖P‖^L*Real.exp (-(κ 2 s*z^2/2)+‖P‖) := by rw [Real.exp_add]; ring
    _ ≤ (K*e*|z|^3)^L*Real.exp (-(c0/4)*z^2) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hP _) hx (Real.exp_nonneg _)
        (pow_nonneg (by positivity) _)
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul]

end EulerianBridge.Saddle.ActualPerturbationGaussian20261203
#print axioms EulerianBridge.Saddle.ActualPerturbationGaussian20261203.perturbation_eval_sum
#print axioms EulerianBridge.Saddle.ActualPerturbationGaussian20261203.perturbation_norm_bound
#print axioms EulerianBridge.Saddle.ActualPerturbationGaussian20261203.gaussian_exponential_remainder
