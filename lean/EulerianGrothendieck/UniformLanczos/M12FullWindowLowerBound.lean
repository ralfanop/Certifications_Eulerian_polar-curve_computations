import UniformLanczos.M12FullWindowUniformAssembly

noncomputable section
open Set Finset MeasureTheory intervalIntegral
open UniformLanczos.Rate514AveragedKernel
open UniformLanczos.M12CombinedWindowCoercivity
namespace UniformLanczos.M12FullWindowLowerBound

/-- The lower bound for the averaged kernel need not be zero.
It is enough to dominate a possibly negative quadratic part. -/
theorem averaged_lower (K : ℝ → ℤ → ℤ → ℝ) (W : Finset ℤ)
    (e : ℝ) (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hLower : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ x : ℤ → ℝ,
      -e*(∑ k∈W,x k^2) ≤ ∑ k∈W,∑ m∈W,K τ k m*x k*x m)
    (x : ℤ → ℝ) :
    -e*(∑ k∈W,x k^2) ≤ ∑ k∈W,∑ m∈W,averageKernel K k m*x k*x m := by
  rw [averageKernel_quadratic_integral K hCont W x]
  have hcont : Continuous (fun τ : ℝ =>
      ∑ k∈W,∑ m∈W,K τ k m*x k*x m) := by
    apply continuous_finset_sum W
    intro k hk
    apply continuous_finset_sum W
    intro m hm
    exact ((hCont k m).mul continuous_const).mul continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0:ℝ)≤1)
    (continuous_const.intervalIntegrable (0:ℝ) 1)
    (hcont.intervalIntegrable 0 1)
    (fun τ hτ => hLower τ hτ x)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hi

/-- A diagonal lower bound d0 absorbs the averaged negative part e.
The surviving gap is d0-e; no PSD hypothesis is used. -/
theorem full_from_lower (K : ℝ → ℤ → ℤ → ℝ) (W : Finset ℤ)
    (μ : ℤ → ℝ) (d0 e : ℝ)
    (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hLower : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ x : ℤ → ℝ,
      -e*(∑ k∈W,x k^2) ≤ ∑ k∈W,∑ m∈W,K τ k m*x k*x m)
    (hDiag : ∀ k∈W,d0≤μ k) :
    FullWindowCoercivity W (averageKernel K) μ (d0-e) := by
  intro x
  have h := averaged_lower K W e hCont hLower x
  have hd : d0*(∑ k∈W,x k^2) ≤ ∑ k∈W,μ k*x k^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (hDiag k hk) (sq_nonneg _))
  linarith

end UniformLanczos.M12FullWindowLowerBound
#print axioms UniformLanczos.M12FullWindowLowerBound.averaged_lower
#print axioms UniformLanczos.M12FullWindowLowerBound.full_from_lower
