import Manuscript13.EllisFiniteCovariance20261216
import Manuscript13.EllisKernelApplications20261216
/-! Quantitative bounds for finite observations of the actual averaged
Ellis kernel, including separation and regularized quadratic forms. -/
open MeasureTheory Set Filter
open scoped BigOperators Matrix
namespace Manuscript13.EllisCovarianceStability20261217
noncomputable section
open Manuscript13.EllisFiniteCovariance20261216
open Manuscript13.EllisKernelApplications20261216
open Manuscript13.EllisFourierClosure20261129 (averagedKernel)

theorem correlation_positive (a q : ℝ) (ha : 0<a) : 0<correlation a q := by
  unfold correlation
  exact mul_pos (by positivity) (kernel_strict_positive a q ha)

theorem correlation_far (a q : ℝ) (ha : 0<a) (hq : q≠0) :
    correlation a q≤2/(a*|q|) := by
  rw [correlation_closed a q ha hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : 0≤(2+a*|q|)*Real.exp (-(a*|q|)) := by positivity
  linarith

theorem covariance_offdiag_bound {ι : Type*} (a R : ℝ) (ha : 0<a) (hR : 0<R)
    (p : ι → ℝ) (i j : ι) (h : R≤a*|p i-p j|) :
    ‖covariance a p i j‖≤2/R := by
  have hp : 0<a*|p i-p j| := hR.trans_le h
  have hn : p i-p j≠0 := by intro hz; simp [hz] at hp
  unfold covariance
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (correlation_nonneg a _ ha)]
  exact (correlation_far a _ ha hn).trans (div_le_div_of_nonneg_left (by norm_num) hR h)

def observationMass {ι : Type*} (F : Finset ι) (v : ι → ℂ) : ℝ :=
  ∑ i ∈ F, ‖v i‖^2

def observationL1 {ι : Type*} (F : Finset ι) (v : ι → ℂ) : ℝ :=
  ∑ i ∈ F, ‖v i‖

theorem observationMass_nonneg {ι : Type*} (F : Finset ι) (v : ι → ℂ) :
    0≤observationMass F v := Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem observationL1_nonneg {ι : Type*} (F : Finset ι) (v : ι → ℂ) :
    0≤observationL1 F v := Finset.sum_nonneg (fun i _ => norm_nonneg _)

theorem covarianceEnergy_norm {ι : Type*} (F : Finset ι) (a : ℝ) (ha : 0<a) (p : ι → ℝ) (v : ι → ℂ) :
    ‖covarianceEnergy F a p v‖≤observationL1 F v^2 := by
  unfold covarianceEnergy observationL1
  calc
    _ ≤ ∑ i ∈ F, ‖∑ j ∈ F, star (v i)*v j*covariance a p i j‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ F, ∑ j ∈ F, ‖v i‖*‖v j‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,norm_star]
      simpa using mul_le_mul_of_nonneg_left (covariance_entry_bound a ha p i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

def ridgeEnergy {ι : Type*} (F : Finset ι) (a lam : ℝ) (p : ι → ℝ) (v : ι → ℂ) : ℝ :=
  (covarianceEnergy F a p v).re+lam*observationMass F v

theorem ridge_coercive {ι : Type*} (F : Finset ι) (a lam : ℝ) (ha : 0<a) (p : ι → ℝ) (v : ι → ℂ) :
    lam*observationMass F v≤ridgeEnergy F a lam p v := by
  unfold ridgeEnergy
  linarith [energy_nonnegative F a ha p v]

theorem ridge_upper {ι : Type*} (F : Finset ι) (a lam : ℝ) (ha : 0<a) (p : ι → ℝ) (v : ι → ℂ) :
    ridgeEnergy F a lam p v≤observationL1 F v^2+lam*observationMass F v := by
  unfold ridgeEnergy
  have h := (Complex.re_le_norm (covarianceEnergy F a p v)).trans (covarianceEnergy_norm F a ha p v)
  linarith

theorem ridge_positive {ι : Type*} (F : Finset ι) (a lam : ℝ) (ha : 0<a) (hlam : 0<lam) (p : ι → ℝ) (v : ι → ℂ)
    (i : ι) (hi : i∈F) (hv : v i≠0) : 0<ridgeEnergy F a lam p v := by
  have h : ‖v i‖^2≤observationMass F v := Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) hi
  have hp : 0<observationMass F v := (sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le h
  exact (mul_pos hlam hp).trans_le (ridge_coercive F a lam ha p v)

theorem ridge_parameter_difference {ι : Type*} (F : Finset ι) (a lam μ : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    ridgeEnergy F a μ p v-ridgeEnergy F a lam p v=(μ-lam)*observationMass F v := by
  unfold ridgeEnergy
  ring

theorem ridge_parameter_mono {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    Monotone (fun lam => ridgeEnergy F a lam p v) := by
  intro lam μ h
  have he := ridge_parameter_difference F a lam μ p v
  have hn := mul_nonneg (sub_nonneg.mpr h) (observationMass_nonneg F v)
  linarith

theorem ridge_translation {ι : Type*} (F : Finset ι) (a lam h : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    ridgeEnergy F a lam (fun i=>p i+h) v=ridgeEnergy F a lam p v := by
  unfold ridgeEnergy
  rw [energy_translation]

theorem ridge_scale {ι : Type*} (F : Finset ι) (a lam k : ℝ) (ha : 0<a) (hk : 0<k)
    (p : ι → ℝ) (v : ι → ℂ) :
    ridgeEnergy F (a*k) lam (fun i=>p i/k) v=ridgeEnergy F a lam p v := by
  unfold ridgeEnergy
  rw [energy_scaling F a k ha hk p v]

theorem observationMass_smul {ι : Type*} (F : Finset ι) (v : ι → ℂ) (c : ℂ) :
    observationMass F (fun i=>c*v i)=‖c‖^2*observationMass F v := by
  unfold observationMass
  simp_rw [norm_mul,mul_pow,Finset.mul_sum]

theorem covarianceEnergy_smul {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) (c : ℂ) :
    covarianceEnergy F a p (fun i=>c*v i)=((‖c‖^2:ℝ):ℂ)*covarianceEnergy F a p v := by
  unfold covarianceEnergy
  simp only [Finset.mul_sum,star_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h : star c*c=((‖c‖^2:ℝ):ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← h]
  ring

theorem ridge_smul {ι : Type*} (F : Finset ι) (a lam : ℝ) (p : ι → ℝ) (v : ι → ℂ) (c : ℂ) :
    ridgeEnergy F a lam p (fun i=>c*v i)=‖c‖^2*ridgeEnergy F a lam p v := by
  unfold ridgeEnergy
  rw [covarianceEnergy_smul,observationMass_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

def observationError {ι : Type*} (F : Finset ι) (a : ℝ) (p r : ι → ℝ) (v : ι → ℂ) : ℂ :=
  covarianceEnergy F a p v-covarianceEnergy F a r v

theorem observationError_sum {ι : Type*} (F : Finset ι) (a : ℝ) (p r : ι → ℝ) (v : ι → ℂ) :
    observationError F a p r v=
      ∑ i ∈ F, ∑ j ∈ F, star (v i)*v j*(covariance a p i j-covariance a r i j) := by
  unfold observationError covarianceEnergy
  simp only [← Finset.sum_sub_distrib,mul_sub]

theorem observationError_bound {ι : Type*} (F : Finset ι) (a ε : ℝ) (p r : ι → ℝ) (v : ι → ℂ)
    (he : ∀ i∈F, ∀ j∈F, ‖covariance a p i j-covariance a r i j‖≤ε) :
    ‖observationError F a p r v‖≤ε*observationL1 F v^2 := by
  rw [observationError_sum]
  unfold observationL1
  calc
    _ ≤ ∑ i ∈ F, ‖∑ j ∈ F, star (v i)*v j*(covariance a p i j-covariance a r i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ F, ∑ j ∈ F, ε*(‖v i‖*‖v j‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,norm_star,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (he i hi j hj) (by positivity)
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

theorem ridge_observation_error {ι : Type*} (F : Finset ι) (a lam ε : ℝ) (p r : ι → ℝ) (v : ι → ℂ)
    (he : ∀ i∈F, ∀ j∈F, ‖covariance a p i j-covariance a r i j‖≤ε) :
    |ridgeEnergy F a lam p v-ridgeEnergy F a lam r v|≤ε*observationL1 F v^2 := by
  unfold ridgeEnergy
  have hh : (covarianceEnergy F a p v).re+lam*observationMass F v-
      ((covarianceEnergy F a r v).re+lam*observationMass F v)=(observationError F a p r v).re := by
    simp only [observationError,Complex.sub_re]
    ring
  rw [hh]
  exact (Complex.abs_re_le_norm _).trans (observationError_bound F a ε p r v he)

theorem correlation_diameter_far (a R : ℝ) (ha : 0<a) (hR : 0<R) (x y : ℝ) (h : R≤a*|x-y|) :
    0≤correlation a (x-y) ∧ correlation a (x-y)≤2/R := by
  have hp : 0<a*|x-y| := hR.trans_le h
  have hn : x-y≠0 := by intro hz; simp [hz] at hp
  exact ⟨correlation_nonneg a _ ha,(correlation_far a _ ha hn).trans (div_le_div_of_nonneg_left (by norm_num) hR h)⟩

theorem separated_minor_bound (a R q : ℝ) (ha : 0<a) (hR : 0<R) (h : R≤a*|q|) :
    1-(2/R)^2≤1-correlation a q^2 := by
  have h' := (correlation_diameter_far a R ha hR q 0 (by simpa using h)).2
  have h0 := correlation_nonneg a q ha
  have hh : correlation a q≤2/R := by simpa using h'
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤2/R+correlation a q by positivity)]
end
end Manuscript13.EllisCovarianceStability20261217
#print axioms Manuscript13.EllisCovarianceStability20261217.correlation_positive
#print axioms Manuscript13.EllisCovarianceStability20261217.correlation_far
#print axioms Manuscript13.EllisCovarianceStability20261217.covariance_offdiag_bound
#print axioms Manuscript13.EllisCovarianceStability20261217.observationMass
#print axioms Manuscript13.EllisCovarianceStability20261217.observationL1
#print axioms Manuscript13.EllisCovarianceStability20261217.observationMass_nonneg
#print axioms Manuscript13.EllisCovarianceStability20261217.observationL1_nonneg
#print axioms Manuscript13.EllisCovarianceStability20261217.covarianceEnergy_norm
#print axioms Manuscript13.EllisCovarianceStability20261217.ridgeEnergy
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_coercive
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_upper
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_positive
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_parameter_difference
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_parameter_mono
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_translation
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_scale
#print axioms Manuscript13.EllisCovarianceStability20261217.observationMass_smul
#print axioms Manuscript13.EllisCovarianceStability20261217.covarianceEnergy_smul
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_smul
#print axioms Manuscript13.EllisCovarianceStability20261217.observationError
#print axioms Manuscript13.EllisCovarianceStability20261217.observationError_sum
#print axioms Manuscript13.EllisCovarianceStability20261217.observationError_bound
#print axioms Manuscript13.EllisCovarianceStability20261217.ridge_observation_error
#print axioms Manuscript13.EllisCovarianceStability20261217.correlation_diameter_far
#print axioms Manuscript13.EllisCovarianceStability20261217.separated_minor_bound
