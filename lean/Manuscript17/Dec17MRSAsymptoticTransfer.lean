import Mathlib
noncomputable section
namespace Manuscript17.Dec17MRSAsymptoticTransfer
open Filter Real
/-! cor:m17-res-asymptotic. Transfer of the two rescaled MRS integral
limits to the four large-order spectral limits. The dominated convergence
estimates for the actual inverse Langevin integrands are inputs. -/
def eps (a : ℝ) := 1/2-a
def F (a : ℝ) := a^2/4
def Fgap (a : ℝ) := 1/16-F a
def Fprime (a d : ℝ) := a/(2*d)
def edgeLow (a I : ℝ) := 2*I/a
def edgeHigh (a d : ℝ) := 4*d/a

theorem epsilon_positive (a : ℝ) (ha : a < 1/2) : 0 < eps a := by unfold eps; linarith
theorem epsilon_upper (a : ℝ) (ha : 0 < a) : eps a < 1/2 := by unfold eps; linarith
theorem F_gap_factor (a : ℝ) : Fgap a=eps a*(1-eps a)/4 := by unfold Fgap F eps; ring
theorem F_gap_positive (a : ℝ) (ha : 0 < a) (hb : a < 1/2) : 0 < Fgap a := by
  rw [F_gap_factor]
  have h := epsilon_positive a hb
  have h' := epsilon_upper a ha
  exact div_pos (mul_pos h (by linarith : 0 < 1-eps a)) (by norm_num)
theorem F_gap_ratio (a : ℝ) (ha : a < 1/2) :
    Fgap a/eps a=(1-eps a)/4 := by
  rw [F_gap_factor]
  field_simp [(epsilon_positive a ha).ne']
theorem F_gap_ratio_bound (a : ℝ) (ha : 0 < a) (hb : a < 1/2) :
    1/8 < Fgap a/eps a ∧ Fgap a/eps a < 1/4 := by
  rw [F_gap_ratio a hb]
  constructor <;> linarith [epsilon_positive a hb,epsilon_upper a ha]
theorem rescaled_denominator (a v : ℝ) (ha : a < 1/2) :
    (1/2-a*Real.cos (Real.sqrt (eps a)*v))/eps a =
      1+a*(1-Real.cos (Real.sqrt (eps a)*v))/eps a := by
  have hn := (epsilon_positive a ha).ne'
  field_simp [hn]
  unfold eps
  ring
theorem rescaled_denominator_lower (a v : ℝ) (ha : 0 < a) (hb : a < 1/2) :
    1 ≤ (1/2-a*Real.cos (Real.sqrt (eps a)*v))/eps a := by
  rw [rescaled_denominator a v hb]
  have h := epsilon_positive a hb
  have hcos := Real.cos_le_one (Real.sqrt (eps a)*v)
  have hp : 0 ≤ a*(1-Real.cos (Real.sqrt (eps a)*v))/eps a := by exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hcos)) h.le
  linarith
theorem rescaled_quadratic_majorant (a v c : ℝ) (ha : 0 < a) (hb : a < 1/2)
    (h : c*(Real.sqrt (eps a)*v)^2 ≤ 1-Real.cos (Real.sqrt (eps a)*v)) :
    1+a*c*v^2 ≤ (1/2-a*Real.cos (Real.sqrt (eps a)*v))/eps a := by
  rw [rescaled_denominator a v hb]
  have he := epsilon_positive a hb
  rw [mul_pow,Real.sq_sqrt he.le] at h
  have hh := (le_div_iff₀ he).2 (show a*c*v^2*eps a ≤ a*(1-Real.cos (Real.sqrt (eps a)*v)) by nlinarith [mul_le_mul_of_nonneg_left h ha.le])
  linarith
theorem eps_from_sqrt_product (a A : ℝ) (ha : a < 1/2) :
    A^2*eps a=(A*Real.sqrt (eps a))^2 := by rw [mul_pow,Real.sq_sqrt (epsilon_positive a ha).le]
theorem eps_limit (a : ℕ → ℝ) (h : Tendsto a atTop (nhds (1/2))) :
    Tendsto (fun n => eps (a n)) atTop (nhds 0) := by
  simpa [eps] using (tendsto_const_nhds (x:= (1/2:ℝ))).sub h
theorem eps_scaled_limit (a A : ℕ → ℝ) (ha : ∀ n, a n < 1/2)
    (h : Tendsto (fun n => A n*Real.sqrt (eps (a n))) atTop (nhds (1/2))) :
    Tendsto (fun n => A n^2*eps (a n)) atTop (nhds (1/4)) := by
  have he := h.pow 2
  simpa only [← eps_from_sqrt_product _ _ (ha _),show (1/2:ℝ)^2=1/4 by norm_num] using he
theorem Fgap_scaled_identity (a A : ℝ) :
    A^2*Fgap a=(A^2*eps a)*(1-eps a)/4 := by rw [F_gap_factor]; ring
theorem Fgap_scaled_limit (a A : ℕ → ℝ) (ha : Tendsto a atTop (nhds (1/2)))
    (h : Tendsto (fun n => A n^2*eps (a n)) atTop (nhds (1/4))) :
    Tendsto (fun n => A n^2*Fgap (a n)) atTop (nhds (1/16)) := by
  have h1 : Tendsto (fun n => 1-eps (a n)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (eps_limit a ha)
  have hh := (h.mul h1).div_const 4
  simpa [Fgap_scaled_identity,show (1/4:ℝ)*1/4=1/16 by norm_num,show (1/4:ℝ)/4=1/16 by norm_num] using hh
theorem Phi_prime_scaled_identity (a A d : ℝ) (ha : a < 1/2) :
    d/A^3=(d*(eps a*Real.sqrt (eps a)))/(A*Real.sqrt (eps a))^3 := by
  by_cases hA : A=0
  · simp [hA]
  · have he := epsilon_positive a ha
    have hn := (Real.sqrt_pos.2 he).ne'
    field_simp [hA,hn]
    rw [Real.sq_sqrt he.le]
theorem Phi_prime_scaled_limit (a A d : ℕ→ℝ) (ha : ∀ n, a n < 1/2)
    (h1 : Tendsto (fun n => A n*Real.sqrt (eps (a n))) atTop (nhds (1/2)))
    (h2 : Tendsto (fun n => d n*(eps (a n)*Real.sqrt (eps (a n)))) atTop (nhds (1/4))) :
    Tendsto (fun n => d n/A n^3) atTop (nhds 2) := by
  have hh := h2.div (h1.pow 3) (by norm_num : (1/2:ℝ)^3 ≠ 0)
  convert hh using 1
  · funext n
    exact Phi_prime_scaled_identity (a n) (A n) (d n) (ha n)
  · norm_num
theorem Fprime_scaled_identity (a A d : ℝ) (hA : A ≠ 0) :
    A^3*Fprime a d=a/(2*(d/A^3)) := by
  unfold Fprime
  by_cases hd : d=0
  · simp [hd]
  · field_simp [hA,hd] <;> ring
theorem Fprime_scaled_limit (a A d : ℕ→ℝ) (hA : ∀ n, A n ≠ 0)
    (ha : Tendsto a atTop (nhds (1/2))) (hd : Tendsto (fun n => d n/A n^3) atTop (nhds 2)) :
    Tendsto (fun n => A n^3*Fprime (a n) (d n)) atTop (nhds (1/8)) := by
  have ht := (tendsto_const_nhds (x:=(2:ℝ))).mul hd
  have hh := ha.div ht (by norm_num : (2:ℝ)*2 ≠ 0)
  convert hh using 1
  · funext n; exact Fprime_scaled_identity _ _ _ (hA n)
  · norm_num
theorem upper_edge_scaled_identity (a A d : ℝ) :
    edgeHigh a d/A^3=4*(d/A^3)/a := by unfold edgeHigh; ring
theorem upper_edge_scaled_limit (a A d : ℕ→ℝ)
    (ha : Tendsto a atTop (nhds (1/2))) (hd : Tendsto (fun n => d n/A n^3) atTop (nhds 2)) :
    Tendsto (fun n => edgeHigh (a n) (d n)/A n^3) atTop (nhds 16) := by
  have hh := ((tendsto_const_nhds (x:=(4:ℝ))).mul hd).div ha (by norm_num : (1/2:ℝ) ≠ 0)
  convert hh using 1
  · funext n; exact upper_edge_scaled_identity _ _ _
  · norm_num
theorem lower_edge_scaled_limit (a A I : ℕ→ℝ) (h : Tendsto (fun n => I n/A n) atTop (nhds 4))
    (ha : Tendsto a atTop (nhds (1/2))) :
    Tendsto (fun n => edgeLow (a n) (I n)/A n) atTop (nhds 16) := by
  have hh := ((tendsto_const_nhds (x:=(2:ℝ))).mul h).div ha (by norm_num : (1/2:ℝ) ≠ 0)
  convert hh using 1
  · funext n
    unfold edgeLow
    simp only [Pi.div_apply,Pi.mul_apply]
    simp [div_eq_mul_inv] <;> ring
  · norm_num
theorem condition_scaled_identity (A L U : ℝ) (hA : A ≠ 0) :
    (U/L)/A^2=(U/A^3)/(L/A) := by
  by_cases hL : L=0
  · simp [hL]
  · field_simp [hA,hL] <;> ring
theorem condition_scaled_limit (A L U : ℕ→ℝ) (hA : ∀ n, A n ≠ 0)
    (hl : Tendsto (fun n => L n/A n) atTop (nhds 16))
    (hu : Tendsto (fun n => U n/A n^3) atTop (nhds 16)) :
    Tendsto (fun n => (U n/L n)/A n^2) atTop (nhds 1) := by
  have hh := hu.div hl (by norm_num : (16:ℝ) ≠ 0)
  convert hh using 1
  · funext n; exact condition_scaled_identity _ _ _ (hA n)
  · norm_num
theorem inverse_index_identity (A d : ℝ) (hA : 0 < A) (hd : 0 < d) :
    A/Real.sqrt d=Real.sqrt (1/(d/A^2)) := by
  rw [one_div_div,Real.sqrt_div (sq_nonneg A),Real.sqrt_sq_eq_abs,abs_of_pos hA]
theorem inverse_index_limit (A d : ℕ→ℝ) (hA : ∀ n, 0 < A n) (hd : ∀ n, 0 < d n)
    (h : Tendsto (fun n => d n/A n^2) atTop (nhds 1)) :
    Tendsto (fun n => A n/Real.sqrt (d n)) atTop (nhds 1) := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).div h (by norm_num : (1:ℝ) ≠ 0)
  have he := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  convert he using 1
  · funext n; exact inverse_index_identity _ _ (hA n) (hd n)
  · norm_num
#print axioms epsilon_positive
#print axioms epsilon_upper
#print axioms F_gap_factor
#print axioms F_gap_positive
#print axioms F_gap_ratio
#print axioms F_gap_ratio_bound
#print axioms rescaled_denominator
#print axioms rescaled_denominator_lower
#print axioms rescaled_quadratic_majorant
#print axioms eps_from_sqrt_product
#print axioms eps_limit
#print axioms eps_scaled_limit
#print axioms Fgap_scaled_identity
#print axioms Fgap_scaled_limit
#print axioms Phi_prime_scaled_identity
#print axioms Phi_prime_scaled_limit
#print axioms Fprime_scaled_identity
#print axioms Fprime_scaled_limit
#print axioms upper_edge_scaled_identity
#print axioms upper_edge_scaled_limit
#print axioms lower_edge_scaled_limit
#print axioms condition_scaled_identity
#print axioms condition_scaled_limit
#print axioms inverse_index_identity
#print axioms inverse_index_limit
end Manuscript17.Dec17MRSAsymptoticTransfer
