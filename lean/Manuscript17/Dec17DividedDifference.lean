import Mathlib
noncomputable section
namespace Manuscript17.Dec17DividedDifference
open Finset Real
/-! M17 prop:m17-res-symbol. The finite monomial kernel, with diagonal
extension and the actual trigonometric phase pairing. Daleckii--Krein
and Fourier diagonalisation are classical inputs. -/
def dd (n : ℕ) (v w : ℝ) := ∑ k ∈ range n, v^k*w^(n-1-k)
def K (a θ t : ℝ) (n : ℕ) :=
  dd n (a*Real.cos (t+θ/2)) (a*Real.cos (t-θ/2))
theorem dd_zero (v w : ℝ) : dd 0 v w=0 := by simp [dd]
theorem dd_one (v w : ℝ) : dd 1 v w=1 := by simp [dd]
theorem dd_step (n : ℕ) (v w : ℝ) : dd (n+1) v w=dd n v w*w+v^n := by
  unfold dd
  rw [sum_range_succ,sum_mul]
  have hh : ∑ k ∈ range n,v^k*w^(n+1-1-k)=∑ k ∈ range n,v^k*w^(n-1-k)*w := by
    apply sum_congr rfl
    intro k hk
    have he : n+1-1-k=(n-1-k)+1 := by have := mem_range.mp hk; omega
    rw [he,pow_succ,mul_assoc]
  rw [hh]; simp
theorem dd_telescopes (n : ℕ) (v w : ℝ) : (v-w)*dd n v w=v^n-w^n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    rw [dd_step,pow_succ,pow_succ]
    linear_combination w*ih
theorem dd_off_diagonal (n : ℕ) (v w : ℝ) (h : v≠w) : dd n v w=(v^n-w^n)/(v-w) := by
  apply (eq_div_iff (sub_ne_zero.mpr h)).2
  rw [mul_comm,dd_telescopes]
theorem dd_diagonal (n : ℕ) (v : ℝ) : dd (n+1) v v=(n+1:ℝ)*v^n := by
  unfold dd
  have hh : ∀ k ∈ range (n+1), v^k*v^(n+1-1-k)=v^n := by
    intro k hk
    rw [← pow_add]
    congr 1
    have := mem_range.mp hk
    omega
  rw [sum_congr rfl hh]
  simp [nsmul_eq_mul]
theorem dd_symm (n : ℕ) (v w : ℝ) : dd n v w=dd n w v := by
  by_cases h : v=w
  · subst w; rfl
  · rw [dd_off_diagonal n v w h,dd_off_diagonal n w v (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)] <;> ring
theorem dd_scale (n : ℕ) (a v w : ℝ) : dd (n+1) (a*v) (a*w)=a^n*dd (n+1) v w := by
  unfold dd
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hh : k+(n+1-1-k)=n := by have := mem_range.mp hk; omega
  rw [mul_pow,mul_pow]
  calc
    _ = (a^k*a^(n+1-1-k))*(v^k*w^(n+1-1-k)) := by ring
    _ = _ := by rw [← pow_add,hh]
theorem dd_bound (n : ℕ) (a v w : ℝ) (ha : 0≤a) (hv : |v|≤a) (hw : |w|≤a) :
    |dd (n+1) v w|≤(n+1:ℝ)*a^n := by
  unfold dd
  calc
    _ ≤ ∑ k ∈ range (n+1), |v^k*w^(n+1-1-k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n+1), a^n := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul,abs_pow,abs_pow]
      have he := mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) hv k) (pow_le_pow_left₀ (abs_nonneg w) hw (n+1-1-k))
        (pow_nonneg (abs_nonneg w) (n+1-1-k)) (pow_nonneg ha k)
      have hh : k+(n+1-1-k)=n := by have := mem_range.mp hk; omega
      rw [← pow_add,hh] at he
      exact he
    _ = _ := by simp [nsmul_eq_mul]
theorem dd_three (v w : ℝ) : dd 3 v w=v^2+v*w+w^2 := by norm_num [dd,sum_range_succ]; ring
theorem dd_five (v w : ℝ) : dd 5 v w=v^4+v^3*w+v^2*w^2+v*w^3+w^4 := by norm_num [dd,sum_range_succ]; ring
theorem dd_three_symmetric (v w : ℝ) : dd 3 v w=(v+w)^2-v*w := by rw [dd_three]; ring
theorem dd_five_symmetric (v w : ℝ) : dd 5 v w=(v+w)^4-3*v*w*(v+w)^2+(v*w)^2 := by rw [dd_five]; ring
theorem cos_pair_sum (t θ : ℝ) : Real.cos (t+θ/2)+Real.cos (t-θ/2)=2*Real.cos t*Real.cos (θ/2) := by
  rw [Real.cos_add,Real.cos_sub]; ring
theorem cos_pair_product (t θ : ℝ) : Real.cos (t+θ/2)*Real.cos (t-θ/2)=Real.cos t^2+Real.cos (θ/2)^2-1 := by
  rw [Real.cos_add,Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq (θ/2),
    congrArg (fun x : ℝ => x*Real.sin (θ/2)^2) (Real.sin_sq_add_cos_sq t)]
theorem kernel_even (a θ t : ℝ) (n : ℕ) : K a (-θ) t n=K a θ t n := by
  unfold K
  rw [show t+ -θ/2=t-θ/2 by ring,show t- -θ/2=t+θ/2 by ring,dd_symm]
theorem kernel_diagonal (a t : ℝ) (n : ℕ) : K a 0 t (n+1)=(n+1:ℝ)*(a*Real.cos t)^n := by simp [K,dd_diagonal]
theorem kernel_scale (a θ t : ℝ) (n : ℕ) : K a θ t (n+1)=a^n*K 1 θ t (n+1) := by simp [K,dd_scale]
theorem kernel_uniform (a θ t : ℝ) (n : ℕ) (ha : 0≤a) :
    |K a θ t (n+1)|≤(n+1:ℝ)*a^n := by
  unfold K
  apply dd_bound n a _ _ ha
  all_goals
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)
theorem phase_modulus (u v : ℂ) :
    Complex.normSq (u+v)=Complex.normSq u+Complex.normSq v+2*(u.re*v.re+u.im*v.im) := by
  simp [Complex.normSq_apply]; ring
theorem phase_pair (t : ℝ) :
    Complex.normSq (Complex.ofReal (Real.cos t)+Complex.I*Complex.ofReal (Real.sin t)+(Complex.ofReal (Real.cos t)-Complex.I*Complex.ofReal (Real.sin t)))=4*Real.cos t^2 := by
  have he :
      Complex.ofReal (Real.cos t)+Complex.I*Complex.ofReal (Real.sin t)+
        (Complex.ofReal (Real.cos t)-Complex.I*Complex.ofReal (Real.sin t)) =
      Complex.ofReal (2*Real.cos t) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [he,Complex.normSq_ofReal]
  ring
theorem kernel_three (a θ t : ℝ) :
    K a θ t 3=a^2*(4*Real.cos t^2*Real.cos (θ/2)^2-(Real.cos t^2+Real.cos (θ/2)^2-1)) := by
  unfold K
  rw [dd_three_symmetric,show a*Real.cos (t+θ/2)+a*Real.cos (t-θ/2)=a*(Real.cos (t+θ/2)+Real.cos (t-θ/2)) by ring,cos_pair_sum]
  rw [show a*Real.cos (t+θ/2)*(a*Real.cos (t-θ/2))=a^2*(Real.cos (t+θ/2)*Real.cos (t-θ/2)) by ring,cos_pair_product]
  ring
theorem kernel_five (a θ t : ℝ) :
    K a θ t 5=a^4*((2*Real.cos t*Real.cos (θ/2))^4-3*(Real.cos t^2+Real.cos (θ/2)^2-1)*(2*Real.cos t*Real.cos (θ/2))^2+(Real.cos t^2+Real.cos (θ/2)^2-1)^2) := by
  unfold K
  let v := a*Real.cos (t+θ/2)
  let w := a*Real.cos (t-θ/2)
  change dd 5 v w = _
  rw [dd_five_symmetric]
  have hs : v+w=a*(2*Real.cos t*Real.cos (θ/2)) := by
    dsimp [v,w]
    rw [← mul_add,cos_pair_sum]
  have hp : v*w=a^2*(Real.cos t^2+Real.cos (θ/2)^2-1) := by
    dsimp [v,w]
    calc
      _ = a^2*(Real.cos (t+θ/2)*Real.cos (t-θ/2)) := by ring
      _ = _ := by rw [cos_pair_product]
  rw [hs,hp]
  ring
theorem half_angle_conversion (θ : ℝ) : Real.cos (θ/2)^2=(1+Real.cos θ)/2 := by
  have h := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  linarith
theorem weighted_kernel_bound (a θ t : ℝ) (n : ℕ) (ha : 0≤a) :
    |Real.cos t^2*K a θ t (n+1)|≤(n+1:ℝ)*a^n := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h : Real.cos t^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.sin t)]
  calc
    _ ≤ 1*|K a θ t (n+1)| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact kernel_uniform a θ t n ha
#print axioms dd_zero
#print axioms dd_one
#print axioms dd_step
#print axioms dd_telescopes
#print axioms dd_off_diagonal
#print axioms dd_diagonal
#print axioms dd_symm
#print axioms dd_scale
#print axioms dd_bound
#print axioms dd_three
#print axioms dd_five
#print axioms dd_three_symmetric
#print axioms dd_five_symmetric
#print axioms cos_pair_sum
#print axioms cos_pair_product
#print axioms kernel_even
#print axioms kernel_diagonal
#print axioms kernel_scale
#print axioms kernel_uniform
#print axioms phase_modulus
#print axioms phase_pair
#print axioms kernel_three
#print axioms kernel_five
#print axioms half_angle_conversion
#print axioms weighted_kernel_bound
end Manuscript17.Dec17DividedDifference
