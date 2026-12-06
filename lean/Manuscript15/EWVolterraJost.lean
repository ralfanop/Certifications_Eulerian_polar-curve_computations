import Mathlib
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript15.EWVolterraJost

-- Outgoing Volterra kernel, extended by zero for y ≤ x.
def kernel (k x y : ℝ) : ℝ := Real.sin (k*max (y-x) 0)/k

theorem kernel_bound (k : ℝ) (hk : 0 < k) (x y : ℝ) :
    |kernel k x y| ≤ 1/k := by
  rw [kernel,abs_div,abs_of_pos hk]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk.le

theorem kernel_lipschitz (k : ℝ) (hk : 0 < k) (x z y : ℝ) :
    |kernel k x y-kernel k z y| ≤ |x-z| := by
  have hbase : LipschitzWith 1 (fun t : ℝ => y-t) := by
    apply LipschitzWith.mk_one
    intro a b
    rw [Real.dist_eq,Real.dist_eq]
    rw [show y-a-(y-b)= -(a-b) by ring,abs_neg]
  have hmax := (hbase.max_const 0).dist_le_mul x z
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hmax
  unfold kernel
  rw [← sub_div,abs_div,abs_of_pos hk]
  apply (div_le_iff₀ hk).2
  calc
    |Real.sin (k*max (y-x) 0)-Real.sin (k*max (y-z) 0)| ≤
        |k*max (y-x) 0-k*max (y-z) 0| := Real.abs_sin_sub_sin_le _ _
    _ = k*|max (y-x) 0-max (y-z) 0| := by
      rw [← mul_sub,abs_mul,abs_of_pos hk]
    _ ≤ |x-z| * k := by
      rw [mul_comm (|x-z|) k]
      exact mul_le_mul_of_nonneg_left hmax hk.le

def integrand (k : ℝ) (V : ℝ → ℝ) (f : BoundedContinuousFunction ℝ ℂ) (x y : ℝ) : ℂ :=
  kernel k x y • (V y • f y)

def volterra (k : ℝ) (V : ℝ → ℝ) (f : BoundedContinuousFunction ℝ ℂ) (x : ℝ) : ℂ :=
  ∫ y, integrand k V f x y

theorem integrand_integrable (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ)
    (hV : ∀ y, 0 ≤ V y) (hVi : Integrable V) (f : BoundedContinuousFunction ℝ ℂ) (x : ℝ) :
    Integrable (integrand k V f x) := by
  have hkc : Continuous (fun y => kernel k x y) := by unfold kernel; fun_prop
  apply (hVi.mul_const ((1/k)*‖f‖)).mono'
    (hkc.aestronglyMeasurable.smul (hVi.aestronglyMeasurable.smul f.continuous.aestronglyMeasurable))
  filter_upwards [] with y
  change ‖kernel k x y • (V y • f y)‖ ≤ V y * ((1/k)*‖f‖)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hV y)]
  have h := mul_le_mul (kernel_bound k hk x y) (f.norm_coe_le_norm y)
    (norm_nonneg _) (by positivity : 0 ≤ 1/k)
  calc
    |kernel k x y| * (V y*‖f y‖) = V y*(|kernel k x y| * ‖f y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (hV y)

theorem volterra_norm_bound (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ)
    (hV : ∀ y, 0 ≤ V y) (hVi : Integrable V) (f : BoundedContinuousFunction ℝ ℂ) (x : ℝ) :
    ‖volterra k V f x‖ ≤ ((∫ y,V y)/k)*‖f‖ := by
  unfold volterra
  have h := norm_integral_le_of_norm_le (hVi.mul_const ((1/k)*‖f‖))
    (f := integrand k V f x) (Filter.Eventually.of_forall fun y => by
      rw [integrand,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hV y)]
      have hh := mul_le_mul (kernel_bound k hk x y) (f.norm_coe_le_norm y)
        (norm_nonneg _) (by positivity : 0 ≤ 1/k)
      calc
        |kernel k x y| * (V y*‖f y‖) = V y*(|kernel k x y| * ‖f y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (hV y))
  rw [integral_mul_const] at h
  convert h using 1 <;> ring

theorem volterra_continuous (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ)
    (hV : ∀ y, 0 ≤ V y) (hVi : Integrable V) (f : BoundedContinuousFunction ℝ ℂ) :
    Continuous (volterra k V f) := by
  apply (LipschitzWith.of_dist_le' (K := (∫ y,V y)*‖f‖) (f := volterra k V f) ?_).continuous
  intro x z
  rw [dist_eq_norm,Real.dist_eq,volterra,volterra,
    ← integral_sub (integrand_integrable k hk V hV hVi f x)
      (integrand_integrable k hk V hV hVi f z)]
  have h := norm_integral_le_of_norm_le (hVi.mul_const (|x-z| * ‖f‖))
    (f := fun y => integrand k V f x y-integrand k V f z y)
    (Filter.Eventually.of_forall fun y => by
      rw [integrand,integrand,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (hV y)]
      have hh := mul_le_mul (kernel_lipschitz k hk x z y) (f.norm_coe_le_norm y)
        (norm_nonneg _) (abs_nonneg _)
      calc
        |kernel k x y-kernel k z y| * (V y*‖f y‖) =
          V y*(|kernel k x y-kernel k z y| * ‖f y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (hV y))
  rw [integral_mul_const] at h
  convert h using 1 <;> ring

def step (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ) (hV : ∀ y, 0 ≤ V y)
    (hVi : Integrable V) (b f : BoundedContinuousFunction ℝ ℂ) : BoundedContinuousFunction ℝ ℂ :=
  b + BoundedContinuousFunction.ofNormedAddCommGroup (volterra k V f)
    (volterra_continuous k hk V hV hVi f) _ (volterra_norm_bound k hk V hV hVi f)

theorem step_difference (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ)
    (hV : ∀ y, 0 ≤ V y) (hVi : Integrable V) (b f g : BoundedContinuousFunction ℝ ℂ) :
    dist (step k hk V hV hVi b f) (step k hk V hV hVi b g) ≤
      ((∫ y,V y)/k)*dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  have he : volterra k V (f-g) x = volterra k V f x-volterra k V g x := by
    unfold volterra
    rw [← integral_sub (integrand_integrable k hk V hV hVi f x)
      (integrand_integrable k hk V hV hVi g x)]
    congr 1
    funext y
    simp only [integrand,BoundedContinuousFunction.sub_apply,smul_sub]
  change ‖b x+volterra k V f x-(b x+volterra k V g x)‖ ≤
    ((∫ y,V y)/k)*‖f-g‖
  rw [show b x+volterra k V f x-(b x+volterra k V g x) = volterra k V f x-volterra k V g x by ring,← he]
  exact volterra_norm_bound k hk V hV hVi (f-g) x

theorem volterra_contracting_solution (k : ℝ) (hk : 0 < k) (V : ℝ → ℝ)
    (hV : ∀ y, 0 ≤ V y) (hVi : Integrable V)
    (hsmall : (∫ y,V y) < k) (b : BoundedContinuousFunction ℝ ℂ) :
    ∃! f : BoundedContinuousFunction ℝ ℂ, ∀ x, f x=b x+volterra k V f x := by
  let K : NNReal := ⟨(∫ y,V y)/k,div_nonneg (integral_nonneg hV) hk.le⟩
  have hc : ContractingWith K (step k hk V hV hVi b) := by
    constructor
    · change (∫ y,V y)/k < 1
      exact (div_lt_one hk).2 hsmall
    · exact LipschitzWith.of_dist_le_mul (step_difference k hk V hV hVi b)
  let f := hc.fixedPoint _
  have hf := hc.fixedPoint_isFixedPt
  refine ⟨f,?_,?_⟩
  · intro x
    have hx := congrArg (fun g : BoundedContinuousFunction ℝ ℂ => g x) hf.eq
    exact hx.symm
  · intro g hg
    apply hc.fixedPoint_unique
    apply BoundedContinuousFunction.ext
    intro x
    exact (hg x).symm

end Manuscript15.EWVolterraJost

#print axioms Manuscript15.EWVolterraJost.kernel_bound
#print axioms Manuscript15.EWVolterraJost.kernel_lipschitz
#print axioms Manuscript15.EWVolterraJost.integrand_integrable
#print axioms Manuscript15.EWVolterraJost.volterra_norm_bound
#print axioms Manuscript15.EWVolterraJost.volterra_continuous
#print axioms Manuscript15.EWVolterraJost.step_difference
#print axioms Manuscript15.EWVolterraJost.volterra_contracting_solution
