import M15_Jost540_ComplexSobolev

/-! Concrete Eulerian Hamiltonians on complex L², exact static threshold,
common distributional H² domain, and the bounded perturbation identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

theorem weakDerivativeC_green {f df ddf : HC} (hfd : WeakDerivativeC f df)
    (hdd : WeakDerivativeC df ddf) :
    ⟪f,ddf⟫_ℂ + ⟪df,df⟫_ℂ = 0 := by
  obtain ⟨hr,hi⟩ := (weakDerivativeC_iff f df).mp hfd
  obtain ⟨hrr,hii⟩ := (weakDerivativeC_iff df ddf).mp hdd
  have h1 := weakDerivative_all_graph hrr (weak_mem_closedGraph hr)
  have h2 := weakDerivative_all_graph hii (weak_mem_closedGraph hi)
  have h3 := weakDerivative_all_graph hii (weak_mem_closedGraph hr)
  have h4 := weakDerivative_all_graph hrr (weak_mem_closedGraph hi)
  apply Complex.ext
  · rw [Complex.add_re,inner_re_split,inner_re_split,Complex.zero_re]
    linarith
  · rw [Complex.add_im,inner_im_split,inner_im_split,Complex.zero_im]
    linarith

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

theorem schrodingerC_form_identity (u : (schrodingerC V C hV hC).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    (⟪u.val,schrodingerC V C hV hC u⟫_ℂ).re =
       ‖df‖^2+(⟪u.val,multiplierC V C hV hC u.val⟫_ℂ).re := by
  have he := congrArg Complex.re (weakDerivativeC_green h1 h2)
  rw [Complex.add_re,Complex.zero_re] at he
  have hn : (⟪df,df⟫_ℂ).re = ‖df‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) df
  rw [hn] at he
  rw [schrodingerC_weak_action V C hV hC u df ddf h1 h2,inner_add_right,inner_neg_right,
    Complex.add_re,Complex.neg_re]
  linarith

theorem schrodingerC_expectation_real (u : (schrodingerC V C hV hC).domain) :
    (⟪u.val,schrodingerC V C hV hC u⟫_ℂ).im = 0 := by
  obtain ⟨df,ddf,hfd,hdd⟩ : u.val ∈ SobolevH2C := by
    rw [← schrodingerC_domain_H2 V C hV hC]
    exact u.property
  have he := congrArg Complex.im (weakDerivativeC_green hfd hdd)
  rw [Complex.add_im,Complex.zero_im] at he
  have hdf : (⟪df,df⟫_ℂ).im = 0 := by
    have h : (⟪df,df⟫_ℂ).im = -(⟪df,df⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) df df
    linarith
  rw [hdf,add_zero] at he
  have hh := multiplierC_symm V C hV hC u.val u.val
  have hzero : (⟪u.val,multiplierC V C hV hC u.val⟫_ℂ).im = 0 := by
    have h : (⟪u.val,multiplierC V C hV hC u.val⟫_ℂ).im =
      -(⟪multiplierC V C hV hC u.val,u.val⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    rw [← hh] at h
    linarith
  rw [schrodingerC_weak_action V C hV hC u df ddf hfd hdd,inner_add_right,inner_neg_right,
    Complex.add_im,Complex.neg_im,he,hzero,neg_zero,add_zero]

theorem resolvent_contract (f : H) : ‖resolvent V C hV hC f‖ ≤ ‖f‖ := by
  let z := solveGraph V C hV hC f
  have he := solveGraph_spec V C hV hC f z
  have hy := shiftedEnergy_lower V C hV hC (graphPair z)
  rw [← j_eq,← d_eq] at hy
  rw [shiftedB_diag] at he
  have hnorm := norm_inner_le_norm (𝕜 := ℝ) f (j z)
  have hreal : ⟪f,j z⟫_ℝ ≤ ‖f‖*‖j z‖ := (le_abs_self _).trans hnorm
  change ‖j z‖ ≤ ‖f‖
  by_contra! h
  nlinarith [sq_nonneg ‖d z‖,mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg f) h)]

theorem resolventC_contract (f : HC) : ‖resolventC V C hV hC f‖ ≤ ‖f‖ := by
  have h1 := resolvent_contract V C hV hC (reL f)
  have h2 := resolvent_contract V C hV hC (imL f)
  have hh : ‖resolventC V C hV hC f‖^2 ≤ ‖f‖^2 := by
    rw [complex_norm_sq,complex_norm_sq f,resolventC,reL_extendComplex,imL_extendComplex]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  nlinarith [norm_nonneg (resolventC V C hV hC f),norm_nonneg f]

theorem resolventC_nonneg (f : HC) :
    0 ≤ (⟪f,resolventC V C hV hC f⟫_ℂ).re := by
  rw [inner_re_split,resolventC,reL_extendComplex,imL_extendComplex]
  exact add_nonneg (resolvent_nonneg V C hV hC (reL f)) (resolvent_nonneg V C hV hC (imL f))

theorem schrodingerC_common_domain (V' : ℝ → ℝ) (C' : ℝ)
    (hV' : Continuous V') (hC' : ∀ x, |V' x| ≤ C') :
    (schrodingerC V C hV hC).domain = (schrodingerC V' C' hV' hC').domain := by
  apply SetLike.ext'
  rw [schrodingerC_domain_H2,schrodingerC_domain_H2]

theorem schrodingerC_action_difference (V' : ℝ → ℝ) (C' : ℝ)
    (hV' : Continuous V') (hC' : ∀ x, |V' x| ≤ C')
    (u : (schrodingerC V C hV hC).domain) (z : (schrodingerC V' C' hV' hC').domain)
    (huz : u.val = z.val) :
    schrodingerC V C hV hC u-schrodingerC V' C' hV' hC' z =
      multiplierC V C hV hC u.val-multiplierC V' C' hV' hC' u.val := by
  obtain ⟨df,ddf,hfd,hdd⟩ : u.val ∈ SobolevH2C := by
    rw [← schrodingerC_domain_H2 V C hV hC]
    exact u.property
  have hfd' : WeakDerivativeC z.val df := huz ▸ hfd
  rw [schrodingerC_weak_action V C hV hC u df ddf hfd hdd,
    schrodingerC_weak_action V' C' hV' hC' z df ddf hfd' hdd,← huz]
  abel

end M15.ClosedForm

namespace M15.Jost522.Fredholm.Eulerian
open M15.ClosedForm

def eulerianSchrodingerC (c : ℝ) : HC →ₗ.[ℂ] HC :=
  schrodingerC (boundedPotential c) (2+8*|c|) (boundedPotential_cont c) (potential_uniform_bound c)

def potentialCLMC (c : ℝ) : HC →L[ℂ] HC :=
  multiplierC (boundedPotential c) (2+8*|c|) (boundedPotential_cont c) (potential_uniform_bound c)

theorem eulerianSchrodingerC_selfadjoint (c : ℝ) : IsSelfAdjoint (eulerianSchrodingerC c) :=
  schrodingerC_selfadjoint _ _ _ _

theorem eulerianSchrodingerC_dense (c : ℝ) :
    Dense ((eulerianSchrodingerC c).domain : Set HC) := schrodingerC_dense _ _ _ _

theorem eulerianSchrodingerC_closed (c : ℝ) :
    IsClosed ((eulerianSchrodingerC c).graph : Set (HC × HC)) := schrodingerC_closed _ _ _ _

theorem eulerianSchrodingerC_domain (c : ℝ) :
    ((eulerianSchrodingerC c).domain : Set HC) = SobolevH2C := schrodingerC_domain_H2 _ _ _ _

theorem eulerianSchrodingerC_common_domain (c t : ℝ) :
    (eulerianSchrodingerC c).domain = (eulerianSchrodingerC t).domain :=
  schrodingerC_common_domain _ _ _ _ _ _ _ _

theorem eulerianSchrodingerC_distribution_domain (c : ℝ) (f : HC) :
    f ∈ (eulerianSchrodingerC c).domain ↔
    ∃ df ddf : HC,
      (∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, g x*df x) + (∫ x, deriv g x*f x) = 0) ∧
      (∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, g x*ddf x) + (∫ x, deriv g x*df x) = 0) :=
  schrodingerC_distribution_domain _ _ _ _ f

theorem eulerianSchrodingerC_action (c : ℝ) (u : (eulerianSchrodingerC c).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    eulerianSchrodingerC c u = -ddf+potentialCLMC c u.val :=
  schrodingerC_weak_action _ _ _ _ _ _ _ h1 h2

theorem eulerianSchrodingerC_potential_ae (c : ℝ) (f : HC) :
    potentialCLMC c f =ᵐ[volume] fun x => (boundedPotential c x : ℂ)*f x :=
  multiplierC_ae _ _ _ _ f

theorem eulerianSchrodingerC_action_ae (c : ℝ) (u : (eulerianSchrodingerC c).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    eulerianSchrodingerC c u =ᵐ[volume]
      fun x => -ddf x+(boundedPotential c x : ℂ)*u.val x := by
  rw [eulerianSchrodingerC_action c u df ddf h1 h2]
  filter_upwards [Lp.coeFn_add (-ddf) (potentialCLMC c u.val),Lp.coeFn_neg ddf,
    eulerianSchrodingerC_potential_ae c u.val] with x hx hneg hp
  simp only [Pi.add_apply,Pi.neg_apply] at hx hneg
  rw [hx,hneg,hp]

theorem eulerianSchrodingerC_action_difference (c t : ℝ)
    (u : (eulerianSchrodingerC c).domain) (z : (eulerianSchrodingerC t).domain)
    (huz : u.val = z.val) :
    eulerianSchrodingerC c u-eulerianSchrodingerC t z =
      potentialCLMC c u.val-potentialCLMC t u.val :=
  schrodingerC_action_difference _ _ _ _ _ _ _ _ u z huz

theorem eulerianSchrodingerC_lower (c : ℝ) (u : (eulerianSchrodingerC c).domain) :
    -(2+8*|c|)*‖u.val‖^2 ≤ (⟪eulerianSchrodingerC c u,u.val⟫_ℂ).re :=
  schrodingerC_lower_bound _ _ _ _ u

theorem eulerianSchrodingerC_threshold (c : ℝ) :
    (∀ u : (eulerianSchrodingerC c).domain,
      0 ≤ (⟪eulerianSchrodingerC c u,u.val⟫_ℂ).re) ↔ c ≤ staticCritical :=
  (schrodingerC_nonnegative_iff_real _ _ _ _).trans (eulerianSchrodinger_exact_threshold c)

theorem eulerianSchrodingerC_supercritical (c : ℝ) (hc : staticCritical < c) :
    ∃ u : (eulerianSchrodingerC c).domain,
      (⟪eulerianSchrodingerC c u,u.val⟫_ℂ).re < 0 := by
  by_contra! h
  exact (not_le_of_gt hc) ((eulerianSchrodingerC_threshold c).mp h)

theorem eulerianSchrodingerC_minus_nonneg (g : ℝ) (hg : 0 ≤ g)
    (u : (eulerianSchrodingerC (-g)).domain) :
      0 ≤ (⟪eulerianSchrodingerC (-g) u,u.val⟫_ℂ).re :=
  (eulerianSchrodingerC_threshold (-g)).mpr (by linarith [staticCritical_pos]) u

end M15.Jost522.Fredholm.Eulerian
