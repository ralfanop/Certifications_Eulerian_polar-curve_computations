import M15_V607C_FreeFrame

/-! The free hyperbolic frame has a removable zero-frequency value.
The system in that frame is integrable on the forward matching interval,
also for complex frequencies. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

def regularC (w : ℂ) (t : ℝ) : ℂ := Complex.cosh (w*(t:ℂ))

def regularS (w : ℂ) (t : ℝ) : ℂ :=
  if w=0 then (t:ℂ) else Complex.sinh (w*(t:ℂ))/w

def regularFrame (w : ℂ) (t : ℝ) (f p : ℂ) : ℂ × ℂ :=
  (regularC w t*f-regularS w t*p,-w^2*regularS w t*f+regularC w t*p)

theorem regularFrame_zero_frequency (t : ℝ) (f p : ℂ) :
    regularFrame 0 t f p=(f-(t:ℂ)*p,p) := by
  simp [regularFrame,regularC,regularS]

theorem regularFrame_zero_position (w f p : ℂ) :
    regularFrame w 0 f p=(f,p) := by
  by_cases hw : w=0 <;> simp [regularFrame,regularC,regularS,hw]

theorem regularFrame_real {r : ℝ} (hr : r≠0) (t : ℝ) (f p : ℂ) :
    regularFrame (r:ℂ) t f p=freeFrame r t f p := by
  simp [regularFrame,regularC,regularS,freeFrame,freeC,freeS,show (r:ℂ)≠0 by exact_mod_cast hr]

theorem regularC_deriv (w : ℂ) (t : ℝ) :
    HasDerivAt (regularC w) (w^2*regularS w t) t := by
  by_cases hw : w=0
  · subst w
    have he : regularC 0 = (fun _ : ℝ => (1:ℂ)) := by funext x; simp [regularC]
    rw [he]
    simpa [regularS] using hasDerivAt_const t (1:ℂ)
  · have h' := (Complex.hasDerivAt_cosh (w*(t:ℂ))).scomp t
      ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul w)
    convert h' using 1
    simp only [regularS,if_neg hw,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,smul_eq_mul]
    field_simp [hw] <;> ring

theorem regularS_deriv (w : ℂ) (t : ℝ) :
    HasDerivAt (regularS w) (regularC w t) t := by
  by_cases hw : w=0
  · subst w
    have he : regularS 0 = (fun x : ℝ => (x:ℂ)) := by funext x; simp [regularS]
    rw [he]
    simpa [regularC] using Complex.ofRealCLM.hasDerivAt (x:=t)
  · have h := ((Complex.hasDerivAt_sinh (w*(t:ℂ))).scomp t
      ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul w)).div_const w
    simp only [regularS,if_neg hw,regularC]
    convert h using 1
    · funext x; simp [regularS,hw]
    · simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,smul_eq_mul]
      field_simp [hw]

theorem regularCS_identity (w : ℂ) (t : ℝ) :
    regularC w t^2-w^2*regularS w t^2=1 := by
  by_cases hw : w=0
  · subst w; simp [regularC,regularS]
  · unfold regularC regularS
    rw [if_neg hw]
    field_simp [hw]

theorem regularFrame_recover (w : ℂ) (t : ℝ) (f p : ℂ) :
    regularC w t*(regularFrame w t f p).1+regularS w t*(regularFrame w t f p).2=f := by
  have h := regularCS_identity w t
  unfold regularFrame
  dsimp
  linear_combination f*h

theorem regularFrame_recover_momentum (w : ℂ) (t : ℝ) (f p : ℂ) :
    w^2*regularS w t*(regularFrame w t f p).1+regularC w t*(regularFrame w t f p).2=p := by
  have h := regularCS_identity w t
  unfold regularFrame
  dsimp
  linear_combination p*h

theorem regularFrame_deriv {w : ℂ} {f p V : ℝ→ℂ} (t : ℝ)
    (hf : HasDerivAt f (p t) t) (hp : HasDerivAt p ((V t+w^2)*f t) t) :
    HasDerivAt (fun t => regularFrame w t (f t) (p t))
      (-regularS w t*V t*f t,regularC w t*V t*f t) t := by
  have hc := regularC_deriv w t
  have hs := regularS_deriv w t
  have h₁ := (hc.mul hf).sub (hs.mul hp)
  have h₂ := ((hs.const_mul (-w^2)).mul hf).add (hc.mul hp)
  convert h₁.prodMk h₂ using 1 <;> try rfl
  ring

def frameConstant : ℝ := Real.exp 1+2

theorem frameConstant_ge_one : 1≤frameConstant := by
  unfold frameConstant
  linarith [Real.exp_pos 1]

theorem regularC_norm {w : ℂ} {t : ℝ} (ht : 0≤t) (hwt : ‖w‖*t≤1) :
    ‖regularC w t‖≤frameConstant := by
  let z := w*(t:ℂ)
  have hz : ‖z‖≤1 := by simpa [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] using hwt
  have h1 := (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr hz)
  have h2 := (Complex.norm_exp_le_exp_norm (-z)).trans (Real.exp_le_exp.mpr (by simpa using hz))
  change ‖Complex.cosh z‖≤_
  rw [Complex.cosh,norm_div,Complex.norm_two]
  have hh := (norm_add_le (Complex.exp z) (Complex.exp (-z))).trans (add_le_add h1 h2)
  unfold frameConstant
  linarith

theorem regularS_norm {w : ℂ} {t : ℝ} (ht : 0≤t) (hwt : ‖w‖*t≤1) :
    ‖regularS w t‖≤frameConstant*t := by
  by_cases hw : w=0
  · subst w
    simp only [regularS,if_true,Complex.norm_real,Real.norm_of_nonneg ht]
    exact le_mul_of_one_le_left ht frameConstant_ge_one
  · let z := w*(t:ℂ)
    have hz : ‖z‖≤1 := by simpa [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] using hwt
    have h1 := Complex.norm_exp_sub_one_le hz
    have h2 := Complex.norm_exp_sub_one_le (show ‖-z‖≤1 by simpa using hz)
    have hh : ‖Complex.sinh z‖≤2*‖z‖ := by
      rw [Complex.sinh,norm_div,Complex.norm_two,show Complex.exp z-Complex.exp (-z) =
        (Complex.exp z-1)-(Complex.exp (-z)-1) by ring]
      have h := (norm_sub_le (Complex.exp z-1) (Complex.exp (-z)-1)).trans (add_le_add h1 h2)
      rw [norm_neg] at h
      linarith
    rw [regularS,if_neg hw,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr
    change ‖Complex.sinh z‖≤_
    refine hh.trans ?_
    have h : ‖z‖=‖w‖*t := by simp [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    rw [h]
    unfold frameConstant
    nlinarith [mul_nonneg (Real.exp_pos 1).le (mul_nonneg ht (norm_nonneg w))]

theorem regularFrame_position_bound {w : ℂ} {t : ℝ} (ht : 0≤t) (hwt : ‖w‖*t≤1) (f p : ℂ) :
    ‖f‖≤frameConstant*(1+t)*‖regularFrame w t f p‖ := by
  let z := regularFrame w t f p
  calc
    ‖f‖=‖regularC w t*z.1+regularS w t*z.2‖ := by rw [regularFrame_recover]
    _ ≤ ‖regularC w t‖*‖z.1‖+‖regularS w t‖*‖z.2‖ := by simpa only [norm_mul] using norm_add_le (regularC w t*z.1) (regularS w t*z.2)
    _ ≤ frameConstant*‖z‖+(frameConstant*t)*‖z‖ :=
      add_le_add (mul_le_mul (regularC_norm ht hwt) (norm_fst_le z) (norm_nonneg _) (by unfold frameConstant; positivity))
        (mul_le_mul (regularS_norm ht hwt) (norm_snd_le z) (norm_nonneg _) (by unfold frameConstant; positivity))
    _ = _ := by ring

theorem regularFrame_deriv_bound {w : ℂ} {t C : ℝ} (ht : 0≤t) (hwt : ‖w‖*t≤1)
    (hC : 0≤C) {V f p : ℂ} (hV : ‖V‖≤C/(1+t)^4) :
    ‖(-regularS w t*V*f,regularC w t*V*f)‖≤
      C*frameConstant^2/(1+t)^2*‖regularFrame w t f p‖ := by
  have hM : 0≤frameConstant := zero_le_one.trans frameConstant_ge_one
  have hs : ‖regularS w t‖≤frameConstant*(1+t) :=
    (regularS_norm ht hwt).trans (by nlinarith)
  have hc : ‖regularC w t‖≤frameConstant*(1+t) :=
    (regularC_norm ht hwt).trans (by nlinarith)
  have hf := regularFrame_position_bound ht hwt f p
  have he : frameConstant*(1+t)*(C/(1+t)^4)*(frameConstant*(1+t)*‖regularFrame w t f p‖)=
      C*frameConstant^2/(1+t)^2*‖regularFrame w t f p‖ := by
    field_simp [show 1+t≠0 by linarith]
    <;> ring
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_mul,norm_mul,norm_neg,← he]
    exact mul_le_mul (mul_le_mul hs hV (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)
  · rw [norm_mul,norm_mul,← he]
    exact mul_le_mul (mul_le_mul hc hV (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)

end M15.Threshold
