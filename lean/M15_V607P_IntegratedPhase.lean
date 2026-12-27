import M15_V607P_ActualPotentialGerm
import M15_V607P_CausalStability
import Mathlib.Analysis.Calculus.MeanValue

/-! Reconstruct a uniformly damped causal phase from a logarithmic
Jacobian approximation. Integrating the Jacobian, rather than subtracting
two large approximate coordinates, preserves the causal damping. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

def integratedPhase (J : ℝ→ℂ) (s v : ℝ) : ℂ :=
  if s<v then Complex.exp (-2*(∫ t in fixedScale s..fixedScale v,J t)) else 0

theorem integratedPhase_meas {J : ℝ→ℂ} (hJ : Continuous J) :
    StronglyMeasurable (fun z : ℝ×ℝ => integratedPhase J z.1 z.2) := by
  let F := fun v : ℝ => ∫ t in (0:ℝ)..v,J t
  have hF : Continuous F := continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
  have h : (fun z : ℝ×ℝ => ∫ t in fixedScale z.1..fixedScale z.2,J t)=
      fun z => F (fixedScale z.2)-F (fixedScale z.1) := by
    funext z
    unfold F
    rw [← integral_add_adjacent_intervals (hJ.intervalIntegrable 0 _) (hJ.intervalIntegrable _ _)]
    abel
  unfold integratedPhase
  rw [show (fun z : ℝ×ℝ => if z.1<z.2 then Complex.exp (-2*(∫ t in fixedScale z.1..fixedScale z.2,J t)) else 0)=
    (Set.indicator {z : ℝ×ℝ | z.1<z.2} (fun z => Complex.exp (-2*(∫ t in fixedScale z.1..fixedScale z.2,J t)))) by rfl]
  simp_rw [show ∀ z : ℝ×ℝ, (∫ t in fixedScale z.1..fixedScale z.2,J t)=F (fixedScale z.2)-F (fixedScale z.1) from congrFun h]
  exact ((continuous_const.mul ((hF.comp (fixedScale_cont.comp continuous_snd)).sub
    (hF.comp (fixedScale_cont.comp continuous_fst)))).cexp.stronglyMeasurable).indicator
      (measurableSet_lt measurable_fst measurable_snd)

theorem integratedPhase_re {J : ℝ→ℂ} (hJ : Continuous J)
    (h : ∀ u≥1, (1/2:ℝ)≤(J u).re) {s v : ℝ} (hsv : s≤v) :
    (-(2:ℂ)*(∫ t in fixedScale s..fixedScale v,J t)).re≤ -(fixedScale v-fixedScale s) := by
  have hle := max_le_max_left (1:ℝ) hsv
  have hr : (1/2:ℝ)*(fixedScale v-fixedScale s)≤
      ∫ u in fixedScale s..fixedScale v,(J u).re := by
    have hc : Continuous (fun u => (J u).re) := Complex.continuous_re.comp hJ
    have hh := integral_mono_on hle (continuous_const.intervalIntegrable (μ:=volume) _ _) (hc.intervalIntegrable (μ:=volume) _ _)
      (fun u hu => h u ((le_max_left (1:ℝ) s).trans hu.1))
    rw [mul_comm]
    simpa [fixedScale,intervalIntegral.integral_const,smul_eq_mul] using hh
  have he := (Complex.reCLM.intervalIntegral_comp_comm (hJ.intervalIntegrable (μ:=volume) (fixedScale s) (fixedScale v))).symm
  change (∫ t in fixedScale s..fixedScale v,J t).re=∫ u in fixedScale s..fixedScale v,(J u).re at he
  rw [Complex.mul_re]
  norm_num [he]
  linarith

theorem integratedPhase_bound {J : ℝ→ℂ} (hJ : Continuous J)
    (h : ∀ u≥1, (1/2:ℝ)≤(J u).re) (s v : ℝ) : ‖integratedPhase J s v‖≤1 := by
  by_cases hsv : s<v
  · rw [integratedPhase,if_pos hsv,Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr ((integratedPhase_re hJ h hsv.le).trans
      (neg_nonpos.mpr (sub_nonneg.mpr (max_le_max_left _ hsv.le))))
  · simp [integratedPhase,hsv]

theorem exp_difference_left_bound (a b : ℂ) (d : ℝ) (ha : a.re≤ -d) (hb : b.re≤ -d) :
    ‖Complex.exp a-Complex.exp b‖≤Real.exp (-d)*‖a-b‖ := by
  let f := fun t : ℝ => Complex.exp (b+(t:ℂ)*(a-b))
  let f' := fun t : ℝ => Complex.exp (b+(t:ℂ)*(a-b))*(a-b)
  have hder (t : ℝ) : HasDerivAt f (f' t) t := by
    have h0 : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) t := by simpa using (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
    have h := (h0.mul_const (a-b)).const_add b
    simpa [f,f',mul_comm] using h.cexp
  have hbound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖f' t‖≤Real.exp (-d)*‖a-b‖ := by
    unfold f'
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left ha ht.1,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2.le)]
  have H := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hder t).hasDerivWithinAt) hbound
  simpa [f] using H

theorem integratedPhase_error {J J' : ℝ→ℂ} (hJ : Continuous J) (hJ' : Continuous J')
    (h : ∀ u≥1, (1/2:ℝ)≤(J u).re) (h' : ∀ u≥1, (1/2:ℝ)≤(J' u).re)
    {ε : ℝ} (hε : 0≤ε) (hc : ∀ u≥1, ‖J u-J' u‖≤ε) (s v : ℝ) :
    ‖integratedPhase J s v-integratedPhase J' s v‖≤2*ε := by
  by_cases hsv : s<v
  · rw [integratedPhase,integratedPhase,if_pos hsv,if_pos hsv]
    let a := -(2:ℂ)*(∫ t in fixedScale s..fixedScale v,J t)
    let b := -(2:ℂ)*(∫ t in fixedScale s..fixedScale v,J' t)
    let d := fixedScale v-fixedScale s
    have hd : 0≤d := sub_nonneg.mpr (max_le_max_left _ hsv.le)
    have hb : ‖a-b‖≤2*ε*d := by
      unfold a b
      rw [← mul_sub,← intervalIntegral.integral_sub (hJ.intervalIntegrable _ _) (hJ'.intervalIntegrable _ _),norm_mul,norm_neg,Complex.norm_ofNat]
      have H := norm_integral_le_of_norm_le_const (a:=fixedScale s) (b:=fixedScale v)
        (f:=fun u => J u-J' u) (C:=ε) (fun u hu => hc u (by
          rw [uIoc_of_le (show fixedScale s≤fixedScale v from max_le_max_left _ hsv.le)] at hu
          exact (le_max_left _ _).trans hu.1.le))
      rw [abs_of_nonneg hd] at H
      exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring)
    refine (exp_difference_left_bound a b d (integratedPhase_re hJ h hsv.le)
      (integratedPhase_re hJ' h' hsv.le)).trans ?_
    calc
      _ ≤ Real.exp (-d)*(2*ε*d) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = (2*ε)*(d/Real.exp d) := by rw [Real.exp_neg,div_eq_mul_inv]; ring
      _ ≤ 2*ε := mul_le_of_le_one_right (by positivity) ((div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp d]))
  · simp [integratedPhase,hsv,hε]

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
variable (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))

theorem sheetScaledJacobian_cont (hx : 0<x) (hd : d.R≤x) :
    Continuous (sheetScaledJacobian hk n y x) := by
  let g := scaledGenerator k hk.le n
  have ht := fun s => hd.trans (sheetScaledPoint_ge g hx.le s)
  have hc : Continuous (sheetScaledPoint g x) := g.U_cont.comp (continuous_const.mul fixedScale_cont)
  have he : sheetScaledJacobian hk n y x=fun s => d.jac (sheetScaledPoint g x s)/(g.D (sheetScaledPoint g x s):ℂ) := by
    funext s
    unfold sheetScaledJacobian jac rayJac
    dsimp only
    rw [max_eq_right (ht s)]
  rw [he]
  exact ((rayJac_cont k n y d.R (fun _ hx => d.ray_outer hx)).comp hc).div
    (Complex.continuous_ofReal.comp (g.D_cont.comp hc)) (fun _ => by exact_mod_cast (g.D_pos _).ne')

theorem sheetScaledPhase_integrated (hx : 0<x) (hd : d.R<x) :
    sheetScaledPhase hk n y x=integratedPhase (sheetScaledJacobian hk n y x) := by
  funext s v
  by_cases hsv : s<v
  · rw [sheetScaledPhase,integratedPhase,if_pos hsv,if_pos hsv]
    congr 2
    let g := scaledGenerator k hk.le n
    let F := fun t : ℝ => d.coordinate (g.U (g.distance x*t))/(g.distance x:ℂ)
    have hp := hx.trans_le (g.distance_ge hx.le)
    have hpc : (g.distance x:ℂ)≠0 := by exact_mod_cast hp.ne'
    have hle : fixedScale s≤fixedScale v := max_le_max_left _ hsv.le
    have hF (t : ℝ) (ht : t∈uIcc (fixedScale s) (fixedScale v)) : HasDerivAt F (sheetScaledJacobian hk n y x t) t := by
      have ht1 : 1≤t := by rw [uIcc_of_le hle] at ht; exact (le_max_left _ _).trans ht.1
      let u := g.U (g.distance x*t)
      have hu : x≤u := by
        simpa [u,rayScaledPoint] using rayScaledPoint_ge g hx.le ht1
      have h := (g.U_deriv (g.distance x*t)).comp t ((hasDerivAt_id t).const_mul (g.distance x))
      have hh := ((d.coordinate_deriv (hd.trans_le hu)).scomp t h).div_const (g.distance x:ℂ)
      convert hh using 1
      simp only [sheetScaledJacobian,sheetScaledPoint,rayScaledPoint,fixedScale_eq ht1]
      change Jplus k n (shifted y u)/(g.D u:ℂ)=
        ((g.D u)⁻¹*(g.distance x*1):ℝ) • Jplus k n (shifted y u)/(g.distance x:ℂ)
      rw [Complex.real_smul]
      push_cast
      field_simp [hpc,show (g.D u:ℂ)≠0 by exact_mod_cast (g.D_pos u).ne'] <;> ring
    have he := integral_eq_sub_of_hasDerivAt hF ((d.sheetScaledJacobian_cont hx hd.le).intervalIntegrable _ _)
    rw [he]
    have hc (t : ℝ) : F (fixedScale t)=sheetScaledCoordinate hk n y x t := by
      unfold F sheetScaledCoordinate sheetScaledPoint rayScaledPoint
      dsimp only [g]
      apply congrArg (fun z : ℂ => z/((scaledGenerator k hk.le n).distance x:ℂ))
      exact d.coordinate_exact (hd.le.trans (sheetScaledPoint_ge (scaledGenerator k hk.le n) hx.le t))
    rw [hc,hc]
  · simp [sheetScaledPhase,integratedPhase,hsv]

end RayData
end M15.Normalized.ComplexGeometry
