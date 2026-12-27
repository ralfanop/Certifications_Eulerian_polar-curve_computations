import M15_V607K_SingularMatching
import M15_V607J_JointCoefficientAudit

/-! The fixed asymptotic parity basis is the actual limit in the global
Jost matching identity on every logarithmic sheet. Its second entries
are precisely the threshold Jost data, with the Wronskian sign. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Threshold

theorem regularFrame_preserves_det (w : ℂ) (t : ℝ) (f p h q : ℂ) :
    (regularFrame w t f p).1*(regularFrame w t h q).2-
      (regularFrame w t f p).2*(regularFrame w t h q).1=f*q-p*h := by
  have H := regularCS_identity w t
  unfold regularFrame
  dsimp
  linear_combination (f*q-p*h)*H

theorem regularFrame_moving_modulation {d : ℝ} (hd : 0<d) (f p S U : ℂ)
    (hS : S=Complex.exp 1*f)
    (hU : U=Complex.exp 1*(p+((1/d:ℝ):ℂ)*f)/((1/d:ℝ):ℂ)) :
    regularFrame ((1/d:ℝ):ℂ) d f p=
      (S-(Complex.exp (-1)*Complex.sinh 1)*U,
       ((1/d:ℝ):ℂ)*((Complex.exp (-1)*Complex.cosh 1)*U-S)) := by
  let r := ((1/d:ℝ):ℂ)
  have hr : r≠0 := by dsimp [r]; exact_mod_cast (one_div_pos.mpr hd).ne'
  have hrd : r*(d:ℂ)=1 := by
    dsimp [r]; push_cast; field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']
  have he : Complex.exp (-1)*Complex.exp 1=1 := by rw [← Complex.exp_add]; norm_num
  have hsum : Complex.cosh 1+Complex.sinh 1=Complex.exp 1 := by
    rw [Complex.cosh,Complex.sinh]
    ring
  have hcancel (z : ℂ) : Complex.exp (-1)*z*(Complex.exp 1*(p+r*f)/r)=z*(p+r*f)/r := by
    calc
      _ = (Complex.exp (-1)*Complex.exp 1)*(z*(p+r*f)/r) := by ring
      _ = _ := by rw [he,one_mul]
  change U=Complex.exp 1*(p+r*f)/r at hU
  change regularFrame r d f p=(S-(Complex.exp (-1)*Complex.sinh 1)*U,
    r*((Complex.exp (-1)*Complex.cosh 1)*U-S))
  rw [hS,hU]
  apply Prod.ext
  · simp only [regularFrame,regularC,regularS,if_neg hr,hrd]
    rw [hcancel]
    field_simp [hr]
    linear_combination (f*r)*hsum
  · simp only [regularFrame,regularC,regularS,if_neg hr,hrd]
    rw [hcancel]
    field_simp [hr]
    linear_combination -(f*r^2)*hsum

end M15.Threshold
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.SpatialContinuation M15.CentralODE

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

theorem U_at_zero_limit : Tendsto (fun x => m.U x 0) atTop (𝓝 0) := by
  obtain ⟨R,C,hR,hC,h⟩ := m.connector_uniform_small
  have ht := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n)).pow 2 |>.const_mul C
  have hlim : Tendsto (fun x => C/g.generator.distance x^2) atTop (𝓝 0) := by
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at ht
    exact ht.congr (fun x => by simp [Function.comp_def,div_eq_mul_inv,inv_pow,LogGeometry.generator])
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop R] with x hx
  exact (norm_snd_le _).trans (h x hx 0 left_mem_uIcc)

def outgoingMatchedFrame (_m : MovingFamily g c j) (x : ℝ) : State :=
  regularFrame ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)
    (g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x))
    (g.rightMom c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x))

include m in
theorem outgoingMatchedFrame_limit :
    Tendsto m.outgoingMatchedFrame atTop (𝓝 ((1:ℂ),0)) := by
  have hr := Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto |>.comp
    (show Tendsto (fun x => 1/g.generator.distance x) atTop (𝓝 0) by
      simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n))
  simp only [Complex.ofReal_zero] at hr
  have hS := m.S_at_zero_limit
  have hU := m.U_at_zero_limit
  have h := (hS.sub (hU.const_mul (Complex.exp (-1)*Complex.sinh 1))).prodMk_nhds
    (hr.mul ((hU.const_mul (Complex.exp (-1)*Complex.cosh 1)).sub hS))
  simp only [mul_zero,sub_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  have hd := g.movingD_pos (m.pos_of_cutoff hx)
  obtain ⟨he,hp⟩ := m.matching_modulations hx
  unfold outgoingMatchedFrame
  rw [regularFrame_moving_modulation hd _ _ _ _ he]
  · rfl
  · simpa only [LogGeometry.movingR,Complex.ofReal_div,Complex.ofReal_one] using hp

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem moving_innerFrame_limit (v : State) :
    Tendsto (fun x => g.innerFrame c v ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x))
      atTop (𝓝 (g.asymptoticData c v)) := by
  obtain ⟨C,hC,h⟩ := g.actual_singular_frame_matching c
  have hlim : Tendsto (fun x => C*‖v‖/g.generator.distance x) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n)).const_mul (C*‖v‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [(real_distance_atTop g.hk n).eventually (eventually_ge_atTop (4:ℝ))] with x hx
  exact h v _ hx

theorem centerA_frameDet (j : ℤ) (x : ℝ) (hx : 0<x) :
    g.centerA c (deck j (g.movingZ x)) =
      frameDet (regularFrame ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)
        (g.rightProper c (deck j (g.movingZ x)) (g.generator.distance x))
        (g.rightMom c (deck j (g.movingZ x)) (g.generator.distance x)))
      (g.innerFrame c (0,1) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)) := by
  rw [g.centerA_transfer c _ (g.generator.distance x),g.energy_moving_sheet hx j]
  unfold frameDet innerFrame
  rw [regularFrame_preserves_det]
  simp [oddMom,oddBasis,mul_comm]

theorem centerB_frameDet (j : ℤ) (x : ℝ) (hx : 0<x) :
    g.centerB c (deck j (g.movingZ x)) =
      frameDet (g.innerFrame c (1,0) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x))
      (regularFrame ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)
        (g.rightProper c (deck j (g.movingZ x)) (g.generator.distance x))
        (g.rightMom c (deck j (g.movingZ x)) (g.generator.distance x))) := by
  rw [g.centerB_transfer c _ (g.generator.distance x),g.energy_moving_sheet hx j]
  unfold frameDet innerFrame
  rw [regularFrame_preserves_det]
  rfl

theorem asymptoticData_odd_slope (j : ℤ) :
    (g.asymptoticData c (0,1)).2=g.zeroA c := by
  let m := Classical.choice (movingFamily_exists g c j)
  have hF := m.outgoingMatchedFrame_limit
  have hP := g.moving_innerFrame_limit c (0,1)
  have h : Tendsto (fun x => (m.outgoingMatchedFrame x).1*
      (g.innerFrame c (0,1) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)).2-
      (m.outgoingMatchedFrame x).2*(g.innerFrame c (0,1) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)).1)
      atTop (𝓝 ((1:ℂ)*(g.asymptoticData c (0,1)).2-0*(g.asymptoticData c (0,1)).1)) :=
    (((continuous_fst.tendsto ((1:ℂ),0)).comp hF).mul ((continuous_snd.tendsto (g.asymptoticData c (0,1))).comp hP)).sub
      (((continuous_snd.tendsto ((1:ℂ),0)).comp hF).mul ((continuous_fst.tendsto (g.asymptoticData c (0,1))).comp hP))
  simp only [one_mul,zero_mul,sub_zero] at h
  have hh : Tendsto (fun x => g.centerA c (deck j (g.movingZ x))) atTop
      (𝓝 (g.asymptoticData c (0,1)).2) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (g.centerA_frameDet c j x hx).symm
  exact tendsto_nhds_unique hh ((g.Aat_limit c j).comp (g.moving_radius_tendsto))

theorem asymptoticData_even_slope (j : ℤ) :
    (g.asymptoticData c (1,0)).2= -g.zeroB c := by
  let m := Classical.choice (movingFamily_exists g c j)
  have hF := m.outgoingMatchedFrame_limit
  have hP := g.moving_innerFrame_limit c (1,0)
  have h : Tendsto (fun x => (g.innerFrame c (1,0) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)).1*
      (m.outgoingMatchedFrame x).2-(g.innerFrame c (1,0) ((1/g.generator.distance x:ℝ):ℂ) (g.generator.distance x)).2*
      (m.outgoingMatchedFrame x).1) atTop
      (𝓝 ((g.asymptoticData c (1,0)).1*(0:ℂ)-(g.asymptoticData c (1,0)).2*1)) :=
    (((continuous_fst.tendsto (g.asymptoticData c (1,0))).comp hP).mul ((continuous_snd.tendsto ((1:ℂ),0)).comp hF)).sub
      (((continuous_snd.tendsto (g.asymptoticData c (1,0))).comp hP).mul ((continuous_fst.tendsto ((1:ℂ),0)).comp hF))
  simp only [mul_zero,mul_one,zero_sub] at h
  have hh : Tendsto (fun x => g.centerB c (deck j (g.movingZ x))) atTop
      (𝓝 (-(g.asymptoticData c (1,0)).2)) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (g.centerB_frameDet c j x hx).symm
  have he := tendsto_nhds_unique hh ((g.Bat_limit c j).comp (g.moving_radius_tendsto))
  exact neg_eq_iff_eq_neg.mp he

theorem asymptoticData_center_identity :
    (g.asymptoticData c (1,0)).1*g.zeroA c+
      (g.asymptoticData c (0,1)).1*g.zeroB c=1 := by
  have h := g.asymptoticDataDet_one c
  unfold frameDet at h
  rw [g.asymptoticData_even_slope c 0,g.asymptoticData_odd_slope c 0] at h
  linear_combination h

end LogGeometry
end M15.Normalized.ComplexGeometry
