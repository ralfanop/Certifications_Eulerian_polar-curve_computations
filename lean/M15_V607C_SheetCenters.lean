import M15_V607C_UniformTransport

noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex M15.Threshold
open scoped Topology Interval
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Jost522.Fredholm

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

theorem matching_modulations {x : ℝ} (hx : m.cutoff < x) :
    m.S x 0 = Complex.exp 1*g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x) ∧
    m.U x 0 = Complex.exp 1*(g.rightMom c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)+
      g.movingR x*g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x))/g.movingR x := by
  have hd : (g.generator.distance x:ℂ) ≠ 0 := by exact_mod_cast (g.movingD_pos (m.pos_of_cutoff hx)).ne'
  have he : g.movingR x*(g.generator.distance x:ℂ)=1 := by
    unfold LogGeometry.movingR
    exact div_mul_cancel₀ _ hd
  simp only [S,U,modulation,modMomentum,distState,posState,momState,continuedDistance_real,
    show shifted 0 x=(x:ℂ) by simp [shifted],m.extState_global hx,he,
    LogGeometry.rightProper,LogGeometry.rightMom,g.generator.U_distance]
  change Complex.exp (g.movingR x*(g.generator.distance x:ℂ))*_ = _ ∧ Complex.exp (g.movingR x*(g.generator.distance x:ℂ))*_/_ = _
  rw [he]
  exact ⟨rfl,rfl⟩

include m in
theorem matching_modulated_pair_bound {i : ℤ} (mi : MovingFamily g c i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
      ‖g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)-
        g.rightProper c (LogGeometry.deck i (g.movingZ x)) (g.generator.distance x)‖ +
      g.generator.distance x * ‖g.rightMom c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)-
        g.rightMom c (LogGeometry.deck i (g.movingZ x)) (g.generator.distance x)‖ ≤ C/g.generator.distance x^2 := by
  obtain ⟨R,C,hR,hC,h⟩ := m.connector_uniform_small
  obtain ⟨Ri,Ci,hRi,hCi,hi⟩ := mi.connector_uniform_small
  refine ⟨3*(C+Ci),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop m.cutoff,eventually_gt_atTop mi.cutoff,
    eventually_ge_atTop R,eventually_ge_atTop Ri] with x hx hxi hxR hxRi
  let d := g.generator.distance x
  let r := g.movingR x
  let f := g.rightProper c (LogGeometry.deck j (g.movingZ x)) d-g.rightProper c (LogGeometry.deck i (g.movingZ x)) d
  let p := g.rightMom c (LogGeometry.deck j (g.movingZ x)) d-g.rightMom c (LogGeometry.deck i (g.movingZ x)) d
  have hd : 0 < d := g.movingD_pos (m.pos_of_cutoff hx)
  have hr : r ≠ 0 := g.movingR_ne (m.pos_of_cutoff hx)
  have hrnorm : ‖r‖=1/d := by simp [r,LogGeometry.movingR,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,d]
  have hM := m.matching_modulations hx
  have hI := mi.matching_modulations hxi
  have hm := h x hxR 0 left_mem_uIcc
  have hmi := hi x hxRi 0 left_mem_uIcc
  have hS : ‖m.S x 0-mi.S x 0‖ ≤ (C+Ci)/d^2 := by
    rw [show m.S x 0-mi.S x 0=(m.S x 0-1)-(mi.S x 0-1) by ring]
    calc
      _ ≤ ‖m.S x 0-1‖+‖mi.S x 0-1‖ := norm_sub_le _ _
      _ ≤ C/d^2+Ci/d^2 := add_le_add ((norm_fst_le _).trans hm) ((norm_fst_le _).trans hmi)
      _ = _ := by ring
  have hU : ‖m.U x 0-mi.U x 0‖ ≤ (C+Ci)/d^2 := by
    calc
      _ ≤ ‖m.U x 0‖+‖mi.U x 0‖ := norm_sub_le _ _
      _ ≤ C/d^2+Ci/d^2 := add_le_add ((norm_snd_le _).trans hm) ((norm_snd_le _).trans hmi)
      _ = _ := by ring
  have he : ‖Complex.exp (1:ℂ)‖ ≥ 1 := by rw [Complex.norm_exp]; simp
  have hS' : m.S x 0-mi.S x 0=Complex.exp 1*f := by rw [hM.1,hI.1]; dsimp [f,d]; ring
  have hU' : m.U x 0-mi.U x 0=Complex.exp 1*(p+r*f)/r := by rw [hM.2,hI.2]; dsimp [p,r,f,d]; ring
  rw [hS',norm_mul] at hS
  rw [hU',norm_div,norm_mul,hrnorm] at hU
  have hf : ‖f‖ ≤ (C+Ci)/d^2 := (le_mul_of_one_le_left (norm_nonneg _) he).trans hS
  have hpf : d*‖p+r*f‖ ≤ (C+Ci)/d^2 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 1/d)).mp hU
    have h' : ‖p+r*f‖ ≤ ((C+Ci)/d^2)*(1/d) := (le_mul_of_one_le_left (norm_nonneg _) he).trans hh
    calc
      _ ≤ d*(((C+Ci)/d^2)*(1/d)) := mul_le_mul_of_nonneg_left h' hd.le
      _ = _ := by field_simp; ring
  have hpp : ‖p‖ ≤ ‖p+r*f‖+‖r‖*‖f‖ := by
    simpa only [add_sub_cancel_right,norm_mul] using norm_sub_le (p+r*f) (r*f)
  rw [hrnorm] at hpp
  have hP := mul_le_mul_of_nonneg_left hpp hd.le
  rw [mul_add,show d*(1/d*‖f‖)=‖f‖ by field_simp] at hP
  change ‖f‖+d*‖p‖ ≤ _
  calc
    _ ≤ ‖f‖+(d*‖p+r*f‖+‖f‖) := add_le_add_left hP _
    _ ≤ (C+Ci)/d^2+((C+Ci)/d^2+(C+Ci)/d^2) := add_le_add hf (add_le_add hpf hf)
    _ = _ := by ring

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem sheet_center_pair_bound (i j : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    ‖(g.centerA c (deck j (thresholdChart r))-g.centerA c (deck i (thresholdChart r)),
      g.centerB c (deck j (thresholdChart r))-g.centerB c (deck i (thresholdChart r)))‖ ≤ C*r^2 := by
  let m := Classical.choice (movingFamily_exists g c j)
  let mi := Classical.choice (movingFamily_exists g c i)
  obtain ⟨D,hD,hb⟩ := m.matching_modulated_pair_bound mi
  obtain ⟨C,hC,hV⟩ := g.actual_tail_upper c
  let E := Real.exp (C*(Real.cosh 1)^2)*Real.cosh 1*D
  refine ⟨E,by dsimp [E]; positivity,?_⟩
  have h : ∀ᶠ x in atTop,
      ‖(g.centerA c (deck j (g.movingZ x))-g.centerA c (deck i (g.movingZ x)),
        g.centerB c (deck j (g.movingZ x))-g.centerB c (deck i (g.movingZ x)))‖ ≤ E/g.generator.distance x^2 := by
    filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with x hx hx1
    let d := g.generator.distance x
    let f := fun t => g.rightProper c (deck j (g.movingZ x)) t-g.rightProper c (deck i (g.movingZ x)) t
    let p := fun t => g.rightMom c (deck j (g.movingZ x)) t-g.rightMom c (deck i (g.movingZ x)) t
    let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c
    have hd : 1 ≤ d := hx1.trans (g.generator.distance_ge (by linarith))
    have hf (t : ℝ) : HasDerivAt f (p t) t := (g.rightProper_deriv c _ t).sub (g.rightProper_deriv c _ t)
    have hp (t : ℝ) : HasDerivAt p ((V t+((1/d:ℝ):ℂ)^2)*f t) t := by
      have h := (g.rightMom_deriv c (deck j (g.movingZ x)) t).sub (g.rightMom_deriv c (deck i (g.movingZ x)) t)
      convert h using 1
      simp only [coeff,g.movingQ_exp (show 0 < x by linarith),g.movingQ_sq,sub_neg_eq_add]
      unfold f V movingR d
      push_cast
      ring
    have hu := uniform_free_transport (show 0 < d by linarith) hC
      (fun t ht => by simpa [V,abs_of_nonneg ht] using hV t) hf hp
    change ‖(f 0,p 0)‖ ≤ _
    calc
      _ ≤ Real.exp (C*(Real.cosh 1)^2)*‖freeFrame (1/d) d (f d) (p d)‖ := hu
      _ ≤ Real.exp (C*(Real.cosh 1)^2)*(Real.cosh 1*(‖f d‖+d*‖p d‖)) :=
        mul_le_mul_of_nonneg_left (freeFrame_matching_bound hd _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (C*(Real.cosh 1)^2)*(Real.cosh 1*(D/d^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (Real.cosh_pos _).le) (Real.exp_pos _).le
      _ = _ := by dsimp [E,d]; ring
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have h' := (hU.comp tendsto_inv_nhdsGT_zero).eventually h
  filter_upwards [h',self_mem_nhdsWithin] with r hr hr0
  simpa only [Function.comp_def,g.generator.distance_U,movingZ,one_div,inv_inv,inv_pow,div_inv_eq_mul,one_mul] using hr

end LogGeometry
end M15.Normalized.ComplexGeometry
