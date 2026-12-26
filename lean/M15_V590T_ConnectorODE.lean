import M15_V590T_RaySeed
import M15_V590T_MovingMatch

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Threshold

theorem shifted_vertical_deriv (x y : ℝ) :
    HasDerivAt (fun t : ℝ => shifted t x) I y := by
  unfold shifted
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const I).const_add (x:ℂ)

theorem abs_le_of_uIcc_zero {y t : ℝ} (ht : t ∈ [[(0:ℝ),y]]) : |t| ≤ |y| := by
  rw [uIcc] at ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg y)) (neg_abs_le y)).trans ht.1,
    ht.2.trans (max_le (abs_nonneg y) (le_abs_self y))⟩

theorem reverse_parameter_mem (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    y*(1-t) ∈ [[(0:ℝ),y]] := by
  rw [uIcc]
  by_cases hy : 0 ≤ y
  · rw [min_eq_left hy,max_eq_right hy]
    exact ⟨mul_nonneg hy (by linarith [ht.2]),by nlinarith [mul_nonneg hy ht.1]⟩
  · have hy' := le_of_not_ge hy
    rw [min_eq_right hy',max_eq_left hy']
    exact ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr hy') ht.1],
      mul_nonpos_of_nonpos_of_nonneg hy' (by linarith [ht.2])⟩

theorem reverse_parameter_surj (y : ℝ) {v : ℝ} (hv : v ∈ [[(0:ℝ),y]]) :
    ∃ t ∈ Icc (0:ℝ) 1, y*(1-t)=v := by
  by_cases hy : y=0
  · subst y
    have hv' : v=0 := by simpa using hv
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [hv']⟩
  refine ⟨1-v/y,?_,?_⟩
  · rw [uIcc] at hv
    by_cases hy' : 0 < y
    · rw [min_eq_left hy'.le,max_eq_right hy'.le] at hv
      exact ⟨sub_nonneg.mpr ((div_le_one hy').mpr hv.2),by linarith [div_nonneg hv.1 hy'.le]⟩
    · have hn : y < 0 := lt_of_le_of_ne (le_of_not_gt hy') hy
      rw [min_eq_right hn.le,max_eq_left hn.le] at hv
      exact ⟨sub_nonneg.mpr ((div_le_one_of_neg hn).mpr hv.1),by linarith [div_nonneg_of_nonpos hv.2 hn.le]⟩
  · field_simp [hy]

/-- General first-order modulated system, backwards from a vertical
endpoint at any signed height. -/
theorem reverse_connector_bound (S T A B : ℝ → ℂ) (y δ M : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hS : ∀ v ∈ [[(0:ℝ),y]], HasDerivAt S (A v*T v) v)
    (hT : ∀ v ∈ [[(0:ℝ),y]], HasDerivAt T (2*A v*T v+B v*S v) v)
    (hA : ∀ v ∈ [[(0:ℝ),y]], |y| *‖A v‖ ≤ M)
    (hB : ∀ v ∈ [[(0:ℝ),y]], |y| *‖B v‖ ≤ δ)
    (hin : ‖(S y-1,T y)‖ ≤ δ) :
    ∀ v ∈ [[(0:ℝ),y]], ‖(S v-1,T v)‖ ≤ 2*δ*Real.exp (2*M+1) := by
  let p := fun t : ℝ => y*(1-t)
  let S' := S ∘ p
  let T' := T ∘ p
  let A' := fun t => -(y:ℂ)*A (p t)
  let B' := fun t => -(y:ℂ)*B (p t)
  have dp (t : ℝ) : HasDerivAt p (-y) t := by
    simpa [p] using ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul y
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt S' (A' t*T' t) t := by
    convert (hS (p t) (reverse_parameter_mem y ht)).scomp t (dp t) using 1
    simp [S',T',A',p,Complex.real_smul]
    ring
  have htp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt T' (2*A' t*T' t+B' t*S' t) t := by
    convert (hT (p t) (reverse_parameter_mem y ht)).scomp t (dp t) using 1
    simp [S',T',A',B',p,Complex.real_smul]
    ring
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A' t‖ ≤ M := by
    simpa [A',norm_mul,Real.norm_eq_abs] using hA (p t) (reverse_parameter_mem y ht)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖B' t‖ ≤ δ := by
    simpa [B',norm_mul,Real.norm_eq_abs] using hB (p t) (reverse_parameter_mem y ht)
  have h0 : ‖(S' 0-1,T' 0)‖ ≤ δ := by simpa [S',T',p] using hin
  intro v hv
  obtain ⟨t,ht,he⟩ := reverse_parameter_surj y hv
  have hh := modulated_connector_norm_bound S' T' A' B' δ M hδ hδ1 hM hs htp ha hb h0 t ht
  simpa [S',T',p,he] using hh

theorem modulation_deriv {r : ℂ} {D F G J : ℝ → ℂ} {t : ℝ}
    (hd : HasDerivAt D (J t) t) (hf : HasDerivAt F (J t*G t) t) (hr : r ≠ 0) :
    HasDerivAt (fun s => modulation r (D s) (F s))
      (r*J t*modMomentum r (D t) (F t) (G t)) t := by
  convert ((hd.const_mul r).cexp.mul hf) using 1
  unfold modMomentum
  field_simp [hr]
  <;> ring

theorem modMomentum_deriv {r : ℂ} {D F G J U : ℝ → ℂ} {t : ℝ}
    (hd : HasDerivAt D (J t) t) (hf : HasDerivAt F (J t*G t) t)
    (hg : HasDerivAt G (J t*(U t+r^2)*F t) t) (hr : r ≠ 0) :
    HasDerivAt (fun s => modMomentum r (D s) (F s) (G s))
      (2*(r*J t)*modMomentum r (D t) (F t) (G t)+
        (J t*U t/r)*modulation r (D t) (F t)) t := by
  convert (((hd.const_mul r).cexp.mul (hg.add (hf.const_mul r))).div_const r) using 1
  unfold modMomentum modulation
  field_simp [hr]
  <;> ring

namespace EndGeometry
variable {k : ℝ} {n : ℕ} {R T : ℝ} (e : EndGeometry k n R T)

theorem vertical_distance_deriv {x v : ℝ} (hx : R < x) (hv : |v| < T) :
    HasDerivAt (continuedDistance k e.hk.le n x) (I*Jplus k n (shifted v x)) v := by
  have hd := (complexDistance_deriv e.hk.le e.Tpos
    (fun z hz => (e.reg z hz).2) (e.shifted_mem hx hv)).scomp v (shifted_vertical_deriv x v)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (show Continuous (fun a : ℝ => |a|) from by fun_prop) continuous_const).mem_nhds hv] with u hu
  exact (complexDistance_vertical e.hk.le e.Rpos e.Tpos
    (fun z hz => (e.reg z hz).2) hx hu).symm

variable {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

theorem vertical_state_deriv {x v : ℝ} (hx : R < x) (hy : |y| < T) (hv : |v| < T) :
    HasDerivAt (fun u : ℝ => e.rayExtension d hx hy (shifted u x))
      (I • farA k n c q (shifted v x) (e.rayExtension d hx hy (shifted v x))) v :=
  (e.rayExtension_deriv d hx hy (e.shifted_mem hx hv)).scomp v (shifted_vertical_deriv x v)

end EndGeometry
end M15.Normalized.ComplexGeometry
