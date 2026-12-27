import M15_V607L_SpatialFiniteParts
import M15_V607L_FinitePartSeed

/-! Canonical global central coefficients, determined by a single Volterra
recurrence at the physical center, without choosing a frequency, sheet,
matching radius, or Taylor truncation. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fixedTaylor_constant_positive (v : E) {m : ℕ} (hm : 0<m) :
    fixedTaylor (fun _ : ℂ => v) m=0 := by
  have h := (differentiable_const (c:=v) : Differentiable ℂ (fun _ : ℂ => v)).hasFPowerSeriesOnBall
    0 (R:=(1:NNReal)) (by norm_num)
  have h' : HasFPowerSeriesAt (fun _ : ℂ => v) (constFormalMultilinearSeries ℂ ℂ v) 0 :=
    hasFPowerSeriesAt_const
  have he := h.hasFPowerSeriesAt.eq_formalMultilinearSeries h'
  unfold fixedTaylor
  simp only [NNReal.coe_one] at he
  rw [he,constFormalMultilinearSeries_apply hm.ne']
  rfl

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem energyCoordinates_origin (v : State) (w : ℂ) :
    g.energyCoordinates c v w 0=v := by
  simp [energyCoordinates,zeroEven,zeroOdd,evenBasis,evenMom,oddBasis,oddMom,
    g.basis_zero,g.basisMom_zero,frameCoordinates,frameDet]

theorem centralCoefficient_origin (v : State) (m : ℕ) :
    g.energyCoordinateCoefficient c v 0 (m+1)=0 := by
  unfold energyCoordinateCoefficient
  simp only [g.energyCoordinates_origin]
  exact fixedTaylor_constant_positive v (by omega)

theorem zeroKernel_continuous_comp {f : ℝ→State} (hf : Continuous f) :
    Continuous (fun t => g.zeroKernel c t (f t)) := by
  have ha : Continuous (fun t => (g.zeroEven c t).1) :=
    continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (1,0) 0 t).continuousAt)
  have hb : Continuous (fun t => (g.zeroOdd c t).1) :=
    continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (0,1) 0 t).continuousAt)
  exact triangularKernel_joint_cont _ _ ha hb _ hf

theorem zeroKernel_continuousOn_comp {s : Set ℝ} {f : ℝ→State} (hf : ContinuousOn f s) :
    ContinuousOn (fun t => g.zeroKernel c t (f t)) s := by
  have ha : ContinuousOn (fun t => (g.zeroEven c t).1) s :=
    (show Continuous (g.basis c (1,0) 0) from
      continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (1,0) 0 t).continuousAt)).continuousOn
  have hb : ContinuousOn (fun t => (g.zeroOdd c t).1) s :=
    (show Continuous (g.basis c (0,1) 0) from
      continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (0,1) 0 t).continuousAt)).continuousOn
  simp_rw [zeroKernel,triangularKernel_apply]
  exact (hb.neg.mul ((ha.mul hf.fst).add (hb.mul hf.snd))).prodMk
    (ha.mul ((ha.mul hf.fst).add (hb.mul hf.snd)))

/-- Uniform estimate on the unit frequency circle at small central distances.
It supplies the continuity at the origin needed by the exact integral recursion. -/
theorem energyCoordinates_origin_bound (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ w : ℂ, ‖w‖=1 → ∀ t∈Icc (0:ℝ) 1,
      ‖g.energyCoordinates c v w t-v‖≤C*t := by
  obtain ⟨C,hC,h⟩ := g.basis_position_uniform c
  refine ⟨4*C^2*‖v‖,by positivity,fun w hw t ht => ?_⟩
  have H (u : ℝ) (hu : u∈Icc (0:ℝ) t) :
      ‖w^2 • g.zeroKernel c u (g.energyCoordinates c v w u)‖≤4*C^2*‖v‖ := by
    have huw : ‖w‖*u≤1 := by rw [hw,one_mul]; exact hu.2.trans ht.2
    have ha : ‖(g.zeroEven c u).1‖≤C*(1+u) := by
      simpa [zeroEven,evenBasis,Prod.norm_def] using h (1,0) 0 u hu.1 (by simp)
    have hb : ‖(g.zeroOdd c u).1‖≤C*(1+u) := by
      simpa [zeroOdd,oddBasis,Prod.norm_def] using h (0,1) 0 u hu.1 (by simp)
    have hf := h v w u hu.1 huw
    have hrec := congrArg Prod.fst (g.energyCoordinates_recover c v w u)
    change (g.energyCoordinates c v w u).1*(g.zeroEven c u).1+
      (g.energyCoordinates c v w u).2*(g.zeroOdd c u).1=g.basis c v (-w^2) u at hrec
    have hh : (g.zeroEven c u).1*(g.energyCoordinates c v w u).1+
      (g.zeroOdd c u).1*(g.energyCoordinates c v w u).2=g.basis c v (-w^2) u := by
        simpa [mul_comm] using hrec
    rw [zeroKernel,triangularKernel_apply,hh,norm_smul,norm_pow,hw,one_pow,one_mul,
      Prod.norm_def,norm_mul,norm_mul,norm_neg,← max_mul_of_nonneg _ _ (norm_nonneg _)]
    have hu0 : 0≤u := hu.1
    refine (mul_le_mul (max_le hb ha) hf (norm_nonneg _) (by positivity)).trans ?_
    have hu1 : 1+u≤2 := by linarith [hu.2.trans ht.2]
    calc
      _ ≤ (C*2)*(C*‖v‖*2) := by gcongr
      _ = _ := by ring
  have Q := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => g.energyCoordinates c v w u)
    (fun u _ => (g.energyCoordinates_deriv c v w u).hasDerivWithinAt)
    H (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa only [g.energyCoordinates_origin,sub_zero,Real.norm_of_nonneg ht.1] using Q

theorem centralCoefficient_origin_bound (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ m : ℕ, ∀ t∈Icc (0:ℝ) 1,
      ‖g.energyCoordinateCoefficient c v t m-g.energyCoordinateCoefficient c v 0 m‖≤C*t := by
  obtain ⟨C,hC,h⟩ := g.energyCoordinates_origin_bound c v
  refine ⟨C,hC,fun m t ht => ?_⟩
  have hF := (g.energyCoordinates_entire c v t).sub (g.energyCoordinates_entire c v 0)
  have H := fixedTaylor_bound hF (R:=1) (A:=C*t) (by norm_num)
    (fun w hw => by rw [g.energyCoordinates_origin]; exact h w hw t ht) (2*m)
  rw [fixedTaylor_sub (g.energyCoordinates_entire c v t) (g.energyCoordinates_entire c v 0)] at H
  simpa only [energyCoordinateCoefficient,inv_one,one_pow,mul_one] using H

theorem centralCoefficient_continuousOn (v : State) (m : ℕ) :
    ContinuousOn (fun t => g.energyCoordinateCoefficient c v t m) (Ici 0) := by
  obtain ⟨C,hC,h⟩ := g.centralCoefficient_origin_bound c v
  intro t ht
  change 0≤t at ht
  rcases eq_or_lt_of_le ht with hzero|hpos
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε/(C+1)),lt_min zero_lt_one (by positivity),fun y hy hdist => ?_⟩
    have hy0 : 0≤y := hy
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy0] at hdist
    have hy1 := hdist.trans_le (min_le_left _ _)
    have hyε := hdist.trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    refine (h m y ⟨hy0,hy1.le⟩).trans_lt ?_
    have H := (lt_div_iff₀ (by positivity : 0<C+1)).mp hyε
    nlinarith
  · cases m with
    | zero =>
      simp only [g.energyCoordinateCoefficient_zero]
      exact continuousWithinAt_const
    | succ m => exact (g.energyCoordinate_coefficient_deriv c v m hpos).continuousAt.continuousWithinAt

def centralCoefficient (v : State) : ℕ→ℝ→State
  | 0 => fun _ => v
  | m+1 => fun t => ∫ s in (0:ℝ)..t,g.zeroKernel c s (centralCoefficient v m s)

theorem centralCoefficient_cont (v : State) (m : ℕ) :
    Continuous (g.centralCoefficient c v m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact intervalIntegral.continuous_primitive
      (fun a b => (g.zeroKernel_continuous_comp c ih).intervalIntegrable a b) _

theorem centralCoefficient_exact (v : State) (m : ℕ) (t : ℝ) (ht : 0≤t) :
    g.centralCoefficient c v m t=g.energyCoordinateCoefficient c v t m := by
  induction m generalizing t with
  | zero => simp [centralCoefficient,g.energyCoordinateCoefficient_zero]
  | succ m ih =>
    let f := fun u => g.energyCoordinateCoefficient c v u (m+1)
    let D := fun u => g.zeroKernel c u (g.energyCoordinateCoefficient c v u m)
    have hc : ContinuousOn f (Icc 0 t) :=
      (g.centralCoefficient_continuousOn c v (m+1)).mono (fun _ hx => hx.1)
    have hD : ContinuousOn D (Icc 0 t) :=
      (g.zeroKernel_continuousOn_comp c (g.centralCoefficient_continuousOn c v m)).mono
        (fun _ hx => hx.1)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
      (fun u hu => g.energyCoordinate_coefficient_deriv c v m hu.1)
      (hD.intervalIntegrable_of_Icc ht)
    change (∫ s in (0:ℝ)..t,D s)=f t-f 0 at H
    have h0 : f 0=0 := g.centralCoefficient_origin c v m
    rw [h0,sub_zero] at H
    change (∫ s in (0:ℝ)..t,g.zeroKernel c s (g.centralCoefficient c v m s))=f t
    rw [← H]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change g.zeroKernel c s (g.centralCoefficient c v m s)=g.zeroKernel c s (g.energyCoordinateCoefficient c v s m)
    rw [ih s hs.1]

theorem centralCoefficient_hasSum (v : State) (w : ℂ) (t : ℝ) (ht : 0≤t) :
    HasSum (fun m => w^(2*m) • g.centralCoefficient c v m t) (g.energyCoordinates c v w t) := by
  have H := (fixedTaylor_hasSum (g.energyCoordinates_entire c v t) w).tendsto_sum_nat
  have H' := H.comp (tendsto_atTop_mono (fun N : ℕ => show N≤2*N by omega) tendsto_id)
  have h : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
      w^(2*m) • g.centralCoefficient c v m t) atTop (𝓝 (g.energyCoordinates c v w t)) := by
    simpa only [Function.comp_def,g.energyCoordinate_even_sum,g.centralCoefficient_exact c v _ t ht] using H'
  have hs := (fixedTaylor_hasSum (g.energyCoordinates_entire c v t) w).summable.comp_injective
    (i:=fun m : ℕ => 2*m) (fun a b hab => by change 2*a=2*b at hab; omega)
  have hs' : Summable (fun m => w^(2*m) • g.centralCoefficient c v m t) := by
    simpa only [Function.comp_def,g.centralCoefficient_exact c v _ t ht,energyCoordinateCoefficient] using hs
  have he := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat h
  exact he ▸ hs'.hasSum

end M15.Normalized.ComplexGeometry.LogGeometry
