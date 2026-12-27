import M15_V607T_ScaledSpatialAudit

/-! The first nonzero spatial sector of the second central coordinate.
The rank-one leading term vanishes in this coordinate. Retaining the
cosh*sinh term improves its remainder by one full radial order. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Threshold
open M15.CentralODE

def transverseSpatialKernel (w : ℂ) : ℂ := regularC w 1 * regularS w 1

theorem transverseSpatialKernel_entire : Differentiable ℂ transverseSpatialKernel :=
  (regularC_entire 1).mul (regularS_entire 1)

def transverseSpatialCoefficient (m : ℕ) : ℂ := fixedTaylor transverseSpatialKernel m

theorem transverseSpatialCoefficient_odd {m : ℕ} (hm : Odd m) :
    transverseSpatialCoefficient m=0 :=
  fixedTaylor_even_odd transverseSpatialKernel_entire
    (fun w => by simp [transverseSpatialKernel,regularC_neg,regularS_neg]) hm

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def transverseVelocity (v : State) (t : ℝ) (w : ℂ) : ℂ :=
  ((t:ℂ)*g.spatialPotential c t*(g.asymptoticData c v).2)*transverseSpatialKernel (w*(t:ℂ))

theorem transverseVelocity_entire (v : State) (t : ℝ) : Differentiable ℂ (g.transverseVelocity c v t) :=
  (differentiable_const _).mul (transverseSpatialKernel_entire.comp (differentiable_id.mul (differentiable_const _)))

theorem transverseVelocity_error (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : ℂ) (t : ℝ), 4≤t → ‖w‖*t≤1 →
      ‖(g.innerVelocity c v w t).2-g.transverseVelocity c v t w‖≤C/t^4 := by
  obtain ⟨H,hH,hR⟩ := regular_compact_bounds 1
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  obtain ⟨D,hD,hmatch⟩ := g.scaled_inner_matching c 1 le_rfl
  let P := g.asymptoticData c v
  let A := 2*H^2*M*(D*‖v‖)+H^2*M*‖P‖
  refine ⟨A,by dsimp [A]; positivity,fun w t ht hwt => ?_⟩
  have ht0 : 0<t := by linarith
  have ht1 : 1≤t := by linarith
  obtain ⟨hc,hs⟩ := hR w t ht0.le hwt
  let V := g.spatialPotential c t
  let z := g.innerFrame c v w t-P
  have hv : ‖V‖≤M/(1+t)^4 := by simpa [V,spatialPotential,abs_of_nonneg ht0.le] using hV t
  have hv' : ‖V‖≤M/t^4 := hv.trans (div_le_div_of_nonneg_left hM (by positivity)
    (pow_le_pow_left₀ ht0.le (by linarith) 4))
  have hz : ‖z‖≤D*‖v‖/t := hmatch v w t (by linarith) hwt
  have hcp : ‖regularC w t‖≤H*t := hc.trans (by simpa using mul_le_mul_of_nonneg_left ht1 (show 0≤H by linarith))
  have hf : ‖regularC w t*z.1+regularS w t*z.2‖≤2*H*t*(D*‖v‖/t) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hz1 := (norm_fst_le z).trans hz
    have hz2 := (norm_snd_le z).trans hz
    exact (add_le_add (mul_le_mul hcp hz1 (norm_nonneg _) (by positivity))
      (mul_le_mul hs hz2 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hdiff : ‖regularC w t*V*(regularC w t*z.1+regularS w t*z.2)‖≤2*H^2*M*(D*‖v‖)/t^4 := by
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hc hv' (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [ht0.ne'] <;> ring)
  have hlead : ‖regularC w t*V*regularC w t*P.1‖≤H^2*M*‖P‖/t^4 := by
    rw [norm_mul,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul (mul_le_mul hc hv' (norm_nonneg _) (by positivity)) hc (norm_nonneg _) (by positivity))
      (norm_fst_le P) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have he : (g.innerVelocity c v w t).2-g.transverseVelocity c v t w =
      regularC w t*V*(regularC w t*z.1+regularS w t*z.2)+regularC w t*V*regularC w t*P.1 := by
    rw [g.innerVelocity_eq_frameRhs]
    change regularC w t*V*(regularC w t*(g.innerFrame c v w t).1+regularS w t*(g.innerFrame c v w t).2)-
      ((t:ℂ)*V*P.2)*(regularC (w*(t:ℂ)) 1*regularS (w*(t:ℂ)) 1)=_
    change _=regularC w t*V*(regularC w t*((g.innerFrame c v w t).1-P.1)+regularS w t*((g.innerFrame c v w t).2-P.2))+_
    rw [regularC_scaled w t, regularS_scaled w t]
    ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hdiff hlead).trans_eq (by dsimp [A]; ring))

theorem transverseVelocity_coefficient (v : State) {t : ℝ} (ht : 0<t) (m : ℕ) :
    fixedTaylor (g.transverseVelocity c v t) m=
      (t:ℂ)^(m+1)*g.spatialPotential c t*(g.asymptoticData c v).2*transverseSpatialCoefficient m := by
  let a := (t:ℂ)*g.spatialPotential c t*(g.asymptoticData c v).2
  let L : ℂ→L[ℂ] ℂ := a • ContinuousLinearMap.id ℂ ℂ
  have hF : Differentiable ℂ (fun w => transverseSpatialKernel (w*(t:ℂ))) :=
    transverseSpatialKernel_entire.comp (differentiable_id.mul (differentiable_const _))
  have h := fixedTaylor_clm L hF m
  change fixedTaylor (g.transverseVelocity c v t) m=L (fixedTaylor (fun w => transverseSpatialKernel (w*(t:ℂ))) m) at h
  rw [h,fixedTaylor_scale_real transverseSpatialKernel_entire ht,transverseSpatialCoefficient]
  change a*((t:ℂ)^m*fixedTaylor transverseSpatialKernel m)=_
  dsimp [a]
  rw [pow_succ]
  ring

theorem transverseVelocity_coefficient_error (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ (t : ℝ), 4≤t → ∀ m : ℕ,
      ‖(g.velocityCoefficient c v t m).2-
        (t:ℂ)^(m+1)*g.spatialPotential c t*(g.asymptoticData c v).2*transverseSpatialCoefficient m‖≤C/t^4*t^m := by
  obtain ⟨C,hC,h⟩ := g.transverseVelocity_error c v
  refine ⟨C,hC,fun t ht m => ?_⟩
  have ht0 : 0<t := by linarith
  let F := fun w => (g.innerVelocity c v w t).2-g.transverseVelocity c v t w
  have hF : Differentiable ℂ F := ((g.innerVelocity_entire c v t).snd).sub (g.transverseVelocity_entire c v t)
  have hb (w : ℂ) (hw : ‖w‖=1/t) : ‖F w‖≤C/t^4 := by
    apply h w t ht
    rw [hw]
    field_simp
  have H := fixedTaylor_bound hF (show 0<1/t by positivity) hb m
  have hproj := fixedTaylor_clm sndL (g.innerVelocity_entire c v t) m
  change fixedTaylor (fun w => (g.innerVelocity c v w t).2) m=(g.velocityCoefficient c v t m).2 at hproj
  unfold F at H
  rw [fixedTaylor_sub ((g.innerVelocity_entire c v t).snd) (g.transverseVelocity_entire c v t),
    g.transverseVelocity_coefficient c v ht0,hproj] at H
  simpa only [one_div,inv_inv] using H

end M15.Normalized.ComplexGeometry.LogGeometry
