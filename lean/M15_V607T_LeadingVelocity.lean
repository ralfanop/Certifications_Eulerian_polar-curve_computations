import M15_V607T_ScaleCauchy

/-! First positive-energy spatial tail of the actual parity coefficients.
The rescaled velocity is compared with its explicit leading rank-one
term before extracting Cauchy coefficients. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

def leadingSpatialKernel (w : ℂ) : State := ((regularS w 1)^2,0)

theorem leadingSpatialKernel_entire : Differentiable ℂ leadingSpatialKernel :=
  ((regularS_entire 1).pow 2).prodMk (differentiable_const _)

def leadingSpatialCoefficient (m : ℕ) : State := fixedTaylor leadingSpatialKernel m

theorem leadingSpatialCoefficient_odd {m : ℕ} (hm : Odd m) :
    leadingSpatialCoefficient m=0 :=
  fixedTaylor_even_odd leadingSpatialKernel_entire (fun w => by simp [leadingSpatialKernel,regularS_neg]) hm

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def leadingVelocity (v : State) (t : ℝ) (w : ℂ) : State :=
  (-(t:ℂ)^2*g.spatialPotential c t*(g.asymptoticData c v).2) • leadingSpatialKernel (w*(t:ℂ))

theorem leadingVelocity_entire (v : State) (t : ℝ) : Differentiable ℂ (g.leadingVelocity c v t) := by
  unfold leadingVelocity
  exact (differentiable_const _).smul (leadingSpatialKernel_entire.comp (differentiable_id.mul (differentiable_const _)))

theorem innerVelocity_eq_frameRhs (v : State) (t : ℝ) (w : ℂ) :
    g.innerVelocity c v w t=frameRhs w (g.spatialPotential c t) t (g.innerFrame c v w t) :=
  (g.innerFrame_hasDerivAt c v w t).unique (g.innerFrame_rhs c v w t)

theorem leadingVelocity_error (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : ℂ) (t : ℝ), 4≤t → ‖w‖*t≤1 →
      ‖g.innerVelocity c v w t-g.leadingVelocity c v t w‖≤C/t^3 := by
  obtain ⟨H,hH,hR⟩ := regular_compact_bounds 1
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  obtain ⟨D,hD,hmatch⟩ := g.scaled_inner_matching c 1 le_rfl
  let P := g.asymptoticData c v
  let A := M*H^2*(D*‖v‖)+2*M*H^2*‖P‖
  refine ⟨A,by dsimp [A]; positivity,fun w t ht hwt => ?_⟩
  have ht0 : 0<t := by linarith
  have ht1 : 1≤t := by linarith
  obtain ⟨hc,hs⟩ := hR w t ht0.le hwt
  let V := g.spatialPotential c t
  have hv : ‖V‖≤M/(1+t)^4 := by simpa [V,spatialPotential,abs_of_nonneg ht0.le] using hV t
  have hv' : ‖V‖≤M/t^4 := hv.trans (div_le_div_of_nonneg_left hM (by positivity)
    (pow_le_pow_left₀ ht0.le (by linarith) 4))
  have hframe := hmatch v w t (by linarith) hwt
  have hdiff : ‖frameRhs w V t (g.innerFrame c v w t)-frameRhs w V t P‖≤M*H^2*(D*‖v‖)/t^3 := by
    rw [← frameRhs_sub]
    refine (frameRhs_compact_bound ht0.le (by linarith) hM hc hs hv _).trans ?_
    have h1 : M*H^2/(1+t)^2≤M*H^2/t^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht0.le (by linarith) 2)
    have hh := mul_le_mul h1 hframe (norm_nonneg _) (by positivity)
    exact hh.trans_eq (by field_simp [ht0.ne'] <;> ring <;> simp)
  have hlead : ‖frameRhs w V t P-g.leadingVelocity c v t w‖≤2*M*H^2*‖P‖/t^3 := by
    apply norm_prod_le_iff.mpr
    constructor
    · have heq : (frameRhs w V t P-g.leadingVelocity c v t w).1=
          -regularS w t*V*regularC w t*P.1 := by
        change -regularS w t*V*(regularC w t*P.1+regularS w t*P.2)-
          (-(t:ℂ)^2*V*P.2)*(regularS (w*(t:ℂ)) 1)^2=_
        rw [regularS_scaled w t]
        ring
      rw [heq,norm_mul,norm_mul,norm_mul,norm_neg]
      have h := mul_le_mul (mul_le_mul (mul_le_mul hs hv' (norm_nonneg _) (by positivity))
        hc (norm_nonneg _) (by positivity)) (norm_fst_le P) (norm_nonneg _) (by positivity)
      refine h.trans ?_
      have hh : H*t*(M/t^4)*H*‖P‖=M*H^2*‖P‖/t^3 := by field_simp [ht0.ne'] <;> ring
      rw [hh]
      calc
        _ ≤ 2*(M*H^2*‖P‖/t^3) := by linarith [show 0≤M*H^2*‖P‖/t^3 by positivity]
        _ = _ := by ring
    · have heq : (frameRhs w V t P-g.leadingVelocity c v t w).2=
          regularC w t*V*(regularC w t*P.1+regularS w t*P.2) := by
        simp [frameRhs,leadingVelocity,leadingSpatialKernel]
      rw [heq,norm_mul,norm_mul]
      have hf : ‖regularC w t*P.1+regularS w t*P.2‖≤2*H*t*‖P‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        have hcp : ‖regularC w t‖≤H*t := hc.trans (by simpa using mul_le_mul_of_nonneg_left ht1 (show 0≤H by linarith))
        exact (add_le_add (mul_le_mul hcp (norm_fst_le P) (norm_nonneg _) (by positivity))
          (mul_le_mul hs (norm_snd_le P) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have h := mul_le_mul (mul_le_mul hc hv' (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)
      exact h.trans_eq (by field_simp [ht0.ne'] <;> ring)
  rw [g.innerVelocity_eq_frameRhs]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (frameRhs w V t P) _).trans
    ((add_le_add hdiff hlead).trans_eq (by unfold A; ring))

theorem leadingVelocity_coefficient (v : State) {t : ℝ} (ht : 0<t) (m : ℕ) :
    fixedTaylor (g.leadingVelocity c v t) m=
      (-(t:ℂ)^(m+2)*g.spatialPotential c t*(g.asymptoticData c v).2) • leadingSpatialCoefficient m := by
  let a := -(t:ℂ)^2*g.spatialPotential c t*(g.asymptoticData c v).2
  let L : State →L[ℂ] State := a • ContinuousLinearMap.id ℂ State
  have hF : Differentiable ℂ (fun w => leadingSpatialKernel (w*(t:ℂ))) :=
    leadingSpatialKernel_entire.comp (differentiable_id.mul (differentiable_const _))
  have h := fixedTaylor_clm L hF m
  change fixedTaylor (g.leadingVelocity c v t) m=L (fixedTaylor (fun w => leadingSpatialKernel (w*(t:ℂ))) m) at h
  rw [h,fixedTaylor_scale_real leadingSpatialKernel_entire ht,leadingSpatialCoefficient]
  change a • (t:ℂ)^m • fixedTaylor leadingSpatialKernel m=_
  rw [← mul_smul]
  congr 1
  dsimp [a]
  rw [pow_add]
  ring

theorem leadingVelocity_coefficient_error (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ (t : ℝ), 4≤t → ∀ m : ℕ,
      ‖g.velocityCoefficient c v t m-
        (-(t:ℂ)^(m+2)*g.spatialPotential c t*(g.asymptoticData c v).2) • leadingSpatialCoefficient m‖≤C/t^3*t^m := by
  obtain ⟨C,hC,h⟩ := g.leadingVelocity_error c v
  refine ⟨C,hC,fun t ht m => ?_⟩
  have ht0 : 0<t := by linarith
  let F := fun w => g.innerVelocity c v w t-g.leadingVelocity c v t w
  have hF : Differentiable ℂ F := (g.innerVelocity_entire c v t).sub (g.leadingVelocity_entire c v t)
  have hb (w : ℂ) (hw : ‖w‖=1/t) : ‖F w‖≤C/t^3 := by
    apply h w t ht
    rw [hw]
    field_simp
  have H := fixedTaylor_bound hF (show 0<1/t by positivity) hb m
  unfold F at H
  rw [fixedTaylor_sub (g.innerVelocity_entire c v t) (g.leadingVelocity_entire c v t),
    g.leadingVelocity_coefficient c v ht0] at H
  simpa only [one_div, inv_inv,velocityCoefficient] using H

end M15.Normalized.ComplexGeometry.LogGeometry
