import M15_V607N_AbsoluteRadial
import M15_V607M_ExceptionalLogSource
import M15_V607H_ExceptionalRadial

/-! The exceptional inverse-log hierarchy is identified in every
genuine principal radial sector by homogeneity of the Volterra recursion. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B}
variable (m : MovingFamily g (1/2) 0)
include m

theorem exceptionalPrincipalRadial_limit (j : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun ell : ℝ => (ell:ℂ)^(2*(j+1))*principalRadialSector g.hk n (1/2) j s ell) atTop
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^(2*(j+1))*(halfBeta k n)^(j+1)*universalRadialCoefficient j s)) := by
  obtain ⟨T,hT,H,hH,h⟩ := exceptional_independent_radial g.hk g.hn
  let a := (halfBeta k n)^(j+1)*universalRadialCoefficient j s
  have ht : Tendsto (fun x : ℝ => (x:ℂ)^(2*(j+1))*principalRadialSector g.hk n (1/2) j s
    (Real.log (g.generator.distance x))) atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h0 : Tendsto (fun x : ℝ => H j/x) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (H j)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop T,eventually_gt_atTop m.cutoff] with x hx hcut
    have hd := (m.realRay_R hcut).trans_le (m.ray_lt hcut).le
    have h' := h x hx (m.realRay hcut) hd j s hs
    rw [principalSector_rescaled_eq (m.realRay hcut) (m.pos_of_cutoff hcut) j hs] at h'
    exact h'
  have hlog := Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator g.hk g.hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hlog
  have hU : Tendsto (fun ell : ℝ => g.generator.U (Real.exp ell)) atTop atTop :=
    g.generator.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  have hlim := ((hlog.pow (2*(j+1))).mul ht).comp hU
  simp only [mul_assoc] at hlim ⊢
  apply hlim.congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with ell he
  let x := g.generator.U (Real.exp ell)
  have hx : (x:ℂ)≠0 := by exact_mod_cast (show 0<x from he).ne'
  change ((Real.log (g.generator.distance x):ℂ)/(x:ℂ))^(2*(j+1)) *
      ((x:ℂ)^(2*(j+1))*principalRadialSector g.hk n (1/2) j s (Real.log (g.generator.distance x)))=_
  rw [g.generator.distance_U,Real.log_exp,div_pow,div_mul_eq_mul_div]
  field_simp [hx] <;> ring

theorem exceptionalPrincipalRadial_layers (j : ℕ) {s : ℝ} (hs : 1≤s) :
    ∀ N≤2*(j+1), absolutePrincipalRadialPolynomial g.hk g.hn (1/2) j hs N =
      if N=2*(j+1) then Polynomial.C
        ((2*(n:ℂ)*(k:ℂ))^(2*(j+1))*(halfBeta k n)^(j+1)*universalRadialCoefficient j s) else 0 :=
  logLayers_leading (absolutePrincipalRadialPolynomial_spec g.hk g.hn (1/2) j hs).2
    _ _ (m.exceptionalPrincipalRadial_limit j hs)

end MovingFamily
end M15.Normalized.ComplexGeometry
