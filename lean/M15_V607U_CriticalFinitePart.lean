import M15_V607U_SubleadingSpatial

/-! For the critical quadratic transverse coefficient the exact
counterterm is the unscaled logarithmic primitive. The residual has an
integrable derivative and a unique absolute finite part. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Threshold

theorem inverse_square_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ→E} {C : ℝ} (hC : 0≤C)
    (hd : ∀ t≥4, HasDerivAt f (D t) t)
    (hb : ∀ t≥4, ‖D t‖≤C/t^2)
    {a b : ℝ} (ha : 4≤a) (hab : a≤b) :
    ‖f b-f a‖≤C*(1/a-1/b) := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := ha0.trans_le hab
  let F := fun s : ℝ => f (1/s)
  let G := fun s : ℝ => (-(s^2)⁻¹) • D (1/s)
  have hi : 1/b≤1/a := one_div_le_one_div_of_le ha0 hab
  have hs (s : ℝ) (hs : s∈Icc (1/b) (1/a)) : 0<s ∧ 4≤1/s := by
    have hs0 : 0<s := (by positivity : (0:ℝ)<1/b).trans_le hs.1
    refine ⟨hs0,ha.trans ?_⟩
    apply (le_div_iff₀ hs0).mpr
    have H := (le_div_iff₀ ha0).mp hs.2
    linarith
  have hder (s : ℝ) (h : s∈Icc (1/b) (1/a)) : HasDerivAt F (G s) s := by
    obtain ⟨hs0,hs4⟩ := hs s h
    have hI : HasDerivAt (fun s : ℝ => 1/s) (-(s^2)⁻¹) s := by
      simpa only [one_div,div_eq_mul_inv,one_mul,neg_mul] using (hasDerivAt_inv hs0.ne')
    exact (hd _ hs4).scomp s hI
  have hbound (s : ℝ) (h : s∈Icc (1/b) (1/a)) : ‖G s‖≤C := by
    obtain ⟨hs0,hs4⟩ := hs s h
    unfold G
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hb _ hs4) (by positivity)).trans_eq
      (by field_simp [hs0.ne'] <;> ring)
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hder s hs).hasDerivWithinAt)
    (fun s hs => hbound s ⟨hs.1,hs.2.le⟩) (1/a) (show 1/a∈Icc (1/b) (1/a) from ⟨hi,le_rfl⟩)
  change ‖f (1/(1/a))-f (1/(1/b))‖≤C*(1/a-1/b) at H
  simpa only [one_div,inv_inv,norm_sub_rev (f a) (f b)] using H

theorem inverse_square_finite_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f D : ℝ→E} {C : ℝ} (hC : 0≤C)
    (hd : ∀ t≥4, HasDerivAt f (D t) t) (hb : ∀ t≥4, ‖D t‖≤C/t^2) :
    ∃! l : E, Tendsto f atTop (𝓝 l) ∧ ∀ t≥4, ‖f t-l‖≤C/t := by
  have hl (a b : ℝ) (ha : 4≤a) (hab : a≤b) : ‖f b-f a‖≤C/a := by
    refine (inverse_square_increment hC hd hb ha hab).trans ?_
    have hb0 : 0<b := by linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_self (1/a:ℝ) (by positivity : 0≤1/b)) hC).trans_eq (by ring)
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let N := C/ε+4
    have hN : 4≤N := by dsimp [N]; linarith [div_nonneg hC hε.le]
    refine ⟨N,fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hsmall (t : ℝ) (ht : N≤t) : C/t<ε := by
      have ht0 : 0<t := by linarith
      apply (div_lt_iff₀ ht0).mpr
      have h' : C/ε≤t-4 := by dsimp [N] at ht; linarith
      have hh := (div_le_iff₀ hε).mp h'
      nlinarith
    rcases le_total a b with hab|hba
    · rw [norm_sub_rev]; exact (hl a b (hN.trans ha) hab).trans_lt (hsmall a ha)
    · exact (hl b a (hN.trans hb) hba).trans_lt (hsmall b hb)
  obtain ⟨l,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l,⟨hu,fun a ha => ?_⟩,fun y hy => tendsto_nhds_unique hy.1 hu⟩
  rw [norm_sub_rev]
  apply le_of_tendsto (hu.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop a] with b hb
  exact hl a b ha hb

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem transverseCriticalFinitePart (v : State) :
    ∃ l : ℂ, ∃ C : ℝ, 0≤C ∧
      Tendsto (g.transverseResidual c v 2) atTop (𝓝 l) ∧
      ∀ d≥4, ‖(g.innerCoefficient c v d 2).2-
        (g.spatialMoment c 1 d*g.transverseFactor c v 2+l)‖≤C/d := by
  obtain ⟨C,hC,h⟩ := g.transverseResidual_deriv_bound c v
  let D := fun t : ℝ => (g.velocityCoefficient c v t 2).2-
    (t:ℂ)^3*g.spatialPotential c t*g.transverseFactor c v 2
  have hder (t : ℝ) (ht : 4≤t) : HasDerivAt (g.transverseResidual c v 2) (D t) t :=
    g.transverseResidual_deriv c v (by norm_num : 1≤(2:ℕ)) (by linarith)
  have hb (t : ℝ) (ht : 4≤t) : ‖D t‖≤C/t^2 := by
    have H := h t ht 2
    change ‖D t‖≤C/t^4*t^2 at H
    exact H.trans_eq (by field_simp [show t≠0 by linarith] <;> ring)
  obtain ⟨l,hl,_⟩ := inverse_square_finite_part hC hder hb
  refine ⟨l,C,hC,hl.1,fun d hd => ?_⟩
  have H := hl.2 d hd
  unfold transverseResidual at H
  convert H using 1 <;> ring

theorem transverseCriticalFinitePart_unique (v : State) {l l' : ℂ}
    (h : Tendsto (g.transverseResidual c v 2) atTop (𝓝 l))
    (h' : Tendsto (g.transverseResidual c v 2) atTop (𝓝 l')) : l=l' :=
  tendsto_nhds_unique h h'

end M15.Normalized.ComplexGeometry.LogGeometry
