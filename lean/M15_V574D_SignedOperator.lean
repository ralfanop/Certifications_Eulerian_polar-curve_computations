import M15_V574D_SignedMinors

/-! Conjugation acts on the actual physical L² space. The negative-frequency
kernel is nuclear by transporting balanced nuclear presentations. -/
noncomputable section
set_option maxHeartbeats 900000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm
variable (base : Profile)
local notation "ν" => base.measure
local notation "H" => Ltwo ν

def lpConjugation : H →L[ℝ] H :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 ν

local notation "J" => lpConjugation base

theorem lpConjugation_ae (f : H) : (fun x => J f x) =ᵐ[ν] fun x => conj (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

theorem lpConjugation_involutive (f : H) : J (J f) = f := by
  apply Lp.ext
  filter_upwards [lpConjugation_ae base (J f),lpConjugation_ae base f] with x hx hy
  rw [hx,hy]
  simp

theorem lpConjugation_smul (c : ℂ) (f : H) : J (c • f) = conj c • J f := by
  apply Lp.ext
  filter_upwards [lpConjugation_ae base (c • f),lpConjugation_ae base f,
    Lp.coeFn_smul c f,Lp.coeFn_smul (conj c) (J f)] with x h1 h2 h3 h4
  rw [h1,h4,h3]
  simp only [Pi.smul_apply,smul_eq_mul,h2,map_mul]

theorem lpConjugation_norm (f : H) : ‖J f‖ = ‖f‖ := by
  have he : ‖J f‖^2 = ‖f‖^2 := by
    rw [ltwo_norm_sq,ltwo_norm_sq]
    apply integral_congr_ae
    filter_upwards [lpConjugation_ae base f] with x hx
    rw [hx,Complex.norm_conj]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)

theorem lpConjugation_inner (f g : H) : ⟪J f,J g⟫_ℂ = conj ⟪f,g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [lpConjugation_ae base f,lpConjugation_ae base g] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply]

theorem signedGreen_continuous (q : ℝ) :
    Continuous (fun xy : ℝ × ℝ => signedGreen q xy.1 xy.2) := by
  unfold signedGreen
  fun_prop

theorem signedGreen_norm (q : ℝ) (hq : q ≠ 0) (x y : ℝ) : ‖signedGreen q x y‖ = 1/(2*|q|) := by
  by_cases hp : 0 < q
  · rw [positive_signedGreen q hp,freeGreenQ_abs q hp,abs_of_pos hp]
  · have hn := neg_frequency_pos q hq hp
    have he := signedGreen_neg (-q) x y
    rw [neg_neg] at he
    rw [he,Complex.norm_conj,positive_signedGreen (-q) hn,freeGreenQ_abs (-q) hn,abs_of_neg (neg_pos.mp hn)]

def signedBoundedKernel (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := signedGreen q x y * couplingWeight base σ z y
  measurable_k := (signedGreen_continuous q).stronglyMeasurable.mul
    ((couplingWeight_cont base σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := (1/(2*|q|))*(1+‖(σ:ℂ)*z‖)
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul,signedGreen_norm q hq]
    exact mul_le_mul_of_nonneg_left (couplingWeight_norm base σ z y) (by positivity)

def signedPhysicalOperator (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) : H →L[ℂ] H :=
  (signedBoundedKernel base q hq σ z).op ν

theorem signedPhysicalOperator_ae (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (f : H) :
    (fun x => signedPhysicalOperator base q hq σ z f x) =ᵐ[ν]
      fun x => ∫ y, signedGreen q x y*couplingWeight base σ z y*f y ∂ν :=
  ((signedBoundedKernel base q hq σ z).toL2 ν).operator_ae f

theorem signedPhysicalOperator_pos (q : ℝ) (hq : 0 < q) (σ : ℝ) (z : ℂ) :
    signedPhysicalOperator base q hq.ne' σ z = generalPhysicalOperator base q hq σ z := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [signedPhysicalOperator_ae base q hq.ne' σ z f,
    generalPhysicalOperator_ae base q hq σ z f] with x hx hy
  rw [hx,hy]
  simp_rw [positive_signedGreen q hq]

theorem signedPhysicalOperator_conj (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (f : H) :
    signedPhysicalOperator base (-q) (neg_ne_zero.mpr hq) σ z (J f) =
      J (signedPhysicalOperator base q hq σ (conj z) f) := by
  apply Lp.ext
  filter_upwards [signedPhysicalOperator_ae base (-q) (neg_ne_zero.mpr hq) σ z (J f),
    lpConjugation_ae base (signedPhysicalOperator base q hq σ (conj z) f),
    signedPhysicalOperator_ae base q hq σ (conj z) f] with x h1 h2 h3
  rw [h1,h2,h3,← integral_conj]
  apply integral_congr_ae
  filter_upwards [lpConjugation_ae base f] with y hy
  rw [hy,signedGreen_neg,map_mul,map_mul,couplingWeight_conj]

theorem signedPhysicalOperator_nuclear (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    Nuclear (signedPhysicalOperator base q hq σ z) := by
  by_cases hp : 0 < q
  · rw [signedPhysicalOperator_pos base q hp]
    exact generalPhysicalOperator_nuclear base q hp σ z
  · have hn := neg_frequency_pos q hq hp
    have hP : Nuclear (signedPhysicalOperator base (-q) hn.ne' σ (conj z)) := by
      rw [signedPhysicalOperator_pos base (-q) hn]
      exact generalPhysicalOperator_nuclear base (-q) hn σ (conj z)
    obtain ⟨u,v,hu,hv,hs⟩ := hP
    refine ⟨fun j => J (u j), fun j => J (v j),?_,?_,fun f => ?_⟩
    · simpa only [lpConjugation_norm] using hu
    · simpa only [lpConjugation_norm] using hv
    have he := (hs (J f)).mapL J
    have hc := signedPhysicalOperator_conj base (-q) hn.ne' σ z (J f)
    have hc' : signedPhysicalOperator base q hq σ z f = J (signedPhysicalOperator base (-q) hn.ne' σ (conj z) (J f)) := by
      simpa only [neg_neg,lpConjugation_involutive] using hc
    rw [← hc'] at he
    have h_inner (j : ℕ) : conj ⟪v j,J f⟫_ℂ = ⟪J (v j),f⟫_ℂ := by
      rw [← lpConjugation_inner,lpConjugation_involutive]
    simpa only [lpConjugation_smul,h_inner] using he

end M15.Jost522.Fredholm.Parametric.General
