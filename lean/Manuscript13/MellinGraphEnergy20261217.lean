import Manuscript13.EulerianMellinApplications20261216
/-! Skew symmetry and energy orthogonality of the concrete maximal Mellin
graph and its angular-band projection. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Manuscript13.MellinGraphEnergy20261217
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129
open Manuscript13.EulerianMellinApplications20261216

theorem generator_symbol_star (x : ℝ) : star (generatorSymbol x) = -generatorSymbol x := by
  simp [generatorSymbol,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]

theorem graph_skew (f g u v : H expMeasure)
    (hf : generatorGraph f g) (hu : generatorGraph u v) :
    inner ℂ g u = -inner ℂ f v := by
  rw [← mellinFourier.inner_map_map g u,← mellinFourier.inner_map_map f v,
    L2.inner_def,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hf,hu] with x hx hy
  rw [← hx,← hy]
  simp only [RCLike.inner_apply,map_mul]
  have hs : (starRingEnd ℂ) (generatorSymbol x) = -generatorSymbol x := generator_symbol_star x
  rw [hs]
  ring

theorem graph_inner_real_zero (f g : H expMeasure) (h : generatorGraph f g) :
    (inner ℂ f g).re=0 := by
  have he := graph_skew f g f g h h
  have hc := inner_re_symm (𝕜 := ℂ) f g
  have hh := congrArg Complex.re he
  change (inner ℂ f g).re = (inner ℂ g f).re at hc
  rw [Complex.neg_re] at hh
  linarith

theorem graph_shift_energy (f g : H expMeasure) (h : generatorGraph f g) (c : ℝ) :
    ‖(c:ℂ) • f-g‖^2=c^2*‖f‖^2+‖g‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [Complex.mul_re,Complex.conj_ofReal,graph_inner_real_zero f g h]

theorem graph_shift_energy_plus (f g : H expMeasure) (h : generatorGraph f g) (c : ℝ) :
    ‖(c:ℂ) • f+g‖^2=c^2*‖f‖^2+‖g‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [Complex.mul_re,Complex.conj_ofReal,graph_inner_real_zero f g h]

theorem graph_shift_norm_lower (f g : H expMeasure) (h : generatorGraph f g) (c : ℝ) :
    |c| *‖f‖≤‖(c:ℂ) • f-g‖ := by
  have he := graph_shift_energy f g h c
  have hh : (|c| *‖f‖)^2≤‖(c:ℂ) • f-g‖^2 := by
    rw [mul_pow,sq_abs,he]
    nlinarith [sq_nonneg ‖g‖]
  nlinarith [norm_nonneg ((c:ℂ) • f-g),mul_nonneg (abs_nonneg c) (norm_nonneg f)]

theorem graph_derivative_norm_lower (f g : H expMeasure) (h : generatorGraph f g) (c : ℝ) :
    ‖g‖≤‖(c:ℂ) • f-g‖ := by
  have he := graph_shift_energy f g h c
  nlinarith [norm_nonneg g,norm_nonneg ((c:ℂ) • f-g),mul_nonneg (sq_nonneg c) (sq_nonneg ‖f‖)]

theorem inverse_energy (f : H expMeasure) :
    ‖generatorInverse f‖^2+‖generatorInverse f-f‖^2=‖f‖^2 := by
  have h := graph_shift_energy _ _ (generator_resolvent_graph f) 1
  have he : (1:ℂ) • generatorInverse f-(generatorInverse f-f)=f := by simp
  change ‖(1:ℂ) • generatorInverse f-(generatorInverse f-f)‖^2 = _ at h
  rw [he] at h
  simpa using h.symm

theorem inverse_derivative_contraction (f : H expMeasure) :
    ‖generatorInverse f-f‖≤‖f‖ := by
  nlinarith [inverse_energy f,norm_nonneg (generatorInverse f-f),norm_nonneg f,sq_nonneg ‖generatorInverse f‖]

theorem inverse_contraction (f : H expMeasure) : ‖generatorInverse f‖≤‖f‖ := by
  nlinarith [inverse_energy f,norm_nonneg (generatorInverse f),norm_nonneg f,sq_nonneg ‖generatorInverse f-f‖]

def complementProject : H expMeasure →L[ℂ] H expMeasure :=
  ContinuousLinearMap.id ℂ _-mellinProject

theorem complement_apply (f : H expMeasure) : complementProject f=f-mellinProject f := rfl

theorem complement_ae (f : H expMeasure) :
    (fun x => mellinFourier (complementProject f) x) =ᵐ[volume]
      (fun x => (1-cutoff x)*mellinFourier f x) := by
  rw [complement_apply,map_sub]
  filter_upwards [Lp.coeFn_sub (mellinFourier f) (mellinFourier (mellinProject f)),mellinProject_ae f] with x h1 h2
  rw [h1]
  change mellinFourier f x-mellinFourier (mellinProject f) x=_
  rw [h2]
  ring

theorem project_complement_zero (f : H expMeasure) : mellinProject (complementProject f)=0 := by
  rw [complement_apply,map_sub,mellinProject_idempotent,sub_self]

theorem complement_project_zero (f : H expMeasure) : complementProject (mellinProject f)=0 := by
  rw [complement_apply,mellinProject_idempotent,sub_self]

theorem complement_idempotent (f : H expMeasure) : complementProject (complementProject f)=complementProject f := by
  rw [complement_apply,project_complement_zero,sub_zero]

theorem project_split (f : H expMeasure) : mellinProject f+complementProject f=f := by
  rw [complement_apply]
  abel

theorem project_orthogonal (f g : H expMeasure) :
    inner ℂ (mellinProject f) (complementProject g)=0 := by
  rw [← mellinFourier.inner_map_map (mellinProject f) (complementProject g),L2.inner_def]
  have h : (fun x => inner ℂ (mellinFourier (mellinProject f) x) (mellinFourier (complementProject g) x)) =ᵐ[volume]
      (fun _ => (0:ℂ)) := by
    filter_upwards [mellinProject_ae f,complement_ae g] with x hx hy
    rw [hx,hy]
    by_cases h : x∈cyclesBand <;> simp [cutoff,h]
  rw [integral_congr_ae h,integral_zero]

theorem project_pythagoras (f : H expMeasure) :
    ‖mellinProject f‖^2+‖complementProject f‖^2=‖f‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (mellinProject f) (complementProject f) (project_orthogonal f f)
  rw [project_split] at h
  simpa only [pow_two] using h.symm

theorem complement_norm_le (f : H expMeasure) : ‖complementProject f‖≤‖f‖ := by
  nlinarith [project_pythagoras f,norm_nonneg (complementProject f),norm_nonneg f,sq_nonneg ‖mellinProject f‖]

theorem complement_operator_norm : ‖complementProject‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa using complement_norm_le f

theorem complement_evolution (t : ℝ) (f : H expMeasure) :
    dilationGroup t (complementProject f)=complementProject (dilationGroup t f) := by
  rw [complement_apply,map_sub,dilation_band_commutes,complement_apply]

theorem graph_complement (f g : H expMeasure) (h : generatorGraph f g) :
    generatorGraph (complementProject f) (complementProject g) := by
  unfold generatorGraph at *
  filter_upwards [h,complement_ae f,complement_ae g] with x hx hf hg
  rw [hf,hg,← hx]
  ring

theorem graph_energy_split (f g : H expMeasure) (h : generatorGraph f g) :
    ‖f‖^2+‖g‖^2=
      (‖mellinProject f‖^2+‖bandGenerator f‖^2)+
      (‖complementProject f‖^2+‖complementProject g‖^2) := by
  have he := generatorGraph_singlevalued _ _ _ (graph_band_restriction f g h) (bandGenerator_graph f)
  rw [← he]
  linarith [project_pythagoras f,project_pythagoras g]

theorem band_energy_bound (f : H expMeasure) :
    ‖mellinProject f‖^2+‖bandGenerator f‖^2≤(5/4)*‖mellinProject f‖^2 := by
  have h : ‖bandGenerator f‖≤(1/2)*‖mellinProject f‖ := by
    rw [← bandGenerator_project f]
    calc
      _ ≤ ‖bandGenerator‖*‖mellinProject f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right bandGenerator_norm_le (norm_nonneg _)
  nlinarith [norm_nonneg (bandGenerator f),norm_nonneg (mellinProject f),
    mul_nonneg (sub_nonneg.mpr h) (show 0≤(1/2)*‖mellinProject f‖+‖bandGenerator f‖ by positivity)]
end
end Manuscript13.MellinGraphEnergy20261217
#print axioms Manuscript13.MellinGraphEnergy20261217.generator_symbol_star
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_skew
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_inner_real_zero
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_shift_energy
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_shift_energy_plus
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_shift_norm_lower
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_derivative_norm_lower
#print axioms Manuscript13.MellinGraphEnergy20261217.inverse_energy
#print axioms Manuscript13.MellinGraphEnergy20261217.inverse_derivative_contraction
#print axioms Manuscript13.MellinGraphEnergy20261217.inverse_contraction
#print axioms Manuscript13.MellinGraphEnergy20261217.complementProject
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_apply
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_ae
#print axioms Manuscript13.MellinGraphEnergy20261217.project_complement_zero
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_project_zero
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_idempotent
#print axioms Manuscript13.MellinGraphEnergy20261217.project_split
#print axioms Manuscript13.MellinGraphEnergy20261217.project_orthogonal
#print axioms Manuscript13.MellinGraphEnergy20261217.project_pythagoras
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_norm_le
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_operator_norm
#print axioms Manuscript13.MellinGraphEnergy20261217.complement_evolution
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_complement
#print axioms Manuscript13.MellinGraphEnergy20261217.graph_energy_split
#print axioms Manuscript13.MellinGraphEnergy20261217.band_energy_bound
