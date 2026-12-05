import Mathlib
noncomputable section
open Set MeasureTheory
namespace Manuscript15.EWGeneratingLawGerm

-- Theorem ew-inverse-law: once the actual axial profile germ has been
-- recovered, its positive imaginary continuation determines the entire law.
theorem germ_recovers_generator (f g : ℂ → ℂ) (m n : ℝ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hm : ∀ u, 0 < u → u < δ → 0 < m u)
    (hn : ∀ u, 0 < u → u < δ → 0 < n u)
    (hfm : ∀ u, 0 < u → u < δ → f (Complex.I*(u:ℂ))=(m u:ℂ))
    (hgn : ∀ u, 0 < u → u < δ → g (Complex.I*(u:ℂ))=(n u:ℂ))
    (hprof : ∀ u, 0 < u → u < δ →
      1+u^2/2*(m u)^2=1+u^2/2*(n u)^2) : f=g := by
  have hlocal (u : ℝ) (hu : 0 < u) (huδ : u < δ) :
      f (Complex.I*(u:ℂ))=g (Complex.I*(u:ℂ)) := by
    rw [hfm u hu huδ,hgn u hu huδ]
    have hprod : u^2*((m u)^2-(n u)^2)=0 := by
      linear_combination 2*(hprof u hu huδ)
    have hs := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hu.ne')
    have hfact : (m u-n u)*(m u+n u)=0 := by nlinarith
    have hsum : m u+n u ≠ 0 :=
      (add_pos (hm u hu huδ) (hn u hu huδ)).ne'
    have he : m u=n u := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hsum)
    rw [he]
  have hclosure : (0:ℂ) ∈ closure ({z | f z=g z} \ {(0:ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let u : ℝ := min δ ε / 2
    have hu : 0 < u := by dsimp [u]; positivity
    have huδ : u < δ := by
      dsimp [u]
      linarith [min_le_left δ ε]
    have huε : u < ε := by
      dsimp [u]
      linarith [min_le_right δ ε]
    let z : ℂ := Complex.I*(u:ℂ)
    have huc : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero huc
    refine ⟨z,⟨hlocal u hu huδ,by simpa using hz⟩,?_⟩
    change dist (0:ℂ) (Complex.I*(u:ℂ)) < ε
    rw [dist_eq_norm,zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    exact huε
  have he := hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_univ
    (mem_univ (0:ℂ)) hclosure
  funext z
  exact he (mem_univ z)

theorem germ_recovers_probability_law (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : ℂ → ℂ) (m n : ℝ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hμ : ∀ t : ℝ, f (t:ℂ)=charFun μ t)
    (hν : ∀ t : ℝ, g (t:ℂ)=charFun ν t)
    (hm : ∀ u, 0 < u → u < δ → 0 < m u)
    (hn : ∀ u, 0 < u → u < δ → 0 < n u)
    (hfm : ∀ u, 0 < u → u < δ → f (Complex.I*(u:ℂ))=(m u:ℂ))
    (hgn : ∀ u, 0 < u → u < δ → g (Complex.I*(u:ℂ))=(n u:ℂ))
    (hprof : ∀ u, 0 < u → u < δ →
      1+u^2/2*(m u)^2=1+u^2/2*(n u)^2) : μ=ν := by
  have he := germ_recovers_generator f g m n δ hδ hf hg hm hn hfm hgn hprof
  apply Measure.ext_of_charFun
  funext t
  rw [← hμ t,← hν t,he]

end Manuscript15.EWGeneratingLawGerm
#print axioms Manuscript15.EWGeneratingLawGerm.germ_recovers_generator
#print axioms Manuscript15.EWGeneratingLawGerm.germ_recovers_probability_law
