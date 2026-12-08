import UniformLanczos.Theorem515HolomorphicCoefficients20261206
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Set Metric Filter
open scoped Topology
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem515HolomorphicCoefficients20261206
namespace UniformLanczos.Theorem515CommonHolomorphic20261206

abbrev Interior := Set.Ioo (-(1/2):ℝ) (1/2)

/-- Local complex germs of the exact canonical coefficients agree on
overlapping real-centered analytic disks by the existing identity
theorem, since both restrict to the same canonical coefficient. -/
theorem canonical_disk_agreement (q : ℕ) (a b ra rb : ℝ)
    (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (a:ℂ) ra))
    (hG : AnalyticOnNhd ℂ G (Metric.ball (b:ℂ) rb))
    (hFr : ∀ x : ℝ, (x:ℂ) ∈ Metric.ball (a:ℂ) ra → F (x:ℂ)=(canonicalF q x:ℂ))
    (hGr : ∀ x : ℝ, (x:ℂ) ∈ Metric.ball (b:ℂ) rb → G (x:ℂ)=(canonicalF q x:ℂ)) :
    EqOn F G (Metric.ball (a:ℂ) ra ∩ Metric.ball (b:ℂ) rb) := by
  intro z hz
  let U := Metric.ball (a:ℂ) ra ∩ Metric.ball (b:ℂ) rb
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hconn : IsPreconnected U := ((convex_ball (a:ℂ) ra).inter (convex_ball (b:ℂ) rb)).isPreconnected
  have hproj (c r : ℝ) (hc : z ∈ Metric.ball (c:ℂ) r) :
      (z.re:ℂ) ∈ Metric.ball (c:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm] at hc ⊢
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm (z-(c:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact h.trans_lt hc
  have hw : (z.re:ℂ) ∈ U := ⟨hproj a ra hz.1,hproj b rb hz.2⟩
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] z.re, F (x:ℂ)=G (x:ℂ) := by
    have hmem : ∀ᶠ x : ℝ in 𝓝 z.re, (x:ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hw)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with x hx
    exact (hFr x hx.1).trans (hGr x hx.2).symm
  have hf : ∃ᶠ w in 𝓝[≠] (z.re:ℂ), F w=G w := ht.frequently hev.frequently
  exact (hF.mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (hG.mono Set.inter_subset_right) hconn hw hf hz

/-- A single holomorphic extension on an open neighborhood of the
whole real interior, assembled from the actual canonical germs.
No global analytic inverse outside the real interval is presumed. -/
theorem canonical_common_extension (q : ℕ) :
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧
      AnalyticOnNhd ℂ F U ∧
      (∀ x : ℝ, x ∈ Interior → (x:ℂ) ∈ U ∧ F (x:ℂ)=(canonicalF q x:ℂ)) := by
  classical
  have hlocal (a : Interior) : ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (Metric.ball ((a:ℝ):ℂ) r) ∧
      (∀ x : ℝ, (x:ℂ) ∈ Metric.ball ((a:ℝ):ℂ) r → g (x:ℂ)=(canonicalF q x:ℂ)) := by
    obtain ⟨g,hg,hr⟩ := canonical_local_holomorphic q a.property
    obtain ⟨r,hrp,ha⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
    obtain ⟨t,htp,ht⟩ := Metric.eventually_nhds_iff_ball.mp hr
    refine ⟨min r t,g,lt_min hrp htp,?_,?_⟩
    · intro z hz
      exact ha z (Metric.ball_subset_ball (min_le_left _ _) hz)
    · intro x hx
      apply ht x
      rw [Metric.mem_ball,Real.dist_eq]
      have hx' := Metric.ball_subset_ball (min_le_right _ _) hx
      rw [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx'
      exact hx'
  choose r g hr hg hreal using hlocal
  let D : Interior → Set ℂ := fun a => Metric.ball ((a:ℝ):ℂ) (r a)
  let U : Set ℂ := ⋃ a, D a
  have hU : IsOpen U := isOpen_iUnion (fun _ => isOpen_ball)
  have hcover (z : ℂ) (hz : z ∈ U) : ∃ a : Interior, z ∈ D a := Set.mem_iUnion.mp hz
  let F : ℂ → ℂ := fun z => if hz : z∈U then g (Classical.choose (hcover z hz)) z else 0
  have hmatch (a : Interior) : EqOn F (g a) (D a) := by
    intro z hz
    have hzU : z ∈ U := Set.mem_iUnion.mpr ⟨a,hz⟩
    unfold F
    rw [dif_pos hzU]
    let b := Classical.choose (hcover z hzU)
    have hb : z ∈ D b := Classical.choose_spec (hcover z hzU)
    exact canonical_disk_agreement q (b:ℝ) (a:ℝ) (r b) (r a) (g b) (g a)
      (hg b) (hg a) (hreal b) (hreal a) ⟨hb,hz⟩
  refine ⟨U,F,hU,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha⟩ := hcover z hz
    apply (hg a z ha).congr
    filter_upwards [isOpen_ball.mem_nhds ha] with w hw
    exact (hmatch a hw).symm
  · intro x hx
    let a : Interior := ⟨x,hx⟩
    have hm : (x:ℂ) ∈ D a := Metric.mem_ball_self (hr a)
    exact ⟨Set.mem_iUnion.mpr ⟨a,hm⟩,(hmatch a hm).trans (hreal a x hm)⟩

/-- A finite set of coefficient orders has a common open complex
neighborhood of the entire real spectral interval. -/
theorem finite_common_extension (N : ℕ) :
    ∃ (U : Set ℂ) (f : ℕ → ℂ → ℂ), IsOpen U ∧
      (∀ x : ℝ, x ∈ Interior → (x:ℂ) ∈ U) ∧
      ∀ q<N, AnalyticOnNhd ℂ (f q) U ∧
        ∀ x : ℝ, x ∈ Interior → f q (x:ℂ)=(canonicalF q x:ℂ) := by
  classical
  choose V f ho ha hreal using canonical_common_extension
  let U : Set ℂ := ⋂ q ∈ Finset.range N,V q
  refine ⟨U,f,?_,?_,?_⟩
  · exact isOpen_biInter_finset (fun q _ => ho q)
  · intro x hx
    simp only [U,Set.mem_iInter]
    exact fun q _ => (hreal q x hx).1
  · intro q hq
    refine ⟨(ha q).mono ?_,fun x hx => (hreal q x hx).2⟩
    intro z hz
    simp only [U,Set.mem_iInter] at hz
    exact hz q (Finset.mem_range.mpr hq)

end UniformLanczos.Theorem515CommonHolomorphic20261206
#print axioms UniformLanczos.Theorem515CommonHolomorphic20261206.canonical_disk_agreement
#print axioms UniformLanczos.Theorem515CommonHolomorphic20261206.canonical_common_extension
#print axioms UniformLanczos.Theorem515CommonHolomorphic20261206.finite_common_extension
