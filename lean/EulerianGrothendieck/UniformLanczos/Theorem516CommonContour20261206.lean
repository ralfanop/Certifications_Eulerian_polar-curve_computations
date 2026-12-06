import UniformLanczos.Theorem515CommonHolomorphic20261206
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option maxHeartbeats 12000000

noncomputable section
open Set Metric Finset
open UniformLanczos.Theorem515CommonHolomorphic20261206
namespace UniformLanczos.Theorem516CommonContour20261206

/-- Positively oriented ellipse enclosing the real interval [-r,r],
with both excess semiaxes equal to e. -/
def ellipse (r e t : ℝ) : ℂ :=
  (((r+e)*Real.cos (2*Real.pi*t):ℝ):ℂ) +
    (((e*Real.sin (2*Real.pi*t):ℝ):ℂ)*Complex.I)

theorem ellipse_smooth_closed (r e : ℝ) :
    ContDiff ℝ ⊤ (ellipse r e) ∧ ellipse r e 0 = ellipse r e 1 := by
  constructor
  · unfold ellipse
    have h₁ : ContDiff ℝ ⊤ (fun t : ℝ => (r+e)*Real.cos (2*Real.pi*t)) := by fun_prop
    have h₂ : ContDiff ℝ ⊤ (fun t : ℝ => e*Real.sin (2*Real.pi*t)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h₁).add ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)
  · simp [ellipse, Real.cos_two_pi, Real.sin_two_pi]

/-- The ellipse is in an explicit thickening of the real spectral
interval. Its real comparison point uses the unextended semiaxis. -/
theorem ellipse_in_thickening (r e : ℝ) (hr : 0≤r) (he : 0<e) (t : ℝ) :
    ellipse r e t ∈ Metric.thickening (3*e)
      ((fun x : ℝ => (x:ℂ)) '' Set.Icc (-r) r) := by
  let a := 2*Real.pi*t
  have hc := Real.abs_cos_le_one a
  have hs := Real.abs_sin_le_one a
  have hx : r*Real.cos a ∈ Set.Icc (-r) r := by
    have h := abs_le.mp hc
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 hr],
      by nlinarith [mul_le_mul_of_nonneg_left h.2 hr]⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((r*Real.cos a:ℝ):ℂ),⟨_,hx,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have h : ellipse r e t-((r*Real.cos a:ℝ):ℂ) =
      ((e*Real.cos a:ℝ):ℂ)+((e*Real.sin a:ℝ):ℂ)*Complex.I := by
    unfold ellipse a
    push_cast
    ring
  rw [h]
  calc
    _ ≤ ‖((e*Real.cos a:ℝ):ℂ)‖+‖((e*Real.sin a:ℝ):ℂ)*Complex.I‖ :=
      norm_add_le _ _
    _ = e*|Real.cos a|+e*|Real.sin a| := by
      rw [norm_mul,Complex.norm_I,mul_one]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg he.le]
    _ ≤ 2*e := by nlinarith [mul_le_mul_of_nonneg_left hc he.le,
      mul_le_mul_of_nonneg_left hs he.le]
    _ < _ := by linarith

/-- No point of the ellipse is on the closed spectral interval. -/
theorem ellipse_avoids_band (r e : ℝ) (hr : 0≤r) (he : 0<e)
    (t x : ℝ) (hx : x ∈ Set.Icc (-r) r) : ellipse r e t ≠ (x:ℂ) := by
  intro h
  have hi := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [ellipse,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero] at hi hre
  have hs : Real.sin (2*Real.pi*t)=0 := (mul_eq_zero.mp hi).resolve_left he.ne'
  have htrig := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  rw [hs] at htrig
  have hc : Real.cos (2*Real.pi*t)=1 ∨ Real.cos (2*Real.pi*t)= -1 := by
    have hprod : (Real.cos (2*Real.pi*t)-1)*(Real.cos (2*Real.pi*t)+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1|h2
    · left; linarith
    · right; linarith
  rcases hc with hc|hc <;> rw [hc] at hre <;> nlinarith [hx.1,hx.2]

/-- Compactness supplies a strict common positive spectral separation,
uniform in the ellipse parameter and every spectral point. -/
theorem ellipse_uniform_distance (r e : ℝ) (hr : 0≤r) (he : 0<e) :
    ∃ d : ℝ, 0<d ∧ ∀ t∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (-r) r,
      d≤‖ellipse r e t-(x:ℂ)‖ := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-r) r
  let f : ℝ × ℝ → ℝ := fun p => ‖ellipse r e p.1-(p.2:ℂ)‖
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0,0),⟨by norm_num,⟨by linarith,hr⟩⟩⟩
  have hEllipse : Continuous (ellipse r e) := by
    unfold ellipse
    fun_prop
  have hLeft : Continuous (fun p : ℝ × ℝ => ellipse r e p.1) :=
    hEllipse.comp continuous_fst
  have hRight : Continuous (fun p : ℝ × ℝ => (p.2:ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hf : Continuous f := (hLeft.sub hRight).norm
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  have hnep : ellipse r e p.1 ≠ (p.2 : ℂ) :=
    ellipse_avoids_band r e hr he p.1 p.2 hp.2
  have hpos : 0 < ‖ellipse r e p.1 - (p.2 : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hnep)
  refine ⟨‖ellipse r e p.1 - (p.2:ℂ)‖, hpos, ?_⟩
  intro t ht x hx
  have htp : (t,x) ∈ K := ⟨ht,hx⟩
  exact hmin htp

/-- Existence of one common smooth closed geometric contour for all
finite canonical coefficients and a compact spectral band. Winding
and Cauchy transport are separate proof obligations. -/
theorem common_ellipse (N : ℕ) (r : ℝ) (hr : 0≤r) (hr2 : r<1/2) :
    ∃ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (e d : ℝ),
      IsOpen U ∧ 0<e ∧ 0<d ∧
      (∀ q<N, AnalyticOnNhd ℂ (f q) U) ∧
      (∀ t : ℝ, ellipse r e t ∈ U) ∧
      (∀ t∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (-r) r,d≤‖ellipse r e t-(x:ℂ)‖) := by
  obtain ⟨U,f,hU,hmem,hf⟩ := finite_common_extension N
  let K := (fun x : ℝ => (x:ℂ)) '' Set.Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : K⊆U := by
    rintro z ⟨x,hx,rfl⟩
    exact hmem x ⟨by linarith [hx.1],hx.2.trans_lt hr2⟩
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hU hsub
  let e := δ/4
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨d,hd,hdist⟩ := ellipse_uniform_distance r e hr he
  refine ⟨U,f,e,d,hU,he,hd,fun q hq => (hf q hq).1,?_,hdist⟩
  intro t
  obtain ⟨y,hy,ht⟩ := Metric.mem_thickening_iff.mp (ellipse_in_thickening r e hr he t)
  exact hthick (Metric.mem_thickening_iff.mpr ⟨y,hy,ht.trans (by dsimp [e]; linarith)⟩)

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_smooth_closed
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_in_thickening
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_avoids_band
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_uniform_distance
#print axioms UniformLanczos.Theorem516CommonContour20261206.common_ellipse
