import Manuscript13.MagneticPathGauge20261129

/-! Exact magnetic connection on a real normed coordinate space and
the actual one-dimensional differential gauge identity. The classical
chain rule and fundamental theorem of calculus are imported. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EulerianMagneticApplications20261216
noncomputable section
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.MellinPlancherelMultiplier20261124 (H)

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def exactConnection (χ : E → ℝ) (x : E) : E →L[ℝ] ℝ := fderiv ℝ χ x

def coordinatePathIntegral (χ : E → ℝ) (γ : ℝ → E) : ℝ :=
  ∫ t in (0:ℝ)..1, exactConnection χ (γ t) (deriv γ t)

theorem coordinate_chain (χ : E → ℝ) (γ : ℝ → E) (t : ℝ)
    (hχ : DifferentiableAt ℝ χ (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (χ ∘ γ) (exactConnection χ (γ t) (deriv γ t)) t :=
  hχ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt

theorem coordinate_exact (χ : E → ℝ) (γ : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) :
    coordinatePathIntegral χ γ = χ (γ 1)-χ (γ 0) := by
  unfold coordinatePathIntegral
  have hd (t : ℝ) := coordinate_chain χ γ t
    ((hχ.differentiable (by norm_num)).differentiableAt)
    ((hγ.differentiable (by norm_num)).differentiableAt)
  have hc : Continuous (fun t => exactConnection χ (γ t) (deriv γ t)) := by
    unfold exactConnection
    exact ((hχ.continuous_fderiv (by norm_num)).comp hγ.continuous).clm_apply
      (hγ.continuous_deriv (by norm_num))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)

theorem coordinate_path_independent (χ : E → ℝ) (γ δ : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1) :
    coordinatePathIntegral χ γ = coordinatePathIntegral χ δ := by
  rw [coordinate_exact χ γ hχ hγ,coordinate_exact χ δ hχ hδ,h0,h1]

theorem coordinate_loop (χ : E → ℝ) (γ : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (h : γ 1 = γ 0) :
    coordinatePathIntegral χ γ = 0 := by
  rw [coordinate_exact χ γ hχ hγ,h,sub_self]

def coordinateHolonomy (χ : E → ℝ) (q : ℝ) (γ : ℝ → E) : ℂ :=
  Complex.exp (Complex.I * ((q*coordinatePathIntegral χ γ : ℝ) : ℂ))

theorem coordinateHolonomy_norm (χ : E → ℝ) (q : ℝ) (γ : ℝ → E) :
    ‖coordinateHolonomy χ q γ‖ = 1 := by
  simp [coordinateHolonomy,Complex.norm_exp,Complex.mul_re]

theorem coordinateHolonomy_loop (χ : E → ℝ) (q : ℝ) (γ : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (h : γ 1 = γ 0) :
    coordinateHolonomy χ q γ = 1 := by
  simp [coordinateHolonomy,coordinate_loop χ γ hχ hγ h]

theorem coordinateHolonomy_concat (χ : E → ℝ) (q : ℝ) (γ δ η : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (hη : ContDiff ℝ 1 η) (h0 : η 0 = γ 0) (h1 : γ 1 = δ 0) (h2 : η 1 = δ 1) :
    coordinateHolonomy χ q η = coordinateHolonomy χ q δ * coordinateHolonomy χ q γ := by
  unfold coordinateHolonomy
  rw [coordinate_exact χ η hχ hη,coordinate_exact χ γ hχ hγ,
    coordinate_exact χ δ hχ hδ,h0,h1,h2,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coordinateHolonomy_reverse (χ : E → ℝ) (q : ℝ) (γ δ : ℝ → E)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (h0 : δ 0 = γ 1) (h1 : δ 1 = γ 0) :
    coordinateHolonomy χ q δ * coordinateHolonomy χ q γ = 1 := by
  unfold coordinateHolonomy
  rw [coordinate_exact χ γ hχ hγ,coordinate_exact χ δ hχ hδ,h0,h1,← Complex.exp_add]
  have h : Complex.I * ((q*(χ (γ 0)-χ (γ 1)) : ℝ) : ℂ) +
      Complex.I * ((q*(χ (γ 1)-χ (γ 0)) : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [h,Complex.exp_zero]

end Coordinates

def magneticDerivative (A : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv f x - Complex.I * ((q*A x : ℝ) : ℂ) * f x

theorem magnetic_gauge_at (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    magneticDerivative (fun t => A t + deriv χ t) q (fun t => phase χ q t * f t) x =
      phase χ q x * magneticDerivative A q f x := by
  unfold magneticDerivative
  have hd : HasDerivAt (fun t => phase χ q t * f t)
      (((Complex.I * ((q*deriv χ x : ℝ) : ℂ)) * phase χ q x)*f x + phase χ q x*deriv f x) x :=
    (phase_deriv χ q x hχ).mul hf.hasDerivAt
  rw [hd.deriv]
  push_cast
  ring

theorem magnetic_exact_potential (χ : ℝ → ℝ) (q : ℝ) (x : ℝ)
    (hχ : DifferentiableAt ℝ χ x) :
    magneticDerivative (deriv χ) q (phase χ q) x = 0 := by
  unfold magneticDerivative
  rw [(phase_deriv χ q x hχ).deriv]
  ring

theorem magnetic_gauge_norm (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    ‖magneticDerivative (fun t => A t + deriv χ t) q (fun t => phase χ q t * f t) x‖ =
      ‖magneticDerivative A q f x‖ := by
  rw [magnetic_gauge_at A χ q f x hχ hf,norm_mul,phase_norm,one_mul]

theorem magnetic_gauge_energy (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) :
    (∫ x : ℝ, ‖magneticDerivative (fun t => A t + deriv χ t) q
      (fun t => phase χ q t*f t) x‖^2) =
      ∫ x : ℝ, ‖magneticDerivative A q f x‖^2 := by
  simp_rw [magnetic_gauge_norm A χ q f _ (hχ _) (hf _)]

theorem magnetic_gauge_second_order (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (magneticDerivative A q f)) (x : ℝ) :
    magneticDerivative (fun t => A t + deriv χ t) q
      (magneticDerivative (fun t => A t + deriv χ t) q (fun t => phase χ q t*f t)) x =
    phase χ q x * magneticDerivative A q (magneticDerivative A q f) x := by
  have he : magneticDerivative (fun t => A t + deriv χ t) q (fun t => phase χ q t*f t) =
      fun t => phase χ q t * magneticDerivative A q f t := by
    funext t
    exact magnetic_gauge_at A χ q f t (hχ t) (hf t)
  rw [he]
  exact magnetic_gauge_at A χ q (magneticDerivative A q f) x (hχ x) (hDf x)

theorem gaugeGraph_zero (χ : ℝ → ℝ) (hχ : Continuous χ)
    (G : Set (H volume × H volume)) : gaugeGraph χ hχ 0 G = G := by
  ext x
  rcases x with ⟨f,g⟩
  change (gauge χ hχ (-0) f,gauge χ hχ (-0) g) ∈ G ↔ (f,g) ∈ G
  simp [gauge_zero]

theorem gaugeGraph_add (χ : ℝ → ℝ) (hχ : Continuous χ) (p q : ℝ)
    (G : Set (H volume × H volume)) :
    gaugeGraph χ hχ (p+q) G = gaugeGraph χ hχ p (gaugeGraph χ hχ q G) := by
  ext x
  rcases x with ⟨f,g⟩
  change (gauge χ hχ (-(p+q)) f,gauge χ hχ (-(p+q)) g) ∈ G ↔
    (gauge χ hχ (-q) (gauge χ hχ (-p) f),
      gauge χ hχ (-q) (gauge χ hχ (-p) g)) ∈ G
  rw [← gauge_add,← gauge_add,show -(p+q) = -q + -p by ring]

theorem gaugeGraph_inverse (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ)
    (G : Set (H volume × H volume)) :
    gaugeGraph χ hχ (-q) (gaugeGraph χ hχ q G) = G := by
  rw [← gaugeGraph_add,neg_add_cancel,gaugeGraph_zero]

end
end Manuscript13.EulerianMagneticApplications20261216
#print axioms Manuscript13.EulerianMagneticApplications20261216.exactConnection
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinatePathIntegral
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinate_chain
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinate_exact
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinate_path_independent
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinate_loop
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinateHolonomy
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinateHolonomy_norm
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinateHolonomy_loop
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinateHolonomy_concat
#print axioms Manuscript13.EulerianMagneticApplications20261216.coordinateHolonomy_reverse
#print axioms Manuscript13.EulerianMagneticApplications20261216.magneticDerivative
#print axioms Manuscript13.EulerianMagneticApplications20261216.magnetic_gauge_at
#print axioms Manuscript13.EulerianMagneticApplications20261216.magnetic_exact_potential
#print axioms Manuscript13.EulerianMagneticApplications20261216.magnetic_gauge_norm
#print axioms Manuscript13.EulerianMagneticApplications20261216.magnetic_gauge_energy
#print axioms Manuscript13.EulerianMagneticApplications20261216.magnetic_gauge_second_order
#print axioms Manuscript13.EulerianMagneticApplications20261216.gaugeGraph_zero
#print axioms Manuscript13.EulerianMagneticApplications20261216.gaugeGraph_add
#print axioms Manuscript13.EulerianMagneticApplications20261216.gaugeGraph_inverse
