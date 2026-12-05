import M16SpectralClosureCompact
import M16ComplexificationDensityCompact

/-! M16 Proposition 9.6 and §9.5, revision 20261126:
the concrete quadratic current, its variation, contraction against the
heat-smoothed one-form, and the weighted complexified spatial block.
Classical geometric spectral data enter as explicit hypotheses; no
new proof of Peter–Weyl or of the classical sphere spectrum is required. -/

noncomputable section
open M16KreinGraphGap M16KreinDomains M16KreinGeometricRealization
open M16SpectralClosureCompact M16KreinSpectralGraphClosure
open M16ComplexHilbert M16ComplexHilbert.Complexification
open M16ComplexificationDensityCompact
open Manuscript16.V166L2SpectralInverse
open Manuscript16.DiracMaxwellCoefficientModel20261124
open MeasureTheory

namespace M16SmoothedCurrentBridge

abbrev Spin := ℂ × ℂ
abbrev Form := ℝ × ℝ × ℝ

def realPair (s t : Spin) : ℝ :=
  (star s.1 * t.1 + star s.2 * t.2).re

def gamma (a : Form) (s : Spin) : Spin :=
  pauli a.1 a.2.1 a.2.2 s.1 s.2

def current (e : ℝ) (s : Spin) : Form :=
  (e * realPair s (gamma (1,0,0) s),
   e * realPair s (gamma (0,1,0) s),
   e * realPair s (gamma (0,0,1) s))

def currentVariation (e : ℝ) (s v : Spin) : Form :=
  (2*e*realPair v (gamma (1,0,0) s),
   2*e*realPair v (gamma (0,1,0) s),
   2*e*realPair v (gamma (0,0,1) s))

def formPair (a b : Form) : ℝ :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

/-- Exact quadratic remainder for the real variation of (142).
This is stronger than a first-order equality at a single background. -/
theorem current_variation_exact (e t : ℝ) (s v : Spin) :
    current e (s+t • v) =
      current e s + t • currentVariation e s v + (t^2) • current e v := by
  apply Prod.ext
  · simp [current,currentVariation,gamma,realPair,pauli,
      Complex.star_def,Complex.mul_re,Complex.mul_im,smul_eq_mul,
      Complex.real_smul] <;> ring
  · apply Prod.ext <;>
      simp [current,currentVariation,gamma,realPair,pauli,
        Complex.star_def,Complex.mul_re,Complex.mul_im,smul_eq_mul,
        Complex.real_smul] <;> ring

/-- The derivative of the actual quadratic current along real directions,
as in (148), follows by differentiating the exact remainder. -/
theorem current_directional_deriv (e : ℝ) (s v : Spin) :
    HasDerivAt (fun t : ℝ => current e (s+t • v))
      (currentVariation e s v) 0 := by
  have he : (fun t : ℝ => current e (s+t • v)) =
      (fun t : ℝ => current e s + t • currentVariation e s v +
        (t^2) • current e v) := funext (fun t => current_variation_exact e t s v)
  rw [he]
  have h1 := (hasDerivAt_id (0:ℝ)).smul_const (currentVariation e s v)
  have h2 := ((hasDerivAt_id (0:ℝ)).pow 2).smul_const (current e v)
  have h := ((hasDerivAt_const (0:ℝ) (current e s)).add h1).add h2
  change HasDerivAt (((fun _ : ℝ => current e s) +
    (fun t : ℝ => t • currentVariation e s v)) +
    (fun t : ℝ => t^2 • current e v)) (currentVariation e s v) 0
  simpa [id_eq] using h

/-- Contraction of the current derivative with a genuine one-form.
The factor two is specific to the real-linear current in M16. -/
theorem current_contraction (e : ℝ) (s v : Spin) (a : Form) :
    formPair (currentVariation e s v) a =
      2*e*realPair v (gamma a s) := by
  simp [formPair,currentVariation,gamma,realPair,pauli,
    Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

/-- Integrate the contraction after heat smoothing, before replacing
the source with a Hilbert adjoint. No interchange of an unbounded
operator and integration is made. -/
theorem smoothed_current_pairing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e : ℝ) (s v : Ω → Spin) (heatImage : Ω → Form) :
    (∫ x, -formPair (currentVariation e (s x) (v x)) (heatImage x) ∂μ) =
      -2*e*(∫ x, realPair (v x) (gamma (heatImage x) (s x)) ∂μ) := by
  have h : (fun x => -formPair (currentVariation e (s x) (v x)) (heatImage x)) =
      (fun x => (-2*e)*realPair (v x) (gamma (heatImage x) (s x))) := by
    funext x
    rw [current_contraction]
    ring
  rw [h,integral_const_mul]

section ComplexCoupling

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def couplingYC (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ) :
    Complexification E →L[ℂ] Complexification F :=
  complexify (couplingY M H e)

def couplingXC (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ) :
    Complexification F →L[ℂ] Complexification E :=
  complexify (couplingX M H e)

theorem coupling_complex_adjoint (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ)
    (hH : ContinuousLinearMap.adjoint H = H) :
    couplingXC M H e =
      (-2:ℂ) • ContinuousLinearMap.adjoint (couplingYC M H e) := by
  unfold couplingXC couplingYC
  rw [adjoint_complexify,coupling_adjoint M H e hH]
  apply ContinuousLinearMap.ext
  intro u
  apply Prod.ext <;>
    simp only [complexify_fst,complexify_snd,ContinuousLinearMap.smul_apply,
      smul_fst,smul_snd]
    <;> norm_num

theorem coupling_complex_norm (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ)
    (hH : ContinuousLinearMap.adjoint H = H) :
    ‖couplingXC M H e‖ = 2*‖couplingYC M H e‖ := by
  unfold couplingXC couplingYC
  simp only [norm_complexify]
  exact coupling_norm_factor _ _ (coupling_adjoint M H e hH)

theorem coupling_complex_compact (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ)
    (hH : IsCompactOperator (H : E → E)) :
    IsCompactOperator (couplingXC M H e : Complexification F → Complexification E) ∧
    IsCompactOperator (couplingYC M H e : Complexification E → Complexification F) := by
  obtain ⟨hx,hy⟩ := coupling_compact M H e hH
  exact ⟨compact_complexify _ hx,compact_complexify _ hy⟩

theorem coupling_background_bound (M : E →L[ℝ] F) (H : E →L[ℝ] E)
    (e h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hm : ∀ a, ‖M (H a)‖ ≤ h*p*‖a‖) :
    ‖couplingYC M H e‖ ≤ |e| * h * p := by
  unfold couplingYC
  rw [norm_complexify]
  simpa only [mul_assoc] using couplingY_bound M H e (h*p) (mul_nonneg hh hp) hm

/-- The background condition (174) proves strict positivity of the
radius (172) for the actual complexified smoothed coupling. -/
theorem background_radius_positive (M : E →L[ℝ] F) (H : E →L[ℝ] E)
    (e h p a d : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ u, ‖M (H u)‖ ≤ h*p*‖u‖)
    (hg : 2 * |e| ^ 2 * h^2 * p^2 < a*d) :
    0 < M16Krein.gapRadius a d ‖couplingYC M H e‖ := by
  apply M16Krein.gap_radius_positive a d _ ha hd
  exact background_gap (‖couplingYC M H e‖) e h p a d
    (by unfold couplingYC; rw [norm_complexify]; exact norm_nonneg _) hh hp
    (coupling_background_bound M H e h p hh hp hm) hg

/-- Apply the already certified geometric graph theorem to the
specific compact, real-linear smoothed current coupling of §9.5.
The classical spectral families are explicit input data. The realified
spinor space has doubled complexified multiplicity, indexed by Fin 2. The
complexified off-diagonal relation and its norm estimate are derived
from the actual coupling definitions, not separately assumed. -/
theorem smoothed_geometric_disk
    [Nontrivial (Complexification E)] [Nontrivial (Complexification F)]
    (M : E →L[ℝ] F) (H : E →L[ℝ] E) (e : ℝ)
    (hH : ContinuousLinearMap.adjoint H = H)
    (hK : IsCompactOperator (H : E → E))
    (v : HodgeIndex → Complexification E)
    (w : (DiracIndex × Fin 2) → Complexification F)
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (hdv : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (hdw : ⊤ ≤ (Submodule.span ℂ (Set.range w)).topologicalClosure)
    (GA : Submodule ℂ (Complexification E × Complexification E))
    (GD : Submodule ℂ (Complexification F × Complexification F))
    (hA : IsClosed (GA : Set (Complexification E × Complexification E)))
    (hD : IsClosed (GD : Set (Complexification F × Complexification F)))
    (heA : ∀ j, (v j,(hodgeEigen j : ℂ) • v j) ∈ GA)
    (heD : ∀ j, (w j,(diracEigen j.1 : ℂ) • w j) ∈ GD)
    (hsA : ∀ p q : Complexification E × Complexification E, p ∈ GA → q ∈ GA →
      inner ℂ p.1 q.2 = inner ℂ p.2 q.1)
    (hsD : ∀ p q : Complexification F × Complexification F, p ∈ GD → q ∈ GD →
      inner ℂ p.1 q.2 = inner ℂ p.2 q.1)
    (VA : Complexification E →L[ℂ] Complexification E)
    (VD : Complexification F →L[ℂ] Complexification F)
    (z : ℂ) (hz : ‖z‖ < M16Krein.gapRadius
      (4-‖VA‖) (3/2-‖VD‖) ‖couplingYC M H e‖) :
    IsCompactOperator (couplingXC M H e : Complexification F → Complexification E) ∧
    IsCompactOperator (couplingYC M H e : Complexification E → Complexification F) ∧
    ∃ R : Complexification E × Complexification F →L[ℂ]
        Complexification E × Complexification F,
      GraphResolvent
        (perturb (diagonalGraph (perturb (GA : Set (Complexification E × Complexification E)) VA)
          (perturb (GD : Set (Complexification F × Complexification F)) VD))
          (fun u : Complexification E × Complexification F =>
            (couplingXC M H e u.2,couplingYC M H e u.1))) z R := by
  obtain ⟨hx,hy⟩ := coupling_complex_compact M H e hK
  refine ⟨hx,hy,?_⟩
  exact eigenfamily_block_disk v w hv hw hdv hdw hodgeEigen (fun j => diracEigen j.1) GA GD
    hA hD heA heD hsA hsD
    (fun j => (hodgeEigen_lower j).trans (le_abs_self _)) (fun j => diracEigen_lower j.1)
    VA VD (couplingXC M H e) (couplingYC M H e)
    (le_of_eq (coupling_complex_norm M H e hH)) z hz

end ComplexCoupling

#print axioms current_variation_exact
#print axioms current_directional_deriv
#print axioms current_contraction
#print axioms smoothed_current_pairing
#print axioms coupling_complex_adjoint
#print axioms coupling_complex_norm
#print axioms coupling_complex_compact
#print axioms coupling_background_bound
#print axioms background_radius_positive
#print axioms smoothed_geometric_disk

end M16SmoothedCurrentBridge
