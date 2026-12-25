import M15_V574C_FullLineODE
import M15_Jost540_FullLineThreshold
import M15_Jost540_NormalizedHamiltonian

/-! Exact nonnegativity threshold of the concrete full-line self-adjoint
Hamiltonian, not merely of its weighted static pencil. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace M15.Normalized.Generator
open M15.ClosedForm
open M15.FormThreshold
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]

theorem full_compact_threshold (c : ℝ) :
    nonnegativeOnCompactTests gen.v gen.W c ↔ c ≤ gen.staticCritical :=
  exact_compact_threshold gen.fullCriticalPsi gen.fullCriticalSlope gen.v gen.W
    gen.v_cont gen.W_cont gen.W_pos gen.staticCritical gen.fullCriticalPsi_deriv
    gen.fullCriticalSlope_deriv gen.fullCriticalPsi_pos gen.fullCriticalPsi_bounded c

theorem full_compact_supercritical (c : ℝ) (hc : gen.staticCritical < c) :
    ∃ f df : ℝ → ℝ, (∀ x, HasDerivAt f (df x) x) ∧ Continuous df ∧
      HasCompactSupport f ∧ HasCompactSupport df ∧
      (∫ x, df x^2+gen.potential c x*f x^2) < 0 :=
  supercritical_full_negative gen.fullCriticalPsi gen.fullCriticalSlope gen.v gen.W
    gen.v_cont gen.W_cont gen.W_pos c gen.staticCritical hc gen.fullCriticalPsi_deriv
    gen.fullCriticalSlope_deriv gen.fullCriticalPsi_pos gen.fullCriticalPsi_bounded

def normalizedClosedEnergy (c : ℝ) (z : H × H) : ℝ :=
  quadratic (gen.potential c) (gen.C*(1+4*|c|)) (gen.potential_cont c) (gen.potential_bound c) z

omit [IsFiniteMeasure gen.staticMassMeasure] in
theorem normalizedClosedEnergy_core (c : ℝ) (a : CoreTest) :
    gen.normalizedClosedEnergy c a.pair = ∫ x, a.df x^2+gen.potential c x*a.f x^2 :=
  quadratic_on_core _ _ _ _ a

theorem full_closed_threshold (c : ℝ) :
    (∀ z ∈ closedGraph, 0 ≤ gen.normalizedClosedEnergy c z) ↔ c ≤ gen.staticCritical := by
  rw [show (∀ z ∈ closedGraph, 0 ≤ gen.normalizedClosedEnergy c z) ↔
      (∀ a : CoreTest, 0 ≤ gen.normalizedClosedEnergy c a.pair) from
    closed_nonneg_iff_core _ _ _ _]
  constructor
  · intro ha
    apply (gen.full_compact_threshold c).mp
    intro f df hf hdf hfK hdfK
    let a : CoreTest := ⟨f,df,hf,hdf,hfK,hdfK⟩
    simpa only [gen.normalizedClosedEnergy_core] using ha a
  · intro hc a
    rw [gen.normalizedClosedEnergy_core]
    exact (gen.full_compact_threshold c).mpr hc a.f a.df a.deriv a.dcont a.supp a.dsupp

theorem Hamiltonian_exact_threshold (c : ℝ) :
    (∀ z : (gen.Hamiltonian c).domain, 0 ≤ (⟪gen.Hamiltonian c z,z.val⟫_ℂ).re) ↔
      c ≤ gen.staticCritical := by
  unfold Hamiltonian
  exact (schrodingerC_nonnegative_iff_real _ _ _ _).trans
    ((schrodinger_nonnegative_iff_form _ _ _ _).trans (gen.full_closed_threshold c))

theorem Hamiltonian_supercritical (c : ℝ) (hc : gen.staticCritical < c) :
    ∃ z : (gen.Hamiltonian c).domain, (⟪gen.Hamiltonian c z,z.val⟫_ℂ).re < 0 := by
  by_contra! h
  exact (not_le_of_gt hc) ((gen.Hamiltonian_exact_threshold c).mp h)

theorem Hamiltonian_greatest_threshold :
    IsGreatest {c : ℝ | ∀ z : (gen.Hamiltonian c).domain,
      0 ≤ (⟪gen.Hamiltonian c z,z.val⟫_ℂ).re} gen.staticCritical :=
  ⟨(gen.Hamiltonian_exact_threshold _).mpr le_rfl,fun _ hc => (gen.Hamiltonian_exact_threshold _).mp hc⟩

end M15.Normalized.Generator

namespace M15.Normalized
open M15.ClosedForm

theorem normalized_static_determinant (n : ℕ) (hn : 0 < n) (ξ : ℂ) :
    letI := normalized_staticMass_finite n hn
    IsUnit (1-ξ • (normalizedGenerator n).staticOp) ↔
      (normalizedGenerator n).staticMinorDet ξ ≠ 0 := by
  letI := normalized_staticMass_finite n hn
  exact (normalizedGenerator n).staticPencil_unit_iff ξ

theorem normalized_Hamiltonian_exact_threshold (n : ℕ) (hn : 0 < n) (c : ℝ) :
    (∀ z : ((normalizedGenerator n).Hamiltonian c).domain,
      0 ≤ (⟪(normalizedGenerator n).Hamiltonian c z,z.val⟫_ℂ).re) ↔
      c ≤ (normalizedGenerator n).staticCritical := by
  letI := normalized_staticMass_finite n hn
  exact (normalizedGenerator n).Hamiltonian_exact_threshold c

theorem normalized_first_static_zero (n : ℕ) (hn : 0 < n) :
    IsLeast {c : ℝ | (normalizedGenerator n).staticMinorDet (c:ℂ) = 0}
      (normalizedGenerator n).staticCritical := by
  letI := normalized_staticMass_finite n hn
  exact (normalizedGenerator n).staticCritical_first_zero

end M15.Normalized
