import M15_V607S_BackwardLogTransport

/-! The algebra of bounded, globally measurable log profiles with certified
absolute polynomial coefficients on the whole additive half-ray. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

structure BoundedLogProfile where
  value : ℝ→ℝ→ℂ
  array : ℕ→ℝ→ℂ[X]
  measurable : ∀ ell, StronglyMeasurable (value ell)
  bounded : ∃ C : ℝ, 0≤C ∧ ∀ ell s, 1≤s → ‖value ell s‖≤C
  admissible : JetAdmissible (Ici (1:ℝ)) id array
  jet : HasWeightedLogJet (Ici (1:ℝ)) id value array

namespace BoundedLogProfile

def constant (z : ℂ) : BoundedLogProfile where
  value := fun _ _ => z
  array := constantLogJet (fun _ : ℝ => z)
  measurable := fun _ => stronglyMeasurable_const
  bounded := ⟨‖z‖,norm_nonneg _,fun _ _ _ => le_rfl⟩
  admissible := constantLogJet_admissible stronglyMeasurable_const
    (weightedBound_of_constant (p:=0) (norm_nonneg z) (fun _ _ => by simp))
  jet := constantLogJet_hasJet
    (weightedBound_of_constant (p:=0) (norm_nonneg z) (fun _ _ => by simp))

def add (f h : BoundedLogProfile) : BoundedLogProfile where
  value := fun ell s => f.value ell s+h.value ell s
  array := fun m s => f.array m s+h.array m s
  measurable := fun ell => (f.measurable ell).add (h.measurable ell)
  bounded := by
    obtain ⟨A,hA,hf⟩ := f.bounded
    obtain ⟨B,hB,hh⟩ := h.bounded
    exact ⟨A+B,by positivity,fun ell s hs => (norm_add_le _ _).trans (add_le_add (hf ell s hs) (hh ell s hs))⟩
  admissible := f.admissible.add (fun s hs => hs) h.admissible
  jet := f.jet.add (fun s hs => hs) h.jet

def neg (f : BoundedLogProfile) : BoundedLogProfile where
  value := fun ell s => -f.value ell s
  array := fun m s => -f.array m s
  measurable := fun ell => (f.measurable ell).neg
  bounded := by
    obtain ⟨A,hA,hf⟩ := f.bounded
    exact ⟨A,hA,fun ell s hs => by simpa only [norm_neg] using hf ell s hs⟩
  admissible := f.admissible.neg
  jet := f.jet.neg

def mul (f h : BoundedLogProfile) : BoundedLogProfile where
  value := fun ell s => f.value ell s*h.value ell s
  array := logJetProduct f.array h.array
  measurable := fun ell => (f.measurable ell).mul (h.measurable ell)
  bounded := by
    obtain ⟨A,hA,hf⟩ := f.bounded
    obtain ⟨B,hB,hh⟩ := h.bounded
    exact ⟨A*B,by positivity,fun ell s hs => by
      rw [norm_mul]; exact mul_le_mul (hf ell s hs) (hh ell s hs) (norm_nonneg _) hA⟩
  admissible := f.admissible.mul (fun s hs => hs) h.admissible
  jet := f.jet.mul (fun s hs => hs) h.jet

def laplace (a : ℝ) (ha : 1≤a) (f : BoundedLogProfile) : BoundedLogProfile where
  value := fun ell => backwardLaplace a (f.value ell)
  array := backwardLogJet a f.array
  measurable := fun ell => backwardLaplace_meas a (f.measurable ell)
  bounded := by
    obtain ⟨C,hC,hf⟩ := f.bounded
    exact ⟨2*C*causalMomentConstant 0,by have := causalMomentConstant_nonneg 0; positivity,
      fun ell s hs => (backwardLaplace_integrable_bound ha hC (f.measurable ell) (hf ell) hs).2⟩
  admissible := backwardLogJet_admissible ha f.admissible
  jet := backwardLogJet_transfer ha f.admissible f.jet (Eventually.of_forall f.measurable)

theorem absolute_layers (f : BoundedLogProfile) {s : ℝ} (hs : 1≤s) :
    HasLogLayers (fun ell => f.value ell s) (fun m => f.array m s) :=
  f.jet.scalar_layers hs

theorem absolute_layers_unique (f : BoundedLogProfile) {s : ℝ} (hs : 1≤s) {Q : ℕ→ℂ[X]}
    (h : HasLogLayers (fun ell => f.value ell s) Q) :
    Q=fun m => f.array m s :=
  logLayers_unique h (f.absolute_layers hs)

/-- Positive total radial degree, including an absent sector. -/
def radialStep (f h : BoundedLogProfile) (m : ℕ) (hm : 0<m) : BoundedLogProfile :=
  laplace m (by exact_mod_cast hm) (f.mul h)

end BoundedLogProfile
end M15.Normalized.ComplexGeometry
