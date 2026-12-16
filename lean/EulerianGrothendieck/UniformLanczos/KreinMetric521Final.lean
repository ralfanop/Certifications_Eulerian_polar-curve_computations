import UniformLanczos.M12ContourTaylorTransfer

noncomputable section
open Set Filter
open scoped Topology
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.M12MetricAssemblyFromCutoff
open UniformLanczos.M12ContourTaylorTransfer
namespace UniformLanczos.KreinMetric521Final

/-- Discharge the original cutoff identity without an additional premise. -/
theorem finite_cutoff_identity : FiniteCutoffIdentity := by
  intro b f γ N q hq a t ha hp
  have hb : b 0 a = leading a := hp.2.1 a ha
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  obtain ⟨U,ho,hconv,hband,hf,hcd,hcont,hclose,havoid,hw⟩ := hp.2.2.2.1 a ha
  apply Eventually.of_forall
  intro R
  exact cutoff_contour_coefficient b a t q R (γ a) hcd hclose h0 h1
    (fun v hv x hx => (havoid v hv).2 x hx) (fun x hx => (hw x hx).2)

/-- Original exact acceptance contract. -/
theorem theorem_5_21 : UniformLanczos.KreinMetric521Contract.FinalStatement :=
  metric_from_cutoff_identity finite_cutoff_identity

end UniformLanczos.KreinMetric521Final
#print axioms UniformLanczos.KreinMetric521Final.finite_cutoff_identity
#print axioms UniformLanczos.KreinMetric521Final.theorem_5_21
