import M15_Jost540_PhysicalOperator
import M15_Jost540_UnitaryTrace
import M15_Jost540_GlobalJacobi

/-! Trace, nuclearity and the normalized entire determinant on the original
physical measure, transported by the genuine frequency unitary. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm
variable (q : ℝ) (hq : 0 < q)
local notation "P" => frequencyProfile q hq
local notation "ν" => Eulerian.potential.measure
local notation "μ" => Profile.measure (frequencyProfile q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "U" => frequencyUnitary q hq

theorem physicalOperator_nuclear (σ : ℝ) (z : ℂ) :
    Nuclear (physicalOperator q hq σ z) := by
  exact nuclear_unitary_pullback U (frequencyOperator q hq σ z) (physicalOperator q hq σ z)
    (frequencyOperator_nuclear q hq σ z) (frequencyUnitary_intertwines q hq σ z)

theorem physicalOperator_power_intertwines (σ : ℝ) (z : ℂ) (n : ℕ) (f : H₀) :
    ((frequencyOperator q hq σ z)^n) (U f) = U (((physicalOperator q hq σ z)^n) f) :=
  unitary_power_intertwines U _ _ (frequencyUnitary_intertwines q hq σ z) n f

def frequencyBasis {ι : Type*} (e : HilbertBasis ι ℂ H₀) : HilbertBasis ι ℂ H :=
  unitaryBasis U e

theorem frequencyBasis_apply {ι : Type*} (e : HilbertBasis ι ℂ H₀) (i : ι) :
    frequencyBasis q hq e i = U (e i) := unitaryBasis_apply U e i

theorem physical_trace_power {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ) (n : ℕ) :
    tr (frequencyBasis q hq e) ((frequencyOperator q hq σ z)^n) =
      tr e ((physicalOperator q hq σ z)^n) :=
  unitary_trace_power U e _ _ (frequencyUnitary_intertwines q hq σ z) n

theorem physicalDet_trace_log {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z t : ℂ) :
    absoluteDet (frequencyBasis q hq e) (-(t • frequencyOperator q hq σ z)) =
      absoluteDet e (-(t • physicalOperator q hq σ z)) := by
  apply unitary_trace_log U e
  intro x
  simp only [neg_apply,smul_apply,map_neg,map_smul,frequencyUnitary_intertwines]

theorem physicalDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => absoluteDet e (-(t • physicalOperator q hq σ z))) =ᶠ[𝓝 0]
      scaledMinorDet P σ z := by
  have he := frequencyDet_germ q hq (frequencyBasis q hq e) σ z
  filter_upwards [he] with t ht
  exact (physicalDet_trace_log q hq e σ z t).symm.trans ht

theorem physicalDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator q hq σ z))) :
    F 1 = frequencyDet q hq σ z := by
  apply frequencyDet_unique_entire q hq (frequencyBasis q hq e) σ z F hF
  filter_upwards [hg] with t ht
  exact ht.trans (physicalDet_trace_log q hq e σ z t).symm

theorem physicalUnitary_jost_pais {ι : Type*} (e : HilbertBasis ι ℂ H₀)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator q hq σ z))) :
    F 1 = frequencyAmplitude q hq σ z := by
  rw [physicalDet_unique_entire q hq e σ z F hF hg,frequencyDet_amplitude q hq]

theorem physicalUnitary_wronskian {ι : Type*} (e : HilbertBasis ι ℂ H₀)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator q hq σ z))) (x : ℝ) :
    frequencyWronskian q hq σ z x = 2*Complex.I*(q:ℂ)*F 1 := by
  rw [physicalDet_unique_entire q hq e σ z F hF hg,frequencyWronskian_identity q hq]

end M15.Jost522.Fredholm.Parametric
