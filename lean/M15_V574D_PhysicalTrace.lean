import M15_V574D_PhysicalOperator
import M15_Jost540_UnitaryTrace
import M15_Jost540_GlobalJacobi

/-! Trace, nuclearity and the normalized entire determinant on the original
physical measure, transported by the genuine frequency unitary. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "ν" => base.measure
local notation "μ" => Profile.measure (dilatedProfile base q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "U" => generalFrequencyUnitary base q hq

theorem generalPhysicalOperator_nuclear (σ : ℝ) (z : ℂ) :
    Nuclear (generalPhysicalOperator base q hq σ z) := by
  exact nuclear_unitary_pullback U (generalFrequencyOperator base q hq σ z) (generalPhysicalOperator base q hq σ z)
    (generalFrequencyOperator_nuclear base q hq σ z) (generalFrequencyUnitary_intertwines base q hq σ z)

theorem generalPhysicalOperator_power_intertwines (σ : ℝ) (z : ℂ) (n : ℕ) (f : H₀) :
    ((generalFrequencyOperator base q hq σ z)^n) (U f) = U (((generalPhysicalOperator base q hq σ z)^n) f) :=
  unitary_power_intertwines U _ _ (generalFrequencyUnitary_intertwines base q hq σ z) n f

def generalFrequencyBasis {ι : Type*} (e : HilbertBasis ι ℂ H₀) : HilbertBasis ι ℂ H :=
  unitaryBasis U e

theorem generalFrequencyBasis_apply {ι : Type*} (e : HilbertBasis ι ℂ H₀) (i : ι) :
    generalFrequencyBasis base q hq e i = U (e i) := unitaryBasis_apply U e i

theorem generalPhysical_trace_power {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ) (n : ℕ) :
    tr (generalFrequencyBasis base q hq e) ((generalFrequencyOperator base q hq σ z)^n) =
      tr e ((generalPhysicalOperator base q hq σ z)^n) :=
  unitary_trace_power U e _ _ (generalFrequencyUnitary_intertwines base q hq σ z) n

theorem generalPhysicalDet_trace_log {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z t : ℂ) :
    absoluteDet (generalFrequencyBasis base q hq e) (-(t • generalFrequencyOperator base q hq σ z)) =
      absoluteDet e (-(t • generalPhysicalOperator base q hq σ z)) := by
  apply unitary_trace_log U e
  intro x
  simp only [neg_apply,smul_apply,map_neg,map_smul,generalFrequencyUnitary_intertwines]

theorem generalPhysicalDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => absoluteDet e (-(t • generalPhysicalOperator base q hq σ z))) =ᶠ[𝓝 0]
      scaledMinorDet P σ z := by
  have he := generalFrequencyDet_germ base q hq (generalFrequencyBasis base q hq e) σ z
  filter_upwards [he] with t ht
  exact (generalPhysicalDet_trace_log base q hq e σ z t).symm.trans ht

theorem generalPhysicalDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H₀) (σ : ℝ) (z : ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • generalPhysicalOperator base q hq σ z))) :
    F 1 = generalFrequencyDet base q hq σ z := by
  apply generalFrequencyDet_unique_entire base q hq (generalFrequencyBasis base q hq e) σ z F hF
  filter_upwards [hg] with t ht
  exact ht.trans (generalPhysicalDet_trace_log base q hq e σ z t).symm

theorem generalPhysicalUnitary_jost_pais {ι : Type*} (e : HilbertBasis ι ℂ H₀)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • generalPhysicalOperator base q hq σ z))) :
    F 1 = generalFrequencyAmplitude base q hq σ z := by
  rw [generalPhysicalDet_unique_entire base q hq e σ z F hF hg,generalFrequencyDet_amplitude base q hq]

theorem generalPhysicalUnitary_wronskian {ι : Type*} (e : HilbertBasis ι ℂ H₀)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • generalPhysicalOperator base q hq σ z))) (x : ℝ) :
    generalFrequencyWronskian base q hq σ z x = 2*Complex.I*(q:ℂ)*F 1 := by
  rw [generalPhysicalDet_unique_entire base q hq e σ z F hF hg,generalFrequencyWronskian_identity base q hq]

end M15.Jost522.Fredholm.Parametric.General
