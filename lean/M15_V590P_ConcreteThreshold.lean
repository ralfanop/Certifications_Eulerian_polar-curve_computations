import M15_V590P_ThresholdPole
import M15_V590P_DeckCriterion

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold

def thresholdChart (r : ℝ) : ℂ := (Real.log r:ℂ)+(Real.pi/2:ℂ)*I

theorem thresholdChart_im (r : ℝ) : (thresholdChart r).im=Real.pi/2 := by
  simp [thresholdChart,Complex.mul_im]

theorem thresholdChart_exp {r : ℝ} (hr : 0 < r) : Complex.exp (thresholdChart r)=(r:ℂ)*I := by
  rw [thresholdChart,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hr,Complex.exp_pi_div_two_mul_I]

theorem thresholdChart_energy {r : ℝ} (hr : 0 < r) :
    M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r) = -(r:ℂ)^2 := by
  rw [M15.Normalized.ComplexGeometry.LogGeometry.energy,thresholdChart_exp hr,mul_pow,I_sq]
  ring

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def zeroA : ℂ := laplaceA g.generator.scatteringProfile 1 c 0
def zeroB : ℂ := laplaceB g.generator.scatteringProfile 1 c 0

theorem chart_physical_jost {r : ℝ} (hr : 0 < r) :
    g.rightProper c (thresholdChart r) = rightJost (positiveWave r hr) g.generator.scatteringProfile 1 c := by
  have h := (g.physical_axis c (thresholdChart_im r)).2
  have hw : openWave (Complex.exp (thresholdChart r)) (by
    change 0 < (Complex.exp (thresholdChart r)).im
    rw [thresholdChart_exp hr]; simpa [Complex.mul_im] using hr) = positiveWave r hr := by
    simp [openWave,positiveWave,laplaceWave,max_eq_left hr.le,thresholdChart_exp hr]
  funext x
  rw [← hw]
  exact h x

theorem chart_centerA {r : ℝ} (hr : 0 < r) :
    g.centerA c (thresholdChart r) = laplaceA g.generator.scatteringProfile 1 c r := by
  rw [centerA,g.chart_physical_jost c hr,laplaceA_physical _ _ _ hr]

theorem chart_centerB {r : ℝ} (hr : 0 < r) :
    g.centerB c (thresholdChart r) = laplaceB g.generator.scatteringProfile 1 c r := by
  rw [centerB,← (g.rightProper_deriv c (thresholdChart r) 0).deriv,g.chart_physical_jost c hr,
    laplaceB_physical _ _ _ hr]

theorem chart_centerA_limit :
    Tendsto (fun r : ℝ => g.centerA c (thresholdChart r)) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroA c)) := by
  apply ((laplaceA_cont g.generator.scatteringProfile 1 c).continuousAt (x:=0)).tendsto.mono_left
    nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (g.chart_centerA c hr).symm

theorem chart_centerB_limit :
    Tendsto (fun r : ℝ => g.centerB c (thresholdChart r)) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroB c)) := by
  apply ((laplaceB_cont g.generator.scatteringProfile 1 c).continuousAt (x:=0)).tendsto.mono_left
    nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (g.chart_centerB c hr).symm

theorem chart_W_eventually_ne :
    ∀ᶠ r in 𝓝[>] (0:ℝ), g.W c (thresholdChart r) ≠ 0 := by
  filter_upwards [center_eventually_regular g.generator.scatteringProfile 1 c,self_mem_nhdsWithin] with r h hr
  rw [g.W_center,g.chart_centerA c hr,g.chart_centerB c hr]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h.1) h.2

theorem chart_impedance_linear (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-g.zeroB c/g.zeroA c)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-1/(g.zeroA c)^2)) := by
  apply (laplaceImpedance_linear g.generator.scatteringProfile 1 c ha).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [impedance,g.chart_centerA c hr,g.chart_centerB c hr,laplaceImpedance,zeroA,zeroB]

theorem chart_admittance_linear (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.admittance c (thresholdChart r)-g.zeroA c/g.zeroB c)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (1/(g.zeroB c)^2)) := by
  apply (laplaceAdmittance_linear g.generator.scatteringProfile 1 c hb).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [admittance,g.chart_centerA c hr,g.chart_centerB c hr,laplaceAdmittance,zeroA,zeroB]

theorem chart_even_residue (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => (r:ℂ)*g.admittance c (thresholdChart r))
      (𝓝[>] (0:ℝ)) (𝓝 (-(g.zeroA c)^2)) := by
  apply (even_threshold_residue g.generator.scatteringProfile 1 c ha hb).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [admittance,g.chart_centerA c hr,g.chart_centerB c hr,laplaceAdmittance]

theorem chart_odd_residue (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (r:ℂ)*g.impedance c (thresholdChart r))
      (𝓝[>] (0:ℝ)) (𝓝 ((g.zeroB c)^2)) := by
  apply (odd_threshold_residue g.generator.scatteringProfile 1 c ha hb).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [impedance,g.chart_centerA c hr,g.chart_centerB c hr,laplaceImpedance]

theorem chart_center_green_linear (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.green c 0 0 (thresholdChart r)+g.zeroA c/(2*g.zeroB c))/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-1/(2*(g.zeroB c)^2))) := by
  have h := (g.chart_admittance_linear c hb).const_mul (-1/2:ℂ)
  convert h.congr' ?_ using 1
  · ring
  filter_upwards [g.chart_W_eventually_ne c,self_mem_nhdsWithin] with r hw hr
  rw [g.green_center c hw]
  ring

theorem chart_center_green_residue (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => (r:ℂ)*g.green c 0 0 (thresholdChart r))
      (𝓝[>] (0:ℝ)) (𝓝 ((g.zeroA c)^2/2)) := by
  have h := (g.chart_even_residue c ha hb).const_mul (-1/2:ℂ)
  convert h.congr' ?_ using 1
  · ring
  filter_upwards [g.chart_W_eventually_ne c] with r hw
  rw [g.green_center c hw]
  ring

end M15.Normalized.ComplexGeometry.LogGeometry
