import M15_V590P_ConcreteThreshold

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold

theorem energy_core_flat {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => (f (-(r:ℂ)^2)-f 0)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : HasDerivAt (fun r : ℝ => -(r:ℂ)^2) 0 0 := by
    have h₁ : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := by
      exact (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ)))
    simpa [pow_two] using (h₁.mul h₁).neg
  have hh := hf.differentiableAt.hasDerivAt
  have hh' : HasDerivAt (fun r : ℝ => f (-(r:ℂ)^2)) 0 0 := by
    have he : -(↑(0:ℝ):ℂ)^2=0 := by norm_num
    rw [← he] at hh
    simpa [Function.comp_def] using hh.comp (0:ℝ) h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hh').mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ ({0}ᶜ : Set ℝ) from fun r hr => ne_of_gt hr))
  convert ht using 1
  funext r
  rw [slope_def_module,sub_zero,Complex.real_smul,Complex.ofReal_inv]
  simp [div_eq_mul_inv,mul_comm]

theorem ratio_product_linear {F G : ℝ → ℂ} {a b α β : ℂ}
    (ha : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    (hF : Tendsto (fun r => (F r-a)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 α))
    (hG : Tendsto (fun r => (G r-b)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun r => (F r*G r-a*b)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (α*b+a*β)) := by
  have h := (hF.mul_const b).add (ha.mul hG)
  apply h.congr
  intro r
  change (F r-a)/(r:ℂ)*b+F r*((G r-b)/(r:ℂ)) = _
  ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem chart_energy_core_limit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => f (energy (thresholdChart r))) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  have hc : Continuous (fun r : ℝ => -(r:ℂ)^2) :=
    (Complex.continuous_ofReal.pow 2).neg
  have h := hf.continuousAt.tendsto.comp (show Tendsto (fun r : ℝ => -(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 0) by
    simpa using (hc.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [thresholdChart_energy hr]

theorem chart_energy_core_flat {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => (f (energy (thresholdChart r))-f 0)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (energy_core_flat hf).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [thresholdChart_energy hr]

theorem chart_impedance_limit (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => g.impedance c (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 (g.zeroB c/g.zeroA c)) :=
  (g.chart_centerB_limit c).div (g.chart_centerA_limit c) ha

theorem chart_admittance_limit (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => g.admittance c (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 (g.zeroA c/g.zeroB c)) :=
  (g.chart_centerA_limit c).div (g.chart_centerB_limit c) hb

def regularZeroGreen (x y : ℝ) :=
  g.crossCore c 0 x y+(g.zeroA c/g.zeroB c)*g.evenCore c 0 x y+
    (g.zeroB c/g.zeroA c)*g.oddCore c 0 x y

def regularLinearGreen (x y : ℝ) :=
  g.evenCore c 0 x y/(g.zeroB c)^2-g.oddCore c 0 x y/(g.zeroA c)^2

theorem regular_chart_green_limit (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0) (x y : ℝ) :
    Tendsto (fun r : ℝ => g.green c x y (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 (g.regularZeroGreen c x y)) := by
  have hC := chart_energy_core_limit (g.crossCore_analytic c x y 0 (mem_univ _))
  have hE := chart_energy_core_limit (g.evenCore_analytic c x y 0 (mem_univ _))
  have hO := chart_energy_core_limit (g.oddCore_analytic c x y 0 (mem_univ _))
  apply ((hC.add ((g.chart_admittance_limit c hb).mul hE)).add ((g.chart_impedance_limit c ha).mul hO)).congr'
  filter_upwards [g.chart_W_eventually_ne c] with r hr
  exact (g.projective_green c hr x y).symm

theorem regular_chart_green_linear (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0) (x y : ℝ) :
    Tendsto (fun r : ℝ => (g.green c x y (thresholdChart r)-g.regularZeroGreen c x y)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (g.regularLinearGreen c x y)) := by
  have hC := chart_energy_core_flat (g.crossCore_analytic c x y 0 (mem_univ _))
  have hE := ratio_product_linear (g.chart_admittance_limit c hb) (g.chart_admittance_linear c hb)
    (chart_energy_core_flat (g.evenCore_analytic c x y 0 (mem_univ _)))
  have hO := ratio_product_linear (g.chart_impedance_limit c ha) (g.chart_impedance_linear c ha)
    (chart_energy_core_flat (g.oddCore_analytic c x y 0 (mem_univ _)))
  have h := (hC.add hE).add hO
  have he : (0+(1/(g.zeroB c)^2*g.evenCore c 0 x y+(g.zeroA c/g.zeroB c)*0)+
        (-1/(g.zeroA c)^2*g.oddCore c 0 x y+(g.zeroB c/g.zeroA c)*0)) = g.regularLinearGreen c x y := by
    unfold regularLinearGreen
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [g.chart_W_eventually_ne c] with r hr
  rw [g.projective_green c hr,regularZeroGreen]
  ring

theorem even_chart_green_residue (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) (x y : ℝ) :
    Tendsto (fun r : ℝ => (r:ℂ)*g.green c x y (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 (-(g.zeroA c)^2*g.evenCore c 0 x y)) := by
  have hr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hC := hr.mul (chart_energy_core_limit (g.crossCore_analytic c x y 0 (mem_univ _)))
  have hE := (g.chart_even_residue c ha hb).mul (chart_energy_core_limit (g.evenCore_analytic c x y 0 (mem_univ _)))
  have hO := (hr.mul (g.chart_impedance_limit c ha)).mul (chart_energy_core_limit (g.oddCore_analytic c x y 0 (mem_univ _)))
  have h := (hC.add hE).add hO
  simp only [zero_mul,zero_add,add_zero] at h
  apply h.congr'
  filter_upwards [g.chart_W_eventually_ne c] with r hw
  rw [g.projective_green c hw]
  ring

theorem odd_chart_green_residue (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) (x y : ℝ) :
    Tendsto (fun r : ℝ => (r:ℂ)*g.green c x y (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 ((g.zeroB c)^2*g.oddCore c 0 x y)) := by
  have hr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hC := hr.mul (chart_energy_core_limit (g.crossCore_analytic c x y 0 (mem_univ _)))
  have hE := (hr.mul (g.chart_admittance_limit c hb)).mul (chart_energy_core_limit (g.evenCore_analytic c x y 0 (mem_univ _)))
  have hO := (g.chart_odd_residue c ha hb).mul (chart_energy_core_limit (g.oddCore_analytic c x y 0 (mem_univ _)))
  have h := (hC.add hE).add hO
  simp only [zero_mul,zero_add,add_zero] at h
  apply h.congr'
  filter_upwards [g.chart_W_eventually_ne c] with r hw
  rw [g.projective_green c hw]
  ring

end M15.Normalized.ComplexGeometry.LogGeometry
