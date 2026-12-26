import M15_V590P_MixedWronskian

noncomputable section
set_option maxHeartbeats 950000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.SpatialContinuation

def laplaceA (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :=
  rightData 0 base σ c 0 (laplaceWave r)

def laplaceB (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :=
  momentumData 0 base σ c 0 (laplaceWave r)

theorem laplaceA_cont (base : Profile) (σ : ℝ) (c : ℂ) :
    Continuous (laplaceA base σ c) := (rightData_cont 0 base σ c 0).comp laplaceWave_cont

theorem laplaceB_cont (base : Profile) (σ : ℝ) (c : ℂ) :
    Continuous (laplaceB base σ c) := (momentumData_cont 0 base σ c 0).comp laplaceWave_cont

theorem laplaceA_zero (base : Profile) (σ : ℝ) (c : ℂ) :
    laplaceA base σ c 0 = rightZero base σ c 0 := by
  rw [laplaceA,laplaceWave_zero,rightData_zero _ _ _ _ le_rfl]

theorem laplaceB_zero (base : Profile) (σ : ℝ) (c : ℂ) :
    laplaceB base σ c 0 = deriv (rightZero base σ c) 0 := by
  rw [laplaceB,laplaceWave_zero,momentumData_zero _ _ _ _ le_rfl]

theorem laplaceA_physical (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    laplaceA base σ c r = rightJost (positiveWave r hr) base σ c 0 :=
  rightData_agrees 0 base σ c le_rfl (positiveWave r hr)

theorem laplaceB_physical (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    laplaceB base σ c r = deriv (rightJost (positiveWave r hr) base σ c) 0 :=
  momentumData_agrees 0 base σ c le_rfl (positiveWave r hr)

def laplaceCross (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :=
  laplaceA base σ c 0*laplaceB base σ c r-laplaceB base σ c 0*laplaceA base σ c r

theorem laplaceCross_integral (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    laplaceCross base σ c r = -(r:ℂ)^2*(∫ x in Ioi (0:ℝ), laplaceProduct base σ c r x) := by
  rw [laplaceCross,laplaceA_zero,laplaceB_zero,laplaceA_physical base σ c hr,laplaceB_physical base σ c hr]
  exact mixedWronskian_integral base σ c hr

theorem laplaceCross_linear (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => laplaceCross base σ c r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  apply (abel_unscaled_limit base σ c).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [laplaceCross_integral base σ c hr]
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

def laplaceImpedance (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :=
  laplaceB base σ c r/laplaceA base σ c r

def laplaceAdmittance (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :=
  laplaceA base σ c r/laplaceB base σ c r

theorem laplaceA_eventually_ne (base : Profile) (σ : ℝ) (c : ℂ)
    (h : laplaceA base σ c 0 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceA base σ c r ≠ 0 :=
  ((laplaceA_cont base σ c).continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem laplaceB_eventually_ne (base : Profile) (σ : ℝ) (c : ℂ)
    (h : laplaceB base σ c 0 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceB base σ c r ≠ 0 :=
  ((laplaceB_cont base σ c).continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem laplaceImpedance_linear (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 ≠ 0) :
    Tendsto (fun r : ℝ => (laplaceImpedance base σ c r-laplaceImpedance base σ c 0)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-1/(laplaceA base σ c 0)^2)) := by
  have hh : Tendsto (fun r : ℝ => laplaceA base σ c 0 * laplaceA base σ c r)
      (𝓝[>] (0:ℝ)) (𝓝 (laplaceA base σ c 0 * laplaceA base σ c 0)) :=
    (((laplaceA_cont base σ c).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have h := (laplaceCross_linear base σ c).div hh (mul_ne_zero ha ha)
  rw [← pow_two] at h
  apply h.congr'
  filter_upwards [laplaceA_eventually_ne base σ c ha,self_mem_nhdsWithin] with r hrA hr
  unfold laplaceCross laplaceImpedance
  field_simp [ha,hrA,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

theorem laplaceAdmittance_linear (base : Profile) (σ : ℝ) (c : ℂ)
    (hb : laplaceB base σ c 0 ≠ 0) :
    Tendsto (fun r : ℝ => (laplaceAdmittance base σ c r-laplaceAdmittance base σ c 0)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (1/(laplaceB base σ c 0)^2)) := by
  have hh : Tendsto (fun r : ℝ => laplaceB base σ c 0 * laplaceB base σ c r)
      (𝓝[>] (0:ℝ)) (𝓝 (laplaceB base σ c 0 * laplaceB base σ c 0)) :=
    (((laplaceB_cont base σ c).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have h := (laplaceCross_linear base σ c).neg.div hh (mul_ne_zero hb hb)
  rw [neg_neg,← pow_two] at h
  apply h.congr'
  filter_upwards [laplaceB_eventually_ne base σ c hb,self_mem_nhdsWithin] with r hrB hr
  unfold laplaceCross laplaceAdmittance
  field_simp [hb,hrB,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

theorem laplace_center_nonzero_state (base : Profile) (σ : ℝ) (c : ℂ) :
    laplaceA base σ c 0 ≠ 0 ∨ laplaceB base σ c 0 ≠ 0 := by
  rw [laplaceA_zero,laplaceB_zero]
  exact threshold_center_nonzero_state base σ c

end M15.Threshold
