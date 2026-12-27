import M15_V607K_CompactTransport
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Fixed Cauchy coefficients (defined once, independently of the radius
used for estimates) and a geometric all-order remainder in any smaller
disk. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def fixedTaylor (F : ℂ→E) (m : ℕ) : E :=
  cauchyPowerSeries F 0 1 m (fun _ => 1)

theorem fixedTaylor_radius_independent {F : ℂ→E} (hF : Differentiable ℂ F) {R : ℝ} (hR : 0<R) :
    cauchyPowerSeries F 0 1=cauchyPowerSeries F 0 R := by
  let ρ : NNReal := ⟨R,hR.le⟩
  have h1 := hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)
  have h2 := hF.hasFPowerSeriesOnBall 0 (R:=ρ) (show 0<ρ from hR)
  exact h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt

theorem fixedTaylor_hasSum {F : ℂ→E} (hF : Differentiable ℂ F) (z : ℂ) :
    HasSum (fun n => z^n • fixedTaylor F n) (F z) := by
  have h := (hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasSum
    (y:=z) (by simp)
  rw [zero_add] at h
  exact h.congr_fun (fun n => (series_diagonal _ n z).symm)

theorem fixedTaylor_zero {F : ℂ→E} (hF : Differentiable ℂ F) :
    fixedTaylor F 0=F 0 := by
  have h := fixedTaylor_hasSum hF 0
  have h' : HasSum (fun n => (0:ℂ)^n • fixedTaylor F n) (fixedTaylor F 0) := by
    have hh := hasSum_single (f:=fun n : ℕ => (0:ℂ)^n • fixedTaylor F n) 0
      (fun n hn => by simp [zero_pow hn])
    simpa only [pow_zero,one_smul] using hh
  exact h'.unique h

theorem fixedTaylor_bound {F : ℂ→E} (hF : Differentiable ℂ F) {R A : ℝ}
    (hR : 0<R) (hA : ∀ z, ‖z‖=R → ‖F z‖≤A) (n : ℕ) :
    ‖fixedTaylor F n‖≤A*(R⁻¹)^n := by
  unfold fixedTaylor
  rw [fixedTaylor_radius_independent hF hR]
  have h : ‖cauchyPowerSeries F 0 R n (fun _ => (1:ℂ))‖≤‖cauchyPowerSeries F 0 R n‖ := by
    simpa only [norm_one,Finset.prod_const_one,mul_one] using
      (cauchyPowerSeries F 0 R n).le_opNorm (fun _ => (1:ℂ))
  refine h.trans ((norm_cauchyPowerSeries_le F 0 R n).trans ?_)
  rw [abs_of_pos hR]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : Continuous (fun θ : ℝ => ‖F (circleMap 0 R θ)‖) :=
    (hF.continuous.comp (continuous_circleMap _ _)).norm
  have hi := intervalIntegral.integral_mono_on (μ:=volume) Real.two_pi_pos.le
    (hc.intervalIntegrable 0 (2*Real.pi)) (continuous_const.intervalIntegrable 0 (2*Real.pi))
    (fun θ _ => hA _ (by rw [norm_circleMap_zero,abs_of_pos hR]))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  field_simp [Real.pi_pos.ne']

theorem fixedTaylor_remainder {F : ℂ→E} (hF : Differentiable ℂ F) {R A : ℝ}
    (hR : 0<R) (hA0 : 0≤A) (hA : ∀ z, ‖z‖=R → ‖F z‖≤A)
    {z : ℂ} (hz : ‖z‖/R≤1/2) (N : ℕ) :
    ‖F z-∑ n ∈ Finset.range N,z^n • fixedTaylor F n‖≤2*A*(‖z‖/R)^N := by
  let b := ‖z‖/R
  have hb : 0≤b := by positivity
  have hbb : b≤1/2 := hz
  have hb1 : b<1 := hz.trans_lt (by norm_num)
  let f := fun n : ℕ => z^n • fixedTaylor F n
  have hf := fixedTaylor_hasSum hF z
  have hterm (n : ℕ) : ‖f n‖≤A*b^n := by
    dsimp only [f,b]
    rw [norm_smul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (fixedTaylor_bound hF hR hA n) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv,mul_pow]
    ring
  have hgeom : Summable (fun k : ℕ => A*b^N*(1/2:ℝ)^k) :=
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _
  have htail (k : ℕ) : ‖f (k+N)‖≤A*b^N*(1/2:ℝ)^k := by
    refine (hterm _).trans ?_
    rw [pow_add]
    trans A*((1/2:ℝ)^k*b^N)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (by positivity)) hA0
    · ring_nf; rfl
  have hnorm : Summable (fun k : ℕ => ‖f (k+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hgeom
  have ht := hf.summable.sum_add_tsum_nat_add N
  rw [hf.tsum_eq] at ht
  have he : F z-(∑ k ∈ Finset.range N,f k)=∑' k : ℕ,f (k+N) := by
    rw [← ht]
    abel
  change ‖F z-∑ k ∈ Finset.range N,f k‖≤_
  rw [he]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((Summable.tsum_le_tsum htail hnorm hgeom).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
  change A*b^N*(1-1/2)⁻¹=2*A*b^N
  <;> ring

end M15.Threshold
