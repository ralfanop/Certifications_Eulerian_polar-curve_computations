import M15_V574F_DeterminantGerm
import M15_V574F_FredholmAlternative

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
local notation "H" => Ltwo ν
local notation "Op" => H →L[ℂ] H

def cut (s : Set ℝ) (hs : MeasurableSet s) : Op :=
  weightedMul (s.indicator (fun _ => (1:ℂ)))
    (stronglyMeasurable_const.indicator hs) 1 (fun x => by by_cases h : x ∈ s <;> simp [h])

theorem cut_ae (s : Set ℝ) (hs : MeasurableSet s) (f : H) :
    (fun x => cut ν s hs f x) =ᵐ[ν] s.indicator (fun x => f x) := by
  filter_upwards [weightedMul_ae (s.indicator (fun _ => (1:ℂ)))
    (stronglyMeasurable_const.indicator hs) 1 (fun x => by by_cases h : x ∈ s <;> simp [h]) f] with x hx
  change cut ν s hs f x = _ at hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

theorem cut_norm (s : Set ℝ) (hs : MeasurableSet s) : ‖cut ν s hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (weightedMulL_bound (s.indicator (fun _ => (1:ℂ))) (stronglyMeasurable_const.indicator hs) 1 (fun x => by by_cases h : x ∈ s <;> simp [h]))

theorem cut_add_compl (s : Set ℝ) (hs : MeasurableSet s) :
    cut ν s hs + cut ν sᶜ hs.compl = (1:Op) := by
  ext f
  filter_upwards [cut_ae ν s hs f,cut_ae ν sᶜ hs.compl f,
    Lp.coeFn_add (cut ν s hs f) (cut ν sᶜ hs.compl f)] with x hx hy hz
  change (cut ν s hs f+cut ν sᶜ hs.compl f) x = f x
  rw [hz]; simp only [Pi.add_apply,hx,hy]
  by_cases h : x ∈ s <;> simp [h]

def cutKernel (K : BoundedKernel) (s : Set ℝ) (hs : MeasurableSet s) : BoundedKernel where
  k x y := s.indicator (K.k x) y
  measurable_k := K.measurable_k.indicator (hs.preimage measurable_snd)
  bound := K.bound
  bound_nonneg := K.bound_nonneg
  norm_le x y := by by_cases h : y ∈ s <;> simp [h,K.norm_le,K.bound_nonneg]

theorem cutKernel_op (K : BoundedKernel) (s : Set ℝ) (hs : MeasurableSet s) :
    (cutKernel K s hs).op ν = K.op ν * cut ν s hs := by
  ext f
  filter_upwards [(cutKernel K s hs).toL2 ν |>.operator_ae f,
    K.toL2 ν |>.operator_ae (cut ν s hs f)] with x hx hy
  change (cutKernel K s hs).op ν f x = K.op ν (cut ν s hs f) x
  rw [hx,hy]
  apply integral_congr_ae
  filter_upwards [cut_ae ν s hs f] with y h
  rw [h]
  change s.indicator (K.k x) y * f y = K.k x y * s.indicator (fun x => f x) y
  by_cases he : y ∈ s <;> simp [he]

theorem cutKernel_row_bound (K : BoundedKernel) (s : Set ℝ) (hs : MeasurableSet s) (x : ℝ) :
    ‖((cutKernel K s hs).toL2 ν).row x‖ ≤ Real.sqrt (ν.real s)*K.bound := by
  let L := (cutKernel K s hs).toL2 ν
  have hm : 0 ≤ ν.real s := ENNReal.toReal_nonneg
  have h : ‖L.row x‖^2 = ∫ y, ‖L.k x y‖^2 ∂ν := by
    rw [L2Kernel.row,row_norm_sq]
    simp only [RCLike.norm_conj]
  have hi : Integrable (fun y => ‖L.k x y‖^2) ν :=
    (integrable_const (K.bound^2)).mono' (((cutKernel K s hs).row_meas x).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖‖L.k x y‖^2‖ ≤ K.bound^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((cutKernel K s hs).norm_le x y) 2)
  have hle : ‖L.row x‖^2 ≤ ν.real s*K.bound^2 := by
    rw [h]
    calc
      _ ≤ ∫ y, s.indicator (fun _ => K.bound^2) y ∂ν := by
        apply integral_mono hi ((integrable_const _).indicator hs)
        intro y
        change ‖s.indicator (K.k x) y‖^2 ≤ _
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy,indicator_of_mem hy]
          exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_le x y) 2
        · simp [hy]
      _ = _ := by rw [integral_indicator hs,integral_const]; simp [measureReal_def,mul_comm]
  have he : (Real.sqrt (ν.real s)*K.bound)^2 = ν.real s*K.bound^2 := by
    rw [mul_pow,Real.sq_sqrt hm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) K.bound_nonneg)).mp (hle.trans_eq he.symm)

theorem cutKernel_norm (K : BoundedKernel) (s : Set ℝ) (hs : MeasurableSet s) :
    ‖K.op ν * cut ν s hs‖ ≤ Real.sqrt (ν.real univ)*Real.sqrt (ν.real s)*K.bound := by
  rw [← cutKernel_op ν K s hs]
  let L := (cutKernel K s hs).toL2 ν
  have hm : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  have hKB := K.bound_nonneg
  have hB : 0 ≤ Real.sqrt (ν.real univ)*Real.sqrt (ν.real s)*K.bound := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  let B := Real.sqrt (ν.real s)*K.bound*‖f‖
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hle : ‖L.operator f‖^2 ≤ ν.real univ*B^2 := by
    rw [ltwo_norm_sq,← smul_eq_mul,← integral_const]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide)) (integrable_const _)
    filter_upwards [L.operator_raw_ae f] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) ((L.raw_bound f x).trans
      (mul_le_mul_of_nonneg_right (cutKernel_row_bound ν K s hs x) (norm_nonneg _))) 2
  have he : ν.real univ*B^2 = (Real.sqrt (ν.real univ)*Real.sqrt (ν.real s)*K.bound*‖f‖)^2 := by
    dsimp [B]
    simp only [mul_pow,Real.sq_sqrt hm]; ring
  rw [he] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

theorem tail_mass_right : Tendsto (fun n : ℕ => ν.real (Ioi (n:ℝ))) atTop (𝓝 0) := by
  have hnti : (⋂ n : ℕ, Ioi (n:ℝ)) = (∅ : Set ℝ) := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact (not_lt_of_ge hn.le) (mem_iInter.mp hx n)
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun n : ℕ => (measurableSet_Ioi : MeasurableSet (Ioi (n:ℝ))).nullMeasurableSet)
    (fun a b hab => Ioi_subset_Ioi (by exact_mod_cast hab))
    ⟨0,measure_ne_top ν _⟩
  rw [hnti,measure_empty] at h
  exact ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞) |>.tendsto.comp h

theorem tail_mass_left : Tendsto (fun n : ℕ => ν.real (Iio (-(n:ℝ)))) atTop (𝓝 0) := by
  have hnti : (⋂ n : ℕ, Iio (-(n:ℝ))) = (∅ : Set ℝ) := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    have hh := mem_iInter.mp hx n
    change x < -(n:ℝ) at hh
    linarith
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun n : ℕ => (measurableSet_Iio : MeasurableSet (Iio (-(n:ℝ)))).nullMeasurableSet)
    (fun a b hab => Iio_subset_Iio (neg_le_neg (by exact_mod_cast hab)))
    ⟨0,measure_ne_top ν _⟩
  rw [hnti,measure_empty] at h
  exact ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞) |>.tendsto.comp h

theorem cutKernel_small (K L : BoundedKernel) (d : ℕ → Set ℝ) (hd : ∀ n, MeasurableSet (d n))
    (h : Tendsto (fun n => ν.real (d n)) atTop (𝓝 0)) :
    ∃ n : ℕ, ‖K.op ν*cut ν (d n) (hd n)‖ < 1 ∧ ‖L.op ν*cut ν (d n) (hd n)‖ < 1 := by
  have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hK : Tendsto (fun n => Real.sqrt (ν.real univ)*Real.sqrt (ν.real (d n))*K.bound) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h').mul_const K.bound
  have hL : Tendsto (fun n => Real.sqrt (ν.real univ)*Real.sqrt (ν.real (d n))*L.bound) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h').mul_const L.bound
  have h1 : ∀ᶠ n in atTop, Real.sqrt (ν.real univ)*Real.sqrt (ν.real (d n))*K.bound < 1 := hK (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ n in atTop, Real.sqrt (ν.real univ)*Real.sqrt (ν.real (d n))*L.bound < 1 := hL (gt_mem_nhds zero_lt_one)
  obtain ⟨n,h1,h2⟩ := (h1.and h2).exists
  exact ⟨n,(cutKernel_norm ν K (d n) (hd n)).trans_lt h1,(cutKernel_norm ν L (d n) (hd n)).trans_lt h2⟩

end M15.Jost522.Fredholm.ComplexWave
