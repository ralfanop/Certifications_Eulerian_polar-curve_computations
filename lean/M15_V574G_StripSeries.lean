import M15_V574G_ExponentialBounds

/-! Exact full minors, with absolute factorial convergence, on a negative
imaginary strip whenever the reference measure has exponential moments. -/
noncomputable section
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave

theorem AllWave.orderedMinor_raw (q : ℂ) (n : ℕ) (U : ℝ → ℂ) (x : TupleSpace (n+1))
    (hx : Monotone x) :
    AllWave.weightedMinor q U x = (Complex.I/2)^(n+1)*rawIntegrand n U q x := by
  unfold AllWave.weightedMinor rawIntegrand gapProduct rawGap gapDistance
  rw [AllWave.outgoing_ordered_minors q n x hx]
  simp_rw [max_eq_left (sub_nonneg.mpr (hx (Fin.castSucc_le_succ _)))]
  ring

theorem tupleWeight_perm (b : ℝ) (n : ℕ) (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    tupleWeight b n (x ∘ p) = tupleWeight b n x := by
  exact Equiv.prod_comp p (fun i => expWeight b (x i))

theorem AllWave.minor_strip_bound (q : ℂ) (b : ℝ) (hb : 0 ≤ b) (hq : -b ≤ q.im)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖AllWave.weightedMinor q U x‖ ≤ (1/2)*C^(n+1)*tupleWeight b (n+1) x := by
  rw [← AllWave.weightedMinor_perm q U (Tuple.sort x) x,AllWave.orderedMinor_raw q n U _ (Tuple.monotone_sort x)]
  rw [norm_mul,norm_pow,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  have h := rawIntegrand_strip_bound b hb q hq n U C hC (x ∘ Tuple.sort x)
  rw [tupleWeight_perm] at h
  calc
    _ ≤ (1/2)^(n+1)*(2^n*C^(n+1)*tupleWeight b (n+1) x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [pow_succ]; rw [show (1/2:ℝ)^n* (1/2) * (2^n*C^(n+1)*tupleWeight b (n+1) x) =
        ((1/2)*2)^n*((1/2)*C^(n+1)*tupleWeight b (n+1) x) by rw [mul_pow]; ring]; norm_num

theorem AllWave.minor_integrable (q : ℂ) (b : ℝ) (hb : 0 ≤ b) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    Integrable (AllWave.weightedMinor q (n:=n+1) U) (productMeasure (n+1) ν) := by
  exact ((tupleWeight_integrable b ν hν (n+1)).const_mul ((1/2)*C^(n+1))).mono'
    (AllWave.weightedMinor_cont q U hU).aestronglyMeasurable
    (ae_of_all _ (AllWave.minor_strip_bound q b hb hq n U C hC))

def allPhysicalMinor (q : ℂ) (U : ℝ → ℂ) {n : ℕ} (x : TupleSpace n) : ℂ :=
    (Matrix.of fun i j => outgoingRaw q (x i) (x j)*U (x j)).det

theorem allPhysicalMinor_eq (q : ℂ) (U : ℝ → ℂ) {n : ℕ} (x : TupleSpace n) :
    allPhysicalMinor q U x = AllWave.weightedMinor q (fun x => U x/q) x := by
  unfold allPhysicalMinor AllWave.weightedMinor
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => AllWave.freeGreen q (x i) (x j)
  let w : Fin n → ℂ := fun j => U (x j)/q
  have he : (Matrix.of fun i j => outgoingRaw q (x i) (x j)*U (x j)) =
      Matrix.of fun i j => w j*A i j := by
    ext i j
    change outgoingRaw q (x i) (x j)*U (x j) = (U (x j)/q)*AllWave.freeGreen q (x i) (x j)
    unfold outgoingRaw AllWave.freeGreen AllWave.waveKernel
    ring
  rw [he,Matrix.det_mul_row,mul_comm]

def allPhysicalTerm (q : ℂ) (ν : Measure ℝ) (U : ℝ → ℂ) (n : ℕ) : ℂ :=
    (∫ x, allPhysicalMinor q U x ∂productMeasure (n+1) ν)/((n+1).factorial:ℂ)

theorem frequencyTerm_eq_allPhysicalTerm (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    frequencyTerm n ν U q = allPhysicalTerm q ν U n := by
  unfold allPhysicalTerm
  simp_rw [allPhysicalMinor_eq]
  rw [symmetric_integral_factorial ν (AllWave.weightedMinor q (fun x => U x/q))
    (AllWave.minor_integrable q b hb hq ν hν n _ (hU.div_const _) (C/‖q‖)
      (fun x => by rw [norm_div]; exact div_le_div_of_nonneg_right (hC x) (norm_nonneg _)))
    (AllWave.weightedMinor_perm q _) (AllWave.weightedMinor_collision q _),← AllWave.ordered_eq_strict_integral]
  have hn : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n+1))
  rw [mul_div_cancel_left₀ _ hn]
  unfold frequencyTerm rawOrdered
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  rw [AllWave.orderedMinor_raw q n _ x hx]
  unfold rawIntegrand
  simp_rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : Complex.I/(2*q) = (Complex.I/2)/q := by ring
  rw [he,div_pow]
  ring

theorem allPhysicalTerm_bound (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (_hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    ‖allPhysicalTerm q ν U n‖ ≤ (1/2)*(((C/‖q‖)*(∫ x, expWeight b x ∂ν))^(n+1)/((n+1).factorial:ℝ)) := by
  unfold allPhysicalTerm
  simp_rw [allPhysicalMinor_eq]
  rw [norm_div]
  norm_cast
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  let B := C/‖q‖
  have hB : ∀ x, ‖U x/q‖ ≤ B := fun x => by rw [norm_div]; exact div_le_div_of_nonneg_right (hC x) (norm_nonneg _)
  have hh := (tupleWeight_integrable b ν hν (n+1)).const_mul ((1/2)*B^(n+1))
  have hi := norm_integral_le_of_norm_le hh (ae_of_all _ (AllWave.minor_strip_bound q b hb hq n _ B hB))
  rw [integral_const_mul,tupleWeight_integral] at hi
  have hn : 0 ≤ ((n+1).factorial:ℝ) := by positivity
  have h := div_le_div_of_nonneg_right hi hn
  dsimp [B] at h
  rw [mul_pow]
  convert h using 1; ring

theorem frequencyTerm_strip_bound (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    ‖frequencyTerm n ν U q‖ ≤ (1/2)*(((C/‖q‖)*(∫ x, expWeight b x ∂ν))^(n+1)/((n+1).factorial:ℝ)) := by
  rw [frequencyTerm_eq_allPhysicalTerm b hb q hq ν hν n U hU C hC]
  exact allPhysicalTerm_bound b hb q hq ν hν n U hU C hC

theorem frequencyTerm_strip_summable (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    Summable (fun n => ‖frequencyTerm n ν U q‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => frequencyTerm_strip_bound b hb q hq ν hν n U hU C hC)
  exact ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ((C/‖q‖)*(∫ x, expWeight b x ∂ν)))).mul_left (1/2:ℝ)

theorem frequencyDet_full_strip (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    frequencyDet ν U q = 1+∑' n, allPhysicalTerm q ν U n := by
  unfold frequencyDet
  simp_rw [frequencyTerm_eq_allPhysicalTerm b hb q hq ν hν _ U hU C hC]

end M15.Jost522.Fredholm.ComplexWave
