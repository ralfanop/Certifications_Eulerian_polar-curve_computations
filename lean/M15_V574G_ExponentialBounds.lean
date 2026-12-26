import M15_V574G_AllWaveMinors
import Mathlib.MeasureTheory.Integral.Pi

/-! On any strict substrip of the exponential-moment strip, the raw
outgoing gaps and all differentiated products admit integrable majorants. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave

def expWeight (b : ℝ) (x : ℝ) := Real.exp (4*b*|x|)
def tupleWeight (b : ℝ) (n : ℕ) (x : TupleSpace n) := ∏ i : Fin n, expWeight b (x i)

theorem expWeight_pos (b x : ℝ) : 0 < expWeight b x := Real.exp_pos _
theorem tupleWeight_pos (b : ℝ) (n : ℕ) (x : TupleSpace n) : 0 < tupleWeight b n x :=
  Finset.prod_pos (fun _ _ => expWeight_pos _ _)

theorem gapDistance_le_abs {n : ℕ} (x : TupleSpace (n+1)) (j : Fin n) :
    gapDistance x j ≤ |x j.succ|+|x j.castSucc| := by
  unfold gapDistance
  exact max_le (le_trans (le_abs_self _) (abs_sub _ _)) (by positivity)

theorem sum_gapDistance_le (n : ℕ) (x : TupleSpace (n+1)) :
    ∑ j : Fin n, gapDistance x j ≤ 2*(∑ i : Fin (n+1), |x i|) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => gapDistance_le_abs x j)
  rw [Finset.sum_add_distrib] at h
  have h1 : (∑ j : Fin n, |x j.succ|) ≤ ∑ i : Fin (n+1), |x i| := by
    rw [Fin.sum_univ_succ]
    linarith [abs_nonneg (x 0)]
  have h2 : (∑ j : Fin n, |x j.castSucc|) ≤ ∑ i : Fin (n+1), |x i| := by
    rw [Fin.sum_univ_castSucc]
    linarith [abs_nonneg (x (Fin.last n))]
  linarith

theorem tupleWeight_exp (b : ℝ) (n : ℕ) (x : TupleSpace n) :
    tupleWeight b n x = Real.exp (4*b*(∑ i : Fin n, |x i|)) := by
  unfold tupleWeight expWeight
  rw [← Real.exp_sum,Finset.mul_sum]

theorem rawGap_strip_bound (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖rawGap q s‖ ≤ 2*Real.exp (2*b*s) := by
  have hnorm : ‖Complex.exp (2*Complex.I*q*(s:ℂ))‖ = Real.exp (-2*q.im*s) := by
    rw [Complex.norm_exp]
    congr 1
    norm_num [Complex.mul_re,Complex.mul_im]
  have h := Real.exp_le_exp.mpr (show -2*q.im*s ≤ 2*b*s by
    nlinarith [mul_nonneg (show 0 ≤ q.im+b by linarith) hs])
  have h1 := Real.one_le_exp (show 0 ≤ 2*b*s by positivity)
  calc
    _ ≤ ‖(1:ℂ)‖+‖Complex.exp (2*Complex.I*q*(s:ℂ))‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_one,hnorm]; linarith

theorem rawGapDeriv_strip_bound (b a : ℝ) (ha : a < b)
    (q : ℂ) (hq : -a ≤ q.im) (s : ℝ) (hs : 0 ≤ s) :
    ‖rawGapDeriv q s‖ ≤ (1/(b-a))*Real.exp (2*b*s) := by
  have hnorm : ‖Complex.exp (2*Complex.I*q*(s:ℂ))‖ = Real.exp (-2*q.im*s) := by
    rw [Complex.norm_exp]
    congr 1
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [rawGapDeriv,norm_mul,norm_neg,norm_mul,norm_mul,Complex.norm_I,
    show ‖(2:ℂ)‖=2 by norm_num,mul_one,Complex.norm_real,Real.norm_of_nonneg hs,hnorm]
  have h1 : Real.exp (-2*q.im*s) ≤ Real.exp (2*a*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ q.im+a by linarith) hs]
  have h2 : 2*(b-a)*s ≤ Real.exp (2*(b-a)*s) := by linarith [Real.add_one_le_exp (2*(b-a)*s)]
  calc
    _ ≤ (2*s)*Real.exp (2*a*s) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1/(b-a))*Real.exp (2*b*s) := by
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (2*a*s))
      rw [← Real.exp_add,show 2*(b-a)*s+2*a*s=2*b*s by ring] at h3
      rw [one_div,mul_comm ((b-a)⁻¹),← div_eq_mul_inv]
      exact (le_div_iff₀ (sub_pos.mpr ha)).mpr (by nlinarith)

theorem exp_gap_product_le (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : TupleSpace (n+1)) :
    ∏ j : Fin n, Real.exp (2*b*gapDistance x j) ≤ tupleWeight b (n+1) x := by
  rw [← Real.exp_sum,tupleWeight_exp,← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (sum_gapDistance_le n x) (show 0 ≤ 2*b by positivity)])

theorem gapProduct_strip_bound (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (n : ℕ) (x : TupleSpace (n+1)) :
    ‖gapProduct n x q‖ ≤ 2^n*tupleWeight b (n+1) x := by
  unfold gapProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ j : Fin n, (2*Real.exp (2*b*gapDistance x j)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => rawGap_strip_bound b hb q hq _ (le_max_right _ _))
    _ = 2^n*(∏ j : Fin n, Real.exp (2*b*gapDistance x j)) := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_gap_product_le b hb n x) (by positivity)

theorem gapProductDeriv_strip_bound (b a : ℝ) (hb : 0 ≤ b) (ha : a < b) (q : ℂ) (hq : -a ≤ q.im)
    (n : ℕ) (x : TupleSpace (n+1)) :
    ‖gapProductDeriv n x q‖ ≤ ((n:ℝ)*2^n*(1/(b-a)))*tupleWeight b (n+1) x := by
  have hba : 0 < b-a := sub_pos.mpr ha
  unfold gapProductDeriv
  calc
    _ ≤ ∑ j : Fin n, ‖(∏ i ∈ Finset.univ.erase j,rawGap q (gapDistance x i)) * rawGapDeriv q (gapDistance x j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (2^n*(1/(b-a)))*tupleWeight b (n+1) x := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_prod]
      have hp : ∏ i ∈ Finset.univ.erase j, ‖rawGap q (gapDistance x i)‖ ≤
          2^n*∏ i ∈ Finset.univ.erase j, Real.exp (2*b*gapDistance x i) := by
        calc
          _ ≤ ∏ i ∈ Finset.univ.erase j, (2*Real.exp (2*b*gapDistance x i)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ =>
              rawGap_strip_bound b hb q (by linarith) _ (le_max_right _ _))
          _ = 2^(Finset.univ.erase j).card * ∏ i ∈ Finset.univ.erase j, Real.exp (2*b*gapDistance x i) := by
            rw [Finset.prod_mul_distrib,Finset.prod_const]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            ((Finset.card_le_card (Finset.erase_subset j Finset.univ)).trans_eq (by simp))) (by positivity)
      have hd := rawGapDeriv_strip_bound b a ha q hq (gapDistance x j) (le_max_right _ _)
      calc
        _ ≤ (2^n*∏ i ∈ Finset.univ.erase j, Real.exp (2*b*gapDistance x i))*
            ((1/(b-a))*Real.exp (2*b*gapDistance x j)) :=
          mul_le_mul hp hd (norm_nonneg _) (by positivity)
        _ = (2^n*(1/(b-a)))*(∏ i : Fin n,Real.exp (2*b*gapDistance x i)) := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_gap_product_le b hb n x) (by positivity)
    _ = _ := by simp; ring

theorem rawIntegrand_strip_bound (b : ℝ) (hb : 0 ≤ b) (q : ℂ) (hq : -b ≤ q.im)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖rawIntegrand n U q x‖ ≤ (2^n*C^(n+1))*tupleWeight b (n+1) x := by
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  unfold rawIntegrand
  rw [norm_mul,norm_prod]
  have hp : ∏ j : Fin (n+1), ‖U (x j)‖ ≤ C^(n+1) := by
    simpa using Finset.prod_le_prod (f:=fun j : Fin (n+1) => ‖U (x j)‖)
      (g:=fun _ => C) (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun _ _ => hC _)
  calc
    _ ≤ (2^n*tupleWeight b (n+1) x)*C^(n+1) :=
      mul_le_mul (gapProduct_strip_bound b hb q hq n x) hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by have hh := tupleWeight_pos b (n+1) x; positivity)
    _ = _ := by ring

theorem rawIntegrandDeriv_strip_bound (b a : ℝ) (hb : 0 ≤ b) (ha : a < b) (q : ℂ) (hq : -a ≤ q.im)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖rawIntegrandDeriv n U q x‖ ≤ (((n:ℝ)*2^n*(1/(b-a)))*C^(n+1))*tupleWeight b (n+1) x := by
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  have hba : 0 < b-a := sub_pos.mpr ha
  unfold rawIntegrandDeriv
  rw [norm_mul,norm_prod]
  have hp : ∏ j : Fin (n+1), ‖U (x j)‖ ≤ C^(n+1) := by
    simpa using Finset.prod_le_prod (f:=fun j : Fin (n+1) => ‖U (x j)‖)
      (g:=fun _ => C) (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun _ _ => hC _)
  calc
    _ ≤ (((n:ℝ)*2^n*(1/(b-a)))*tupleWeight b (n+1) x)*C^(n+1) :=
      mul_le_mul (gapProductDeriv_strip_bound b a hb ha q hq n x) hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by have hh := tupleWeight_pos b (n+1) x; positivity)
    _ = _ := by ring

theorem tupleWeight_integrable (b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (expWeight b) ν) (n : ℕ) :
    Integrable (tupleWeight b n) (productMeasure n ν) := by
  letI : MeasureSpace ℝ := ⟨ν⟩
  exact Integrable.fintype_prod (ι:=Fin n) (f:=fun _ => expWeight b) (fun _ => hν)

theorem tupleWeight_integral (b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    (∫ x, tupleWeight b n x ∂productMeasure n ν) = (∫ x, expWeight b x ∂ν)^n := by
  letI : MeasureSpace ℝ := ⟨ν⟩
  simpa [tupleWeight] using (integral_fintype_prod_eq_pow (Fin n) (expWeight b))

end M15.Jost522.Fredholm.ComplexWave
