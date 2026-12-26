import M15_V574E_PhysicalMinors
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphy in the wave number itself, on the open upper half-plane.
Derivatives are dominated on each small disc separated from the real axis.
The complex frequency is not merely an additional algebraic parameter. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

def upperHalf : Set ℂ := {q | 0 < q.im}

theorem upperHalf_open : IsOpen upperHalf :=
    isOpen_lt continuous_const Complex.continuous_im

theorem upperHalf_nonzero {q : ℂ} (h : q ∈ upperHalf) : q ≠ 0 := by
  intro he
  change 0 < q.im at h
  rw [he,Complex.zero_im] at h
  linarith

def openWave (q : ℂ) (h : q ∈ upperHalf) : UpperWave :=
    ⟨q,le_of_lt h,upperHalf_nonzero h⟩

def rawGap (q : ℂ) (s : ℝ) : ℂ :=
    1-Complex.exp (2*Complex.I*q*(s:ℂ))

def rawGapDeriv (q : ℂ) (s : ℝ) : ℂ :=
    -(2*Complex.I*(s:ℂ))*Complex.exp (2*Complex.I*q*(s:ℂ))

theorem rawGap_deriv (q : ℂ) (s : ℝ) :
    HasDerivAt (fun w => rawGap w s) (rawGapDeriv q s) q := by
  unfold rawGap rawGapDeriv
  have h := (((hasDerivAt_id q).const_mul (2*Complex.I)).mul_const (s:ℂ)).cexp
  convert (hasDerivAt_const q (1:ℂ)).sub h using 1
  simp only [id_eq]
  ring

theorem rawGap_bound (q : ℂ) (hq : q ∈ upperHalf) (s : ℝ) (hs : 0 ≤ s) :
    ‖rawGap q s‖ ≤ 2 :=
  gap_norm_le_two (openWave q hq) s hs

theorem rawGapDeriv_bound (δ : ℝ) (hδ : 0 < δ) (q : ℂ) (hq : δ ≤ q.im) (s : ℝ) (hs : 0 ≤ s) :
    ‖rawGapDeriv q s‖ ≤ 1/δ := by
  have hexp : ‖Complex.exp (2*Complex.I*q*(s:ℂ))‖ = Real.exp (-2*q.im*s) := by
    rw [Complex.norm_exp]
    congr 1
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [rawGapDeriv,norm_mul,norm_neg,norm_mul,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num,
    mul_one,Complex.norm_real,Real.norm_of_nonneg hs,hexp]
  have hm : Real.exp (-2*q.im*s) ≤ Real.exp (-2*δ*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hs]
  have h1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*s by positivity)
  have hu : 2*δ*s ≤ Real.exp (2*δ*s) := by
    linarith [Real.add_one_le_exp (2*δ*s)]
  have h2 := mul_le_mul_of_nonneg_right hu (Real.exp_nonneg (-2*δ*s))
  have he : Real.exp (2*δ*s)*Real.exp (-2*δ*s)=1 := by
    rw [← Real.exp_add,show 2*δ*s + -2*δ*s=0 by ring,Real.exp_zero]
  rw [he] at h2
  apply (le_div_iff₀ hδ).mpr
  nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]

def gapDistance {n : ℕ} (x : TupleSpace (n+1)) (j : Fin n) : ℝ :=
    max (x j.succ-x j.castSucc) 0

def gapProduct (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) : ℂ :=
    ∏ j : Fin n, rawGap q (gapDistance x j)

def gapProductDeriv (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) : ℂ :=
    ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j,rawGap q (gapDistance x i)) * rawGapDeriv q (gapDistance x j)

theorem gapProduct_deriv (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) :
    HasDerivAt (gapProduct n x) (gapProductDeriv n x q) q := by
  simpa only [gapProduct,gapProductDeriv,smul_eq_mul] using
    (HasDerivAt.finset_prod (u := (Finset.univ : Finset (Fin n))) (fun j _ => rawGap_deriv q (gapDistance x j)))

theorem gapProductDeriv_bound (δ : ℝ) (hδ : 0 < δ) (q : ℂ) (hq : δ ≤ q.im) (n : ℕ) (x : TupleSpace (n+1)) :
    ‖gapProductDeriv n x q‖ ≤ (n:ℝ)*2^n*(1/δ) := by
  have hq' : q ∈ upperHalf := lt_of_lt_of_le hδ hq
  unfold gapProductDeriv
  calc
    _ ≤ ∑ j : Fin n, ‖(∏ i ∈ Finset.univ.erase j,rawGap q (gapDistance x i)) * rawGapDeriv q (gapDistance x j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (2:ℝ)^n*(1/δ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_prod]
      apply mul_le_mul ?_ (rawGapDeriv_bound δ hδ q hq _ (le_max_right _ _)) (norm_nonneg _) (by positivity)
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, (2:ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => rawGap_bound q hq' _ (le_max_right _ _))
        _ = 2^(Finset.univ.erase j).card := by simp
        _ ≤ 2^n := by
          apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          exact (Finset.card_le_card (Finset.erase_subset j Finset.univ)).trans_eq (by simp)
    _ = _ := by simp; ring

def rawIntegrand (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) : ℂ :=
    gapProduct n x q * (∏ j : Fin (n+1), U (x j))

def rawIntegrandDeriv (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) : ℂ :=
    gapProductDeriv n x q * (∏ j : Fin (n+1), U (x j))

theorem rawIntegrand_deriv (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) :
    HasDerivAt (fun w => rawIntegrand n U w x) (rawIntegrandDeriv n U q x) q :=
  (gapProduct_deriv n x q).mul_const _

theorem rawIntegrand_cont (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (q : ℂ) :
    Continuous (rawIntegrand n U q) := by
  unfold rawIntegrand gapProduct rawGap gapDistance
  fun_prop

theorem rawIntegrandDeriv_cont (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (q : ℂ) :
    Continuous (rawIntegrandDeriv n U q) := by
  unfold rawIntegrandDeriv gapProductDeriv rawGap rawGapDeriv gapDistance
  fun_prop

theorem rawIntegrand_bound (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
    (q : ℂ) (hq : q ∈ upperHalf) (x : TupleSpace (n+1)) :
    ‖rawIntegrand n U q x‖ ≤ 2^n*C^(n+1) := by
  unfold rawIntegrand gapProduct
  rw [norm_mul,norm_prod,norm_prod]
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  apply mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · simpa using Finset.prod_le_prod (f:=fun j : Fin n => ‖rawGap q (gapDistance x j)‖)
      (g:=fun _ => (2:ℝ)) (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun _ _ => rawGap_bound q hq _ (le_max_right _ _))
  · simpa using Finset.prod_le_prod (f:=fun j : Fin (n+1) => ‖U (x j)‖)
      (g:=fun _ => C) (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun _ _ => hC _)

theorem rawIntegrandDeriv_bound (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
    (δ : ℝ) (hδ : 0 < δ) (q : ℂ) (hq : δ ≤ q.im) (x : TupleSpace (n+1)) :
    ‖rawIntegrandDeriv n U q x‖ ≤ ((n:ℝ)*2^n*(1/δ))*C^(n+1) := by
  unfold rawIntegrandDeriv
  rw [norm_mul,norm_prod]
  apply mul_le_mul (gapProductDeriv_bound δ hδ q hq n x) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  simpa using Finset.prod_le_prod (f:=fun j : Fin (n+1) => ‖U (x j)‖)
      (g:=fun _ => C) (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun _ _ => hC _)

def rawOrdered (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    ∫ x in orderedDomain n, rawIntegrand n U q x ∂productMeasure (n+1) ν

theorem wave_im_ball {q w : ℂ} (_hq : q ∈ upperHalf) (hw : w ∈ Metric.ball q (q.im/2)) :
    q.im/2 ≤ w.im := by
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w-q)
  rw [Complex.sub_im] at h
  linarith [neg_abs_le (w.im-q.im)]

theorem rawOrdered_holomorphic (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (rawOrdered n ν U) upperHalf := by
  intro q hq
  let μ := (productMeasure (n+1) ν).restrict (orderedDomain n)
  let δ := q.im/2
  have hδ : 0 < δ := by exact div_pos hq (by norm_num)
  have hF_int : Integrable (rawIntegrand n U q) μ :=
    (integrable_const ((2:ℝ)^n*C^(n+1))).mono' (rawIntegrand_cont n U hU q).aestronglyMeasurable
      (ae_of_all _ (rawIntegrand_bound n U C hC q hq))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀:=q)
      (F:=rawIntegrand n U) (F':=rawIntegrandDeriv n U)
      (bound:=fun _ => ((n:ℝ)*2^n*(1/δ))*C^(n+1)) hδ
      (Filter.Eventually.of_forall fun w => (rawIntegrand_cont n U hU w).aestronglyMeasurable)
      hF_int (rawIntegrandDeriv_cont n U hU q).aestronglyMeasurable
      (ae_of_all _ fun x w hw => rawIntegrandDeriv_bound n U C hC δ hδ w (wave_im_ball hq hw) x)
      (integrable_const _) (ae_of_all _ fun x w _ => rawIntegrand_deriv n U w x)
  exact hh.2.differentiableAt.differentiableWithinAt

def frequencyTerm (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    (Complex.I/(2*q))^(n+1)*rawOrdered n ν U q

theorem frequencyTerm_eq (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (q : ℂ) (hq : q ∈ upperHalf) :
    frequencyTerm n ν U q = fullFredholmTerm (openWave q hq) n ν (fun x => U x/q) := by
  rw [fullFredholm_eq_ordered (openWave q hq) n ν _ (hU.div_const _) (C/‖q‖)
    (fun x => by rw [norm_div]; exact div_le_div_of_nonneg_right (hC x) (norm_nonneg _)),jost_pais_ordered_term]
  unfold frequencyTerm rawOrdered volterraOrderedTerm
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  have hx' : Monotone x := hx
  change (Complex.I/(2*q))^(n+1)*rawIntegrand n U q x =
      (Complex.I/2)^(n+1)*(∏ j : Fin n, (1-Complex.exp ((2*Complex.I*(openWave q hq).q)*((x j.succ-x j.castSucc : ℝ):ℂ))))*
      ∏ j : Fin (n+1), U (x j)/q
  unfold rawIntegrand gapProduct rawGap gapDistance
  simp_rw [max_eq_left (sub_nonneg.mpr (hx' (Fin.castSucc_le_succ _))),Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : Complex.I/(2*q) = (Complex.I/2)/q := by ring
  rw [he,div_pow]
  simp only [openWave]
  ring

theorem frequencyTerm_holomorphic (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (frequencyTerm n ν U) upperHalf := by
  intro q hq
  have hq0 := upperHalf_nonzero hq
  have hh : DifferentiableAt ℂ (fun w : ℂ => (Complex.I/(2*w))^(n+1)) q :=
    ((differentiableAt_const _).div ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) q).const_mul 2) (mul_ne_zero (by norm_num) hq0)).pow _
  exact hh.differentiableWithinAt.mul (rawOrdered_holomorphic n ν U hU C hC q hq)

def frequencyDet (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    1+∑' n : ℕ, frequencyTerm n ν U q

theorem frequencyDet_holomorphic (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (frequencyDet ν U) upperHalf := by
  intro q hq
  let δ := q.im/2
  have hδ : 0 < δ := div_pos hq (by norm_num)
  let B := C/δ
  let a : ℕ → ℝ := fun n => (1/2)*((B*ν.real univ)^(n+1)/((n+1).factorial:ℝ))
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  have ha : Summable a := ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (B*ν.real univ))).mul_left (1/2:ℝ)
  have hb (w : ℂ) (hw : w ∈ Metric.ball q δ) : w ∈ upperHalf := lt_of_lt_of_le hδ (wave_im_ball hq hw)
  have hterm (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball q δ) : ‖frequencyTerm n ν U w‖ ≤ a n := by
    rw [frequencyTerm_eq n ν U hU C hC w (hb w hw)]
    have hnorm : δ ≤ ‖w‖ := (wave_im_ball hq hw).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hwB (x : ℝ) : ‖U x/w‖ ≤ B := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right (hC x) (norm_nonneg _)).trans (div_le_div_of_nonneg_left hC0 hδ hnorm)
    rw [fullFredholm_eq_ordered (openWave w (hb w hw)) n ν _ (hU.div_const _) B hwB]
    exact orderedTerm_bound (openWave w (hb w hw)) n ν _ B hwB
  have hd := Complex.differentiableOn_tsum_of_summable_norm ha
    (fun n => (frequencyTerm_holomorphic n ν U hU C hC).mono (fun w hw => hb w hw)) Metric.isOpen_ball hterm
  have hsum := hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  exact ((differentiableAt_const (1:ℂ)).add hsum).differentiableWithinAt

theorem frequencyDet_eq (base : Profile) (σ : ℝ) (z q : ℂ) (hq : q ∈ upperHalf) :
    frequencyDet base.measure (couplingWeight base σ z) q = determinant (openWave q hq) base σ z := by
  unfold frequencyDet determinant minorDet
  congr 1
  apply tsum_congr
  intro n
  exact frequencyTerm_eq n base.measure _ (couplingWeight_cont base σ z) _ (couplingWeight_norm base σ z) q hq

theorem physical_frequency_holomorphic (base : Profile) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (frequencyDet base.measure (couplingWeight base σ z)) upperHalf :=
  frequencyDet_holomorphic base.measure _ (couplingWeight_cont base σ z) _ (couplingWeight_norm base σ z)

end M15.Jost522.Fredholm.ComplexWave
