import M15_V607R_TranslatedLayers

/-! A polynomial-growth logarithmic jet calculus. The spatial exponent may
increase with order, but the inverse and iterated logarithmic coefficients
are fixed before the frequency is evaluated. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def logRate (ell : ℝ) : ℝ := Real.log ell/ell

theorem logRate_eventual_unit : ∀ᶠ ell : ℝ in atTop, 0≤logRate ell ∧ logRate ell≤1 := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with ell he
  have he0 := (Real.exp_pos 1).trans_le he
  have hl : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  exact ⟨by unfold logRate; positivity,(div_le_iff₀ he0).mpr
    ((Real.log_le_sub_one_of_pos he0).trans (by linarith))⟩

def WeightedLogBound {α : Type*} (D : Set α) (w : α→ℝ)
    (f : ℝ→α→ℂ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, 0≤C ∧ ∀ᶠ ell : ℝ in atTop, ∀ a∈D,
    ‖f ell a‖≤C*(logRate ell)^N*(w a)^p

namespace WeightedLogBound
variable {α : Type*} {D : Set α} {w : α→ℝ} {f g : ℝ→α→ℂ} {N M : ℕ}

theorem zero (N : ℕ) : WeightedLogBound D w (fun _ _ => 0) N := by
  refine ⟨0,0,le_rfl,Eventually.of_forall fun ell a ha => ?_⟩
  simp

theorem neg (hf : WeightedLogBound D w f N) : WeightedLogBound D w (fun ell a => -f ell a) N := by
  obtain ⟨C,p,hC,h⟩ := hf
  exact ⟨C,p,hC,h.mono fun ell he a ha => by simpa only [norm_neg] using he a ha⟩

theorem add (hw : ∀ a∈D, 1≤w a) (hf : WeightedLogBound D w f N)
    (hg : WeightedLogBound D w g N) : WeightedLogBound D w (fun ell a => f ell a+g ell a) N := by
  obtain ⟨C,p,hC,hf⟩ := hf
  obtain ⟨K,q,hK,hg⟩ := hg
  refine ⟨C+K,p+q,add_nonneg hC hK,?_⟩
  filter_upwards [hf,hg,logRate_eventual_unit] with ell hf hg he
  intro a ha
  have hp := pow_le_pow_right₀ (hw a ha) (Nat.le_add_right p q)
  have hq := pow_le_pow_right₀ (hw a ha) (Nat.le_add_left q p)
  refine (norm_add_le _ _).trans ((add_le_add (hf a ha) (hg a ha)).trans ?_)
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg hC (pow_nonneg he.1 _))) (mul_le_mul_of_nonneg_left hq (mul_nonneg hK (pow_nonneg he.1 _)))

theorem sub (hw : ∀ a∈D, 1≤w a) (hf : WeightedLogBound D w f N)
    (hg : WeightedLogBound D w g N) : WeightedLogBound D w (fun ell a => f ell a-g ell a) N := by
  simpa only [sub_eq_add_neg] using hf.add hw hg.neg

theorem mul (hw : ∀ a∈D, 1≤w a) (hf : WeightedLogBound D w f N)
    (hg : WeightedLogBound D w g M) : WeightedLogBound D w (fun ell a => f ell a*g ell a) (N+M) := by
  obtain ⟨C,p,hC,hf⟩ := hf
  obtain ⟨K,q,hK,hg⟩ := hg
  refine ⟨C*K,p+q,mul_nonneg hC hK,?_⟩
  filter_upwards [hf,hg,logRate_eventual_unit] with ell hf hg he
  intro a ha
  rw [norm_mul]
  exact (mul_le_mul (hf a ha) (hg a ha) (norm_nonneg _) (mul_nonneg (mul_nonneg hC (pow_nonneg he.1 _)) (pow_nonneg (zero_le_one.trans (hw a ha)) _))).trans_eq (by
    rw [pow_add,pow_add]; ring)

theorem weaken (hw : ∀ a∈D, 1≤w a) (hm : M≤N)
    (hf : WeightedLogBound D w f N) : WeightedLogBound D w f M := by
  obtain ⟨C,p,hC,hf⟩ := hf
  refine ⟨C,p,hC,?_⟩
  filter_upwards [hf,logRate_eventual_unit] with ell hf he
  intro a ha
  exact (hf a ha).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1 he.2 hm) hC)
    (by have := hw a ha; positivity))

theorem sum {ι : Type*} (hw : ∀ a∈D, 1≤w a) (S : Finset ι)
    (F : ι→ℝ→α→ℂ) (h : ∀ i∈S, WeightedLogBound D w (F i) N) :
    WeightedLogBound D w (fun ell a => ∑ i∈S,F i ell a) N := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (D:=D) (w:=w) N)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hw (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WeightedLogBound

def logJetTerm {α : Type*} (Q : ℕ→α→ℂ[X]) (m : ℕ) (ell : ℝ) (a : α) : ℂ :=
  (Q m a).eval (Real.log ell:ℂ)/(ell:ℂ)^m

def logJetSum {α : Type*} (Q : ℕ→α→ℂ[X]) (N : ℕ) (ell : ℝ) (a : α) : ℂ :=
  ∑ m ∈ Finset.range N,logJetTerm Q m ell a

def HasWeightedLogJet {α : Type*} (D : Set α) (w : α→ℝ) (f : ℝ→α→ℂ)
    (Q : ℕ→α→ℂ[X]) : Prop :=
  ∀ N : ℕ, WeightedLogBound D w (fun ell a => f ell a-logJetSum Q N ell a) N

namespace HasWeightedLogJet
variable {α : Type*} {D : Set α} {w : α→ℝ} {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]}

theorem bound (h : HasWeightedLogJet D w f Q) : WeightedLogBound D w f 0 := by
  simpa only [logJetSum,Finset.range_zero,Finset.sum_empty,sub_zero] using h 0

theorem term (hw : ∀ a∈D, 1≤w a) (h : HasWeightedLogJet D w f Q) (N : ℕ) :
    WeightedLogBound D w (logJetTerm Q N) N := by
  have hh := (h N).sub hw ((h (N+1)).weaken hw (Nat.le_succ N))
  have he : (fun ell a => (f ell a-logJetSum Q N ell a)-(f ell a-logJetSum Q (N+1) ell a))=
      logJetTerm Q N := by
    funext ell a
    unfold logJetSum
    rw [Finset.sum_range_succ]
    ring
  rwa [he] at hh

theorem scalar_layers (h : HasWeightedLogJet D w f Q) {a : α} (ha : a∈D) :
    HasLogLayers (fun ell => f ell a) (fun m => Q m a) := by
  intro N
  obtain ⟨C,p,hC,hb⟩ := h (N+1)
  have ht : Tendsto (fun ell : ℝ => ell^N*(Real.log ell/ell)^(N+1)) atTop (𝓝 0) := by
    have H' : Tendsto (fun ell : ℝ => Real.log ell^(N+1)/ell) atTop (𝓝 0) := by
      simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (N+1) one_ne_zero
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
    rw [div_pow,pow_succ]
    field_simp [he.ne'] <;> ring
  have H := ht.const_mul (C*(w a)^p)
  simp only [mul_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he; positivity
  · filter_upwards [hb,eventually_ge_atTop (0:ℝ)] with ell he he0
    exact (mul_le_mul_of_nonneg_left (he a ha) (pow_nonneg he0 N)).trans_eq (by
      unfold logRate; ring)

end HasWeightedLogJet

theorem triangular_convolution {A : Type*} [Semiring A] (a b : ℕ→A) (N : ℕ) :
    (∑ m ∈ Finset.range N,∑ t ∈ Finset.antidiagonal m,a t.1*b t.2)=
      ∑ i ∈ Finset.range N,a i*(∑ j ∈ Finset.range (N-i),b j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_succ]
    have he : ∀ i∈Finset.range N, (N+1-i)=(N-i)+1 := by
      intro i hi; have := Finset.mem_range.mp hi; omega
    have hsum : (∑ i ∈ Finset.range N, a i*(∑ j ∈ Finset.range (N+1-i),b j)) =
        (∑ i ∈ Finset.range N,a i*(∑ j ∈ Finset.range (N-i),b j))+
        ∑ i ∈ Finset.range N,a i*b (N-i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i hi,Finset.sum_range_succ,mul_add]
    rw [Finset.sum_range_succ,hsum]
    simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self]
    ac_rfl

def logJetProduct {α : Type*} (Q P : ℕ→α→ℂ[X]) (m : ℕ) (a : α) : ℂ[X] :=
  ∑ t ∈ Finset.antidiagonal m,Q t.1 a*P t.2 a

theorem logJetProduct_degree {α : Type*} {Q P : ℕ→α→ℂ[X]}
    (hQ : ∀ m a, (Q m a).natDegree≤m) (hP : ∀ m a, (P m a).natDegree≤m) (m : ℕ) (a : α) :
    (logJetProduct Q P m a).natDegree≤m := by
  unfold logJetProduct
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t ht
  exact Polynomial.natDegree_mul_le.trans ((add_le_add (hQ _ _) (hP _ _)).trans_eq (Finset.mem_antidiagonal.mp ht))

theorem logJetProduct_term {α : Type*} (Q P : ℕ→α→ℂ[X]) (m : ℕ) (ell : ℝ) (a : α) :
    logJetTerm (logJetProduct Q P) m ell a=
      ∑ t ∈ Finset.antidiagonal m,logJetTerm Q t.1 ell a*logJetTerm P t.2 ell a := by
  unfold logJetTerm logJetProduct
  rw [Polynomial.eval_finset_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Polynomial.eval_mul,← Finset.mem_antidiagonal.mp ht,pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

theorem logJetProduct_sum {α : Type*} (Q P : ℕ→α→ℂ[X]) (N : ℕ) (ell : ℝ) (a : α) :
    logJetSum (logJetProduct Q P) N ell a=
      ∑ i ∈ Finset.range N,logJetTerm Q i ell a*logJetSum P (N-i) ell a := by
  unfold logJetSum
  simp_rw [logJetProduct_term]
  exact triangular_convolution (fun m => logJetTerm Q m ell a) (fun m => logJetTerm P m ell a) N

theorem logJetProduct_remainder {α : Type*} (Q P : ℕ→α→ℂ[X]) (N : ℕ)
    (ell : ℝ) (a : α) (f g : ℂ) :
    f*g-logJetSum (logJetProduct Q P) N ell a=
      (f-logJetSum Q N ell a)*g+
      ∑ i ∈ Finset.range N,logJetTerm Q i ell a*(g-logJetSum P (N-i) ell a) := by
  rw [logJetProduct_sum]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  unfold logJetSum
  ring

theorem HasWeightedLogJet.mul {α : Type*} {D : Set α} {w : α→ℝ}
    {f g : ℝ→α→ℂ} {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hf : HasWeightedLogJet D w f Q) (hg : HasWeightedLogJet D w g P) :
    HasWeightedLogJet D w (fun ell a => f ell a*g ell a) (logJetProduct Q P) := by
  intro N
  have h1 := (hf N).mul hw hg.bound
  rw [Nat.add_zero] at h1
  have h2 : WeightedLogBound D w (fun ell a =>
      ∑ i ∈ Finset.range N,logJetTerm Q i ell a*(g ell a-logJetSum P (N-i) ell a)) N := by
    apply WeightedLogBound.sum hw
    intro i hi
    have h := (hf.term hw i).mul hw (hg (N-i))
    rwa [Nat.add_sub_of_le (Finset.mem_range.mp hi).le] at h
  have he := h1.add hw h2
  simpa only [logJetProduct_remainder] using he

end M15.Normalized.ComplexGeometry
