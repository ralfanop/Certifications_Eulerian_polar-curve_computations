import M15_V607R_JetAlgebra
import M15_V607R_CausalJetTransfer

/-! Entire exponential expansion in the small causal phase perturbation.
The absolute Taylor remainder is controlled even on an unbounded
spatial interval, by keeping one exponential damping factor outside
the jet. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry

def scaleLogJet {α : Type*} (a : α→ℂ) (Q : ℕ→α→ℂ[X]) (m : ℕ) (x : α) : ℂ[X] :=
  Polynomial.C (a x)*Q m x

theorem scaleLogJet_sum {α : Type*} (a : α→ℂ) (Q : ℕ→α→ℂ[X]) (N : ℕ) (ell : ℝ) (x : α) :
    logJetSum (scaleLogJet a Q) N ell x=a x*logJetSum Q N ell x := by
  simp only [logJetSum,logJetTerm,scaleLogJet,Polynomial.eval_mul,Polynomial.eval_C,Finset.mul_sum,mul_div_assoc]

theorem HasWeightedLogJet.scale {α : Type*} {D : Set α} {w : α→ℝ}
    {a : α→ℂ} {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]} (hw : ∀ x∈D, 1≤w x)
    (ha : WeightedLogBound D w (fun _ => a) 0) (hf : HasWeightedLogJet D w f Q) :
    HasWeightedLogJet D w (fun ell x => a x*f ell x) (scaleLogJet a Q) := by
  intro N
  simpa only [zero_add,scaleLogJet_sum,mul_sub] using ha.mul hw (hf N)

theorem JetAdmissible.scale {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {a : α→ℂ} {Q : ℕ→α→ℂ[X]} (hw : ∀ x∈D, 1≤w x)
    (hma : StronglyMeasurable a) (ha : WeightedLogBound D w (fun _ => a) 0)
    (hQ : JetAdmissible D w Q) : JetAdmissible D w (scaleLogJet a Q) := by
  refine ⟨fun m x => (Polynomial.natDegree_C_mul_le _ _).trans (hQ.1 m x),fun m i => ?_⟩
  simp only [scaleLogJet,Polynomial.coeff_C_mul]
  exact ⟨hma.mul (hQ.2 m i).1,by simpa only [zero_add] using ha.mul hw (hQ.2 m i).2⟩

def powerLogJet {α : Type*} (Q : ℕ→α→ℂ[X]) : ℕ→ℕ→α→ℂ[X]
  | 0 => constantLogJet (fun _ => 1)
  | n+1 => logJetProduct Q (powerLogJet Q n)

theorem powerLogJet_low_zero {α : Type*} (Q : ℕ→α→ℂ[X]) {x : α}
    (hQ : Q 0 x=0) (n m : ℕ) (hm : m<n) : powerLogJet Q n m x=0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    unfold powerLogJet logJetProduct
    apply Finset.sum_eq_zero
    intro t ht
    have h := Finset.mem_antidiagonal.mp ht
    by_cases h0 : t.1=0
    · simp [h0,hQ]
    · rw [ih t.2 (by omega),mul_zero]

theorem weightedBound_one {α : Type*} {D : Set α} {w : α→ℝ} :
    WeightedLogBound D w (fun _ _ => 1) 0 :=
  weightedBound_of_constant (C:=1) (p:=0) zero_le_one (fun _ _ => by simp)

theorem HasWeightedLogJet.pow {α : Type*} {D : Set α} {w : α→ℝ}
    {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]} (hw : ∀ x∈D, 1≤w x)
    (hf : HasWeightedLogJet D w f Q) (n : ℕ) :
    HasWeightedLogJet D w (fun ell x => (f ell x)^n) (powerLogJet Q n) := by
  induction n with
  | zero => simpa only [pow_zero,powerLogJet] using
      (constantLogJet_hasJet (D:=D) (w:=w) (f:=fun _ => 1) weightedBound_one)
  | succ n ih => simpa only [powerLogJet,pow_succ,mul_comm] using hf.mul hw ih

theorem JetAdmissible.pow {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q : ℕ→α→ℂ[X]} (hw : ∀ x∈D, 1≤w x) (hQ : JetAdmissible D w Q) (n : ℕ) :
    JetAdmissible D w (powerLogJet Q n) := by
  induction n with
  | zero => exact constantLogJet_admissible stronglyMeasurable_const weightedBound_one
  | succ n ih => exact hQ.mul hw ih

theorem HasWeightedLogJet.sum {α ι : Type*} {D : Set α} {w : α→ℝ}
    (hw : ∀ x∈D, 1≤w x) (S : Finset ι) (f : ι→ℝ→α→ℂ) (Q : ι→ℕ→α→ℂ[X])
    (h : ∀ i∈S, HasWeightedLogJet D w (f i) (Q i)) :
    HasWeightedLogJet D w (fun ell x => ∑ i∈S,f i ell x) (fun m x => ∑ i∈S,Q i m x) := by
  intro N
  have hh := WeightedLogBound.sum hw S (fun i ell x => f i ell x-logJetSum (Q i) N ell x) (fun i hi => h i hi N)
  have heq : (fun ell x => ∑ i∈S,(f i ell x-logJetSum (Q i) N ell x))=
      fun ell x => (∑ i∈S,f i ell x)-logJetSum (fun m x => ∑ i∈S,Q i m x) N ell x := by
    funext ell x
    simp only [Finset.sum_sub_distrib,logJetSum,logJetTerm,Polynomial.eval_finset_sum,Finset.sum_div]
    rw [Finset.sum_comm (s:=S)]
  rwa [heq] at hh

theorem JetAdmissible.sum {α ι : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    (hw : ∀ x∈D, 1≤w x) (S : Finset ι) (Q : ι→ℕ→α→ℂ[X])
    (h : ∀ i∈S, JetAdmissible D w (Q i)) :
    JetAdmissible D w (fun m x => ∑ i∈S,Q i m x) := by
  refine ⟨fun m x => ?_,fun m j => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1 m x
  · simp only [Polynomial.finset_sum_coeff]
    exact ⟨Finset.stronglyMeasurable_sum _ fun i hi => ((h i hi).2 m j).1,
      WeightedLogBound.sum hw S _ fun i hi => ((h i hi).2 m j).2⟩

def exponentialLogJet {α : Type*} (d : α→ℝ) (Q : ℕ→α→ℂ[X]) (m : ℕ) (x : α) : ℂ[X] :=
  ∑ n ∈ Finset.range (m+1),scaleLogJet (fun a => (Real.exp (-d a):ℂ)/(n.factorial:ℂ))
    (powerLogJet Q n) m x

theorem damped_exponentialTaylor_bound (z : ℂ) (d : ℝ) (hd : ‖z‖≤d) (N : ℕ) :
    ‖(Real.exp (-d):ℂ)*(Complex.exp z-∑ i ∈ Finset.range N,z^i/(i.factorial:ℂ))‖≤‖z‖^N := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z N
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [show Real.exp (-d)*(‖z‖^N*Real.exp ‖z‖)=‖z‖^N*Real.exp (-d+‖z‖) by rw [Real.exp_add]; ring]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (Real.exp_le_one_iff.mpr (by linarith))

theorem exponentialScale_bound {α : Type*} {D : Set α} {w : α→ℝ} (d : α→ℝ)
    (hd : ∀ x∈D, 0≤d x) (n : ℕ) :
    WeightedLogBound D w (fun _ a => (Real.exp (-d a):ℂ)/(n.factorial:ℂ)) 0 := by
  refine weightedBound_of_constant (C:=1) (p:=0) zero_le_one ?_
  intro a ha
  rw [pow_zero,mul_one,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_natCast]
  have hn : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact (div_le_one (zero_lt_one.trans_le hn)).mpr ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hd a ha))).trans hn)

theorem exponentialScale_meas {α : Type*} [MeasurableSpace α] {d : α→ℝ}
    (hd : Measurable d) (n : ℕ) : StronglyMeasurable (fun a => (Real.exp (-d a):ℂ)/(n.factorial:ℂ)) := by
  simp only [div_eq_mul_inv]
  exact ((Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp hd.neg)).stronglyMeasurable).mul stronglyMeasurable_const

theorem exponentialLogJet_admissible {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {d : α→ℝ} (hw : ∀ x∈D, 1≤w x) (hd : ∀ x∈D, 0≤d x) (hdm : Measurable d)
    {Q : ℕ→α→ℂ[X]} (hQ : JetAdmissible D w Q) :
    JetAdmissible D w (exponentialLogJet d Q) := by
  have H (n : ℕ) := (hQ.pow hw n).scale hw (exponentialScale_meas hdm n) (exponentialScale_bound d hd n)
  exact ⟨fun m x => (JetAdmissible.sum hw (Finset.range (m+1)) _ (fun i _ => H i)).1 m x,
    fun m i => (JetAdmissible.sum hw (Finset.range (m+1)) _ (fun j _ => H j)).2 m i⟩

theorem exponentialLogJet_sum_coherence {α : Type*} (d : α→ℝ)
    (Q : ℕ→α→ℂ[X]) {x : α} (hQ : Q 0 x=0) (N : ℕ) (ell : ℝ) :
    logJetSum (exponentialLogJet d Q) N ell x=
      logJetSum (fun m a => ∑ i ∈ Finset.range N,scaleLogJet
        (fun a => (Real.exp (-d a):ℂ)/(i.factorial:ℂ)) (powerLogJet Q i) m a) N ell x := by
  unfold logJetSum
  apply Finset.sum_congr rfl
  intro m hm
  unfold logJetTerm exponentialLogJet
  congr 2
  apply Finset.sum_subset (Finset.range_subset.mpr (Finset.mem_range.mp hm))
  intro i hi hni
  have hmi : m < i := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hni
  simp only [scaleLogJet,powerLogJet_low_zero Q hQ i m hmi,mul_zero]

theorem HasWeightedLogJet.dampedExp {α : Type*} {D : Set α} {w : α→ℝ}
    {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]} {d : α→ℝ}
    (hw : ∀ x∈D, 1≤w x) (hd : ∀ x∈D, 0≤d x)
    (hf : HasWeightedLogJet D w f Q) (hQ : ∀ x∈D, Q 0 x=0)
    (hsmall : ∀ᶠ ell in atTop, ∀ x∈D, ‖f ell x‖≤d x) :
    HasWeightedLogJet D w (fun ell x => (Real.exp (-d x):ℂ)*Complex.exp (f ell x)) (exponentialLogJet d Q) := by
  have hf1 : WeightedLogBound D w f 1 := by
    apply (hf 1).congrOn
    exact Eventually.of_forall fun ell x hx => by simp [logJetSum,logJetTerm,hQ x hx]
  have hp (n : ℕ) : WeightedLogBound D w (fun ell x => (f ell x)^n) n := by
    induction n with
    | zero => simpa only [pow_zero] using (weightedBound_one (D:=D) (w:=w))
    | succ n ih => simpa only [pow_succ] using ih.mul hw hf1
  intro N
  let a := fun (i : ℕ) (x : α) => (Real.exp (-d x):ℂ)/(i.factorial:ℂ)
  let g := fun ell x => ∑ i ∈ Finset.range N,a i x*(f ell x)^i
  let P := fun m x => ∑ i ∈ Finset.range N,scaleLogJet (a i) (powerLogJet Q i) m x
  have happrox : HasWeightedLogJet D w g P :=
    HasWeightedLogJet.sum hw (Finset.range N) _ _ fun i _ => (hf.pow hw i).scale hw (exponentialScale_bound d hd i)
  have hr : WeightedLogBound D w (fun ell x => (Real.exp (-d x):ℂ)*Complex.exp (f ell x)-g ell x) N := by
    obtain ⟨C,p,hC,hb⟩ := hp N
    refine ⟨C,p,hC,?_⟩
    filter_upwards [hb,hsmall] with ell hb hsmall
    intro x hx
    have hh := damped_exponentialTaylor_bound (f ell x) (d x) (hsmall x hx) N
    have heq : (Real.exp (-d x):ℂ)*Complex.exp (f ell x)-g ell x=
      (Real.exp (-d x):ℂ)*(Complex.exp (f ell x)-∑ i ∈ Finset.range N,(f ell x)^i/(i.factorial:ℂ)) := by
      unfold g a
      rw [mul_sub,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq]
    exact hh.trans (by simpa only [norm_pow] using hb x hx)
  apply (hr.add hw (happrox N)).congrOn
  exact Eventually.of_forall fun ell x hx => by
    rw [exponentialLogJet_sum_coherence d Q (hQ x hx) N ell]
    ring

end M15.Normalized.ComplexGeometry
