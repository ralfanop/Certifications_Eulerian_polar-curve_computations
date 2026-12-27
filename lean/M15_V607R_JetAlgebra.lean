import M15_V607R_JetAdmissibility

/-! Coherent algebraic manipulations of logarithmic jets, with spatial
pullback and coefficient admissibility. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry

theorem WeightedLogBound.pullback {α β : Type*} {D : Set α} {E : Set β}
    {w : α→ℝ} {v : β→ℝ} {f : ℝ→α→ℂ} {N : ℕ} (φ : β→α)
    (hφ : ∀ b∈E, φ b∈D) (hw : ∀ b∈E, 0≤w (φ b) ∧ w (φ b)≤v b)
    (h : WeightedLogBound D w f N) : WeightedLogBound E v (fun ell b => f ell (φ b)) N := by
  obtain ⟨C,p,hC,hb⟩ := h
  refine ⟨C,p,hC,?_⟩
  filter_upwards [hb,logRate_eventual_unit] with ell hb he
  intro b hb'
  exact (hb (φ b) (hφ b hb')).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hw b hb').1 (hw b hb').2 _) (mul_nonneg hC (pow_nonneg he.1 _)))

def constantLogJet {α : Type*} (f : α→ℂ) (m : ℕ) (a : α) : ℂ[X] :=
  if m=0 then Polynomial.C (f a) else 0

theorem constantLogJet_sum {α : Type*} (f : α→ℂ) (N : ℕ) (hN : N≠0) (ell : ℝ) (a : α) :
    logJetSum (constantLogJet f) N ell a=f a := by
  unfold logJetSum
  rw [Finset.sum_eq_single 0]
  · simp [logJetTerm,constantLogJet]
  · intro m hm hn
    simp [logJetTerm,constantLogJet,hn]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN))).elim

theorem constantLogJet_hasJet {α : Type*} {D : Set α} {w : α→ℝ} {f : α→ℂ}
    (h : WeightedLogBound D w (fun _ => f) 0) :
    HasWeightedLogJet D w (fun _ => f) (constantLogJet f) := by
  intro N
  by_cases hN : N=0
  · subst N
    simpa [logJetSum] using h
  · simpa only [constantLogJet_sum f N hN,sub_self] using (WeightedLogBound.zero (D:=D) (w:=w) N)

theorem constantLogJet_admissible {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {f : α→ℂ} (hm : StronglyMeasurable f) (h : WeightedLogBound D w (fun _ => f) 0) :
    JetAdmissible D w (constantLogJet f) := by
  refine ⟨fun m a => ?_,fun m i => ?_⟩
  · by_cases h0 : m=0 <;> simp [constantLogJet,h0]
  · by_cases h0 : m=0
    · simp only [constantLogJet,h0,if_pos]
      by_cases hi : i=0
      · simp only [hi,Polynomial.coeff_C_zero]; exact ⟨hm,h⟩
      · simp only [Polynomial.coeff_C,hi,if_false]; exact ⟨stronglyMeasurable_const,WeightedLogBound.zero _⟩
    · simp only [constantLogJet,h0,if_false,Polynomial.coeff_zero]
      exact ⟨stronglyMeasurable_const,WeightedLogBound.zero _⟩

theorem HasWeightedLogJet.add {α : Type*} {D : Set α} {w : α→ℝ}
    {f g : ℝ→α→ℂ} {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hf : HasWeightedLogJet D w f Q) (hg : HasWeightedLogJet D w g P) :
    HasWeightedLogJet D w (fun ell a => f ell a+g ell a) (fun m a => Q m a+P m a) := by
  intro N
  have hh := (hf N).add hw (hg N)
  have he : (fun ell a => f ell a+g ell a-logJetSum (fun m a => Q m a+P m a) N ell a)=
      fun ell a => (f ell a-logJetSum Q N ell a)+(g ell a-logJetSum P N ell a) := by
    funext ell a
    simp only [logJetSum,logJetTerm,Polynomial.eval_add,add_div,Finset.sum_add_distrib]
    ring
  rwa [he]

theorem HasWeightedLogJet.neg {α : Type*} {D : Set α} {w : α→ℝ}
    {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]} (hf : HasWeightedLogJet D w f Q) :
    HasWeightedLogJet D w (fun ell a => -f ell a) (fun m a => -Q m a) := by
  intro N
  have H := (hf N).neg
  have he : (fun ell a => -f ell a-logJetSum (fun m a => -Q m a) N ell a)=
      fun ell a => -(f ell a-logJetSum Q N ell a) := by
    funext ell a
    simp only [logJetSum,logJetTerm,Polynomial.eval_neg,neg_div,Finset.sum_neg_distrib]
    ring
  rwa [he]

theorem HasWeightedLogJet.sub {α : Type*} {D : Set α} {w : α→ℝ}
    {f g : ℝ→α→ℂ} {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hf : HasWeightedLogJet D w f Q) (hg : HasWeightedLogJet D w g P) :
    HasWeightedLogJet D w (fun ell a => f ell a-g ell a) (fun m a => Q m a-P m a) := by
  simpa only [sub_eq_add_neg] using hf.add hw hg.neg

theorem JetAdmissible.add {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hQ : JetAdmissible D w Q) (hP : JetAdmissible D w P) :
    JetAdmissible D w (fun m a => Q m a+P m a) := by
  refine ⟨fun m a => Polynomial.natDegree_add_le_of_degree_le (hQ.1 m a) (hP.1 m a),fun m i => ?_⟩
  simp only [Polynomial.coeff_add]
  exact ⟨(hQ.2 m i).1.add (hP.2 m i).1,(hQ.2 m i).2.add hw (hP.2 m i).2⟩

theorem JetAdmissible.neg {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q : ℕ→α→ℂ[X]} (hQ : JetAdmissible D w Q) :
    JetAdmissible D w (fun m a => -Q m a) := by
  refine ⟨fun m a => by simpa only [Polynomial.natDegree_neg] using hQ.1 m a,fun m i => ?_⟩
  simp only [Polynomial.coeff_neg]
  exact ⟨(hQ.2 m i).1.neg,(hQ.2 m i).2.neg⟩

theorem JetAdmissible.sub {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hQ : JetAdmissible D w Q) (hP : JetAdmissible D w P) :
    JetAdmissible D w (fun m a => Q m a-P m a) := by
  simpa only [sub_eq_add_neg] using hQ.add hw hP.neg

theorem HasWeightedLogJet.pullback {α β : Type*} {D : Set α} {E : Set β}
    {w : α→ℝ} {v : β→ℝ} {f : ℝ→α→ℂ} {Q : ℕ→α→ℂ[X]} (φ : β→α)
    (hφ : ∀ b∈E, φ b∈D) (hw : ∀ b∈E, 0≤w (φ b) ∧ w (φ b)≤v b)
    (h : HasWeightedLogJet D w f Q) :
    HasWeightedLogJet E v (fun ell b => f ell (φ b)) (fun m b => Q m (φ b)) :=
  by
    intro N
    let F := fun ell a => f ell a-logJetSum Q N ell a
    have hF : WeightedLogBound D w F N := h N
    have h' := WeightedLogBound.pullback (D:=D) (E:=E) (w:=w) (v:=v) (f:=F) (N:=N) φ hφ hw hF
    exact h' 

theorem JetAdmissible.pullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {D : Set α} {E : Set β} {w : α→ℝ} {v : β→ℝ} {Q : ℕ→α→ℂ[X]} (φ : β→α)
    (hφm : Measurable φ) (hφ : ∀ b∈E, φ b∈D) (hw : ∀ b∈E, 0≤w (φ b) ∧ w (φ b)≤v b)
    (h : JetAdmissible D w Q) :
    JetAdmissible E v (fun m b => Q m (φ b)) :=
  by
    refine ⟨fun m b => h.1 m (φ b),fun m i => ?_⟩
    have hm : StronglyMeasurable (fun a => (Q m a).coeff i) := (h.2 m i).1
    let F := fun (_ : ℝ) (a : α) => (Q m a).coeff i
    have hF : WeightedLogBound D w F 0 := (h.2 m i).2
    have h' := WeightedLogBound.pullback (D:=D) (E:=E) (w:=w) (v:=v) (f:=F) (N:=0) φ hφ hw hF
    exact ⟨(hm.measurable.comp hφm).stronglyMeasurable,h'⟩

end M15.Normalized.ComplexGeometry
