import M15_V607S_CentralRadialError
import M15_V607S_CentralRecurrence

/-! Mixed radial and logarithmic remainder of the actual central zero
energy parity frame. The arrays are frequency-independent and use one
fixed central normalization. The positive-energy arrays are separately
determined by the exact central Volterra recurrence. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def centralMixedSector (v : State) (m L : ℕ) (ell : ℝ) : State :=
  (logJetSum (g.centralRadialProfile c v m).1.array L ell 1,
    logJetSum (g.centralRadialProfile c v m).2.array L ell 1)

theorem centralMixedSector_error (v : State) (m L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ ell : ℝ in atTop,
      ‖g.centralRadialValue c v m ell 1-g.centralMixedSector c v m L ell‖≤C*logRate ell^L := by
  obtain ⟨A,p,hA,h₁⟩ := (g.centralRadialProfile c v m).1.jet L
  obtain ⟨B,q,hB,h₂⟩ := (g.centralRadialProfile c v m).2.jet L
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂,logRate_eventual_unit] with ell h₁ h₂ hl
  have h₁' := h₁ 1 (by norm_num : (1:ℝ)∈Ici 1)
  have h₂' := h₂ 1 (by norm_num : (1:ℝ)∈Ici 1)
  simp only [id_eq,one_pow,mul_one] at h₁' h₂'
  change max ‖(g.centralRadialProfile c v m).1.value ell 1-
      logJetSum (g.centralRadialProfile c v m).1.array L ell 1‖
    ‖(g.centralRadialProfile c v m).2.value ell 1-
      logJetSum (g.centralRadialProfile c v m).2.array L ell 1‖≤_
  exact max_le (h₁'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hl.1 _)))
    (h₂'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hl.1 _)))

def centralMixedSum (v : State) (N L : ℕ) (ell : ℝ) : State :=
  ∑ m ∈ Finset.range N,logRadialPower ell 1 m • g.centralMixedSector c v m L ell

theorem centralRadialTrunc_as_sum (v : State) (N : ℕ) (ell s : ℝ) :
    g.centralRadialTrunc c v N ell s=
      ∑ m ∈ Finset.range N,logRadialPower ell s m • g.centralRadialValue c v m ell s := by
  apply Prod.ext
  · simp [centralRadialTrunc,scalarRadialSum,Prod.fst_sum,Prod.smul_fst,smul_eq_mul]
  · simp [centralRadialTrunc,scalarRadialSum,Prod.snd_sum,Prod.smul_snd,smul_eq_mul]

theorem centralMixed_all_orders (v : State) (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∃ D : ℕ→ℝ, (∀ m, 0≤D m) ∧ ∀ᶠ ell : ℝ in atTop,
      ‖g.innerFrame c v 0 (Real.exp ell)-g.centralMixedSum c v N L ell‖≤
        C*(Real.exp (-ell))^N+∑ m ∈ Finset.range N,D m*(Real.exp (-ell))^m*logRate ell^L := by
  obtain ⟨C,hC,h⟩ := g.centralRadial_all_orders c v N
  choose D hD hd using fun m => g.centralMixedSector_error c v m L
  refine ⟨C,hC,D,hD,?_⟩
  have hb : ∀ᶠ ell : ℝ in atTop, ∀ m∈Finset.range N,
      ‖g.centralRadialValue c v m ell 1-g.centralMixedSector c v m L ell‖≤D m*logRate ell^L :=
    (Finset.eventually_all (Finset.range N)).mpr fun m _ => hd m
  filter_upwards [hb,eventually_ge_atTop (0:ℝ),logRate_eventual_unit] with ell hb he hl
  have H := h ell he 1 (by norm_num)
  have hframe : g.centralLogFrame c v ell 1=g.innerFrame c v 0 (Real.exp ell) := by simp [centralLogFrame]
  rw [hframe] at H
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.centralRadialTrunc c v N ell 1) _).trans
    (add_le_add H ?_)
  rw [g.centralRadialTrunc_as_sum]
  unfold centralMixedSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
  rw [← smul_sub,norm_smul]
  refine (mul_le_mul (logRadialPower_bound (by norm_num : 1≤(1:ℝ)) m)
    (hb m hm) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Both center-normalized parity columns, with the same choice of
absolute arrays at every radial and logarithmic cutoff. -/
theorem centralParity_mixed_all_orders (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∃ D : ℕ→ℝ, (∀ m, 0≤D m) ∧ ∀ᶠ ell : ℝ in atTop,
      ∀ v ∈ ({(1,0),(0,1)} : Finset State),
      ‖g.innerFrame c v 0 (Real.exp ell)-g.centralMixedSum c v N L ell‖≤
        C*(Real.exp (-ell))^N+∑ m ∈ Finset.range N,D m*(Real.exp (-ell))^m*logRate ell^L := by
  obtain ⟨A,hA,F,hF,h₁⟩ := g.centralMixed_all_orders c (1,0) N L
  obtain ⟨B,hB,G,hG,h₂⟩ := g.centralMixed_all_orders c (0,1) N L
  refine ⟨max A B,hA.trans (le_max_left _ _),fun m => max (F m) (G m),
    fun m => (hF m).trans (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂,logRate_eventual_unit] with ell h₁ h₂ hl
  intro v hv
  have hbound (C : ℝ) (D : ℕ→ℝ) (hC : C≤max A B) (hD : ∀ m, D m≤max (F m) (G m)) :
      C*(Real.exp (-ell))^N+∑ m ∈ Finset.range N,D m*(Real.exp (-ell))^m*logRate ell^L≤
        max A B*(Real.exp (-ell))^N+∑ m ∈ Finset.range N,max (F m) (G m)*(Real.exp (-ell))^m*logRate ell^L :=
    add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
      (Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hD m) (by positivity)) (pow_nonneg hl.1 _)))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact h₁.trans (hbound A F (le_max_left _ _) (fun _ => le_max_left _ _))
  · exact h₂.trans (hbound B G (le_max_right _ _) (fun _ => le_max_right _ _))

end M15.Normalized.ComplexGeometry.LogGeometry
