import M15_V574G_Incoming

/-! The algebraic outgoing determinant reduction is independent of the
sign of the imaginary part of the frequency. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.AllWave

variable (k : ℂ)

def waveKernel (x y : ℝ) : ℂ := Complex.exp ((Complex.I*k)*(|x-y| : ℝ))

theorem waveKernel_diag (x : ℝ) : (waveKernel k) x x = 1 := by simp [waveKernel]
theorem waveKernel_symm (x y : ℝ) : (waveKernel k) x y = (waveKernel k) y x := by
  rw [waveKernel, waveKernel, abs_sub_comm]

theorem waveKernel_ordered_mul {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (waveKernel k) z x = (waveKernel k) z y * (waveKernel k) y x := by
  unfold waveKernel
  rw [← Complex.exp_add, abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz)),
    abs_of_nonneg (sub_nonneg.mpr hyz), abs_of_nonneg (sub_nonneg.mpr hxy)]
  push_cast
  ring_nf

def waveMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (waveKernel k) (x i) (x j)

theorem det_last_step {n : ℕ} (x : Fin (n+2) → ℝ) (hx : Monotone x) :
    ((waveMatrix k) x).det =
      (1 - (waveKernel k) (x (Fin.last (n+1))) (x (Fin.last n).castSucc)^2) *
      ((waveMatrix k) (fun i : Fin (n+1) => x i.castSucc)).det := by
  let A := (waveMatrix k) x
  let l : Fin (n+2) := Fin.last (n+1)
  let p : Fin (n+2) := (Fin.last n).castSucc
  let a := (waveKernel k) (x l) (x p)
  have hp : p < l := Fin.castSucc_lt_last _
  let C := A.updateRow l (A l + (-a) • A p)
  have hdet : C.det = A.det := Matrix.det_updateRow_add_smul_self A hp.ne' (-a)
  have hzero (j : Fin (n+1)) : C l j.castSucc = 0 := by
    have hjp : j.castSucc ≤ p := by
      change j.val ≤ (Fin.last n).val
      exact Nat.le_of_lt_succ j.isLt
    have h := (waveKernel_ordered_mul k) (hx hjp) (hx hp.le)
    simp only [C, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      A, waveMatrix, a]
    rw [h]
    ring
  have hd : C l l = 1-a^2 := by
    simp only [C, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      A, waveMatrix, waveKernel_diag, a]
    rw [(waveKernel_symm k) (x p) (x l)]
    ring
  have hsub : C.submatrix l.succAbove l.succAbove =
      (waveMatrix k) (fun i : Fin (n+1) => x i.castSucc) := by
    ext i j
    simp only [l, Fin.succAbove_last, Matrix.submatrix_apply, C]
    rw [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
    rfl
  change A.det = (1-a^2) * _
  rw [← hdet, Matrix.det_succ_row C l, Fin.sum_univ_castSucc]
  have hz : (∑ j : Fin (n+1), (-1 : ℂ) ^ (↑l + ↑j.castSucc : ℕ) *
      C l j.castSucc * (C.submatrix l.succAbove j.castSucc.succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero, mul_zero, zero_mul]
  rw [hz, zero_add, hd, hsub]
  have hsign : (-1 : ℂ) ^ (↑l + ↑(Fin.last (n+1)) : ℕ) = 1 := by
    change (-1 : ℂ) ^ ((n+1)+(n+1)) = 1
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul]

theorem wave_det : ∀ (n : ℕ) (x : Fin (n+1) → ℝ), Monotone x →
    ((waveMatrix k) x).det =
      ∏ j : Fin n, (1 - (waveKernel k) (x j.succ) (x j.castSucc)^2) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Matrix.det_fin_one]
    simp [waveMatrix, waveKernel_diag]
  | succ n ih =>
    intro x hx
    rw [(det_last_step k) x hx, ih (fun i : Fin (n+1) => x i.castSucc)
      (fun a b hab => hx (by exact hab)), Fin.prod_univ_castSucc]
    have hl : (Fin.last n).succ = Fin.last (n+1) := by ext; rfl
    rw [hl, mul_comm]
    congr 1

def freeGreen (x y : ℝ) : ℂ := (Complex.I / 2) * (waveKernel k) x y

theorem outgoing_ordered_minors (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : Monotone x) :
    (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det =
      (Complex.I / 2)^(n+1) *
      ∏ j : Fin n, (1 - Complex.exp ((2*Complex.I*k)*
        ((x j.succ - x j.castSucc : ℝ) : ℂ))) := by
  have hM : (Matrix.of fun i j => (freeGreen k) (x i) (x j)) =
      (Complex.I / 2) • (waveMatrix k) x := by ext; rfl
  rw [hM, Matrix.det_smul, Fintype.card_fin, (wave_det k) n x hx]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold waveKernel
  rw [abs_of_nonneg (sub_nonneg.mpr (hx (Fin.castSucc_le_succ j)))]
  rw [pow_two, ← Complex.exp_add]
  congr 2
  ring

def weightedMinor {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det * ∏ j : Fin n, U (x j)

theorem weightedMinor_perm {n : ℕ} (U : ℝ → ℂ) (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    (weightedMinor k) U (x ∘ p) = (weightedMinor k) U x := by
  unfold weightedMinor
  have h : (Matrix.of fun i j => (freeGreen k) ((x ∘ p) i) ((x ∘ p) j)) =
      (Matrix.of fun i j => (freeGreen k) (x i) (x j)).submatrix p p := rfl
  rw [h,Matrix.det_submatrix_equiv_self]
  congr 1
  exact Equiv.prod_comp p (fun i => U (x i))

theorem weightedMinor_collision {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n)
    (hx : ¬ Function.Injective x) : (weightedMinor k) U x = 0 := by
  classical
  unfold weightedMinor
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,he,hne⟩ := hx
  have hd : (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext j₀
    change (freeGreen k) (x i) (x j₀) = (freeGreen k) (x j) (x j₀)
    rw [he]
  rw [hd,zero_mul]

theorem ordered_eq_strict_integral (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) :
    (∫ x in orderedDomain n, weightedMinor k U x ∂productMeasure (n+1) ν) =
    ∫ x in strictChamber (Equiv.refl (Fin (n+1))), (weightedMinor k) U x ∂productMeasure (n+1) ν := by
  rw [← integral_indicator (orderedDomain_measurable n),
    ← integral_indicator (strictChamber_measurable _)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases h : x ∈ orderedDomain n
  · rw [indicator_of_mem h]
    by_cases hi : Function.Injective x
    · have hs : x ∈ strictChamber (Equiv.refl (Fin (n+1))) := by
        change StrictMono x
        intro i j hij
        exact lt_of_le_of_ne (h hij.le) (fun he => hij.ne (hi he))
      rw [indicator_of_mem hs]
    · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := fun hc =>
        hi (strictChamber_injective hc)
      rw [indicator_of_not_mem hn,(weightedMinor_collision k) U x hi]
  · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := by
      intro hc
      apply h
      exact (show StrictMono x from hc).monotone
    rw [indicator_of_not_mem h,indicator_of_not_mem hn]

theorem freeGreen_cont : Continuous (fun q : ℝ × ℝ => (freeGreen k) q.1 q.2) := by
  unfold freeGreen waveKernel
  fun_prop

theorem weightedMinor_cont {n : ℕ} (U : ℝ → ℂ) (hU : Continuous U) :
    Continuous (weightedMinor k (n:=n) U) := by
  unfold weightedMinor
  have hg : Continuous (fun x : TupleSpace n => Matrix.of fun i j => (freeGreen k) (x i) (x j)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : TupleSpace n => (freeGreen k) (x i) (x j))
    have hi : Continuous (fun x : TupleSpace n => x i) := continuous_apply i
    have hj : Continuous (fun x : TupleSpace n => x j) := continuous_apply j
    unfold freeGreen waveKernel
    have hs : Continuous (fun x : TupleSpace n => x i - x j) := hi.sub hj
    have ha : Continuous (fun x : TupleSpace n => |x i - x j|) := hs.abs
    have hc : Continuous (fun x : TupleSpace n => ((|x i - x j| : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ha
    have he : Continuous (fun x : TupleSpace n => (Complex.I*k)*((|x i - x j| : ℝ) : ℂ)) :=
      continuous_const.mul hc
    have hExp : Continuous (fun x : TupleSpace n => Complex.exp ((Complex.I*k)*((|x i - x j| : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp he
    exact continuous_const.mul hExp
  have hd : Continuous (fun x : TupleSpace n => (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det) :=
    Continuous.matrix_det hg
  have hp : Continuous (fun x : TupleSpace n => ∏ j : Fin n, U (x j)) :=
    continuous_finset_prod (f := fun j (x : TupleSpace n) => U (x j)) Finset.univ (fun j _ => hU.comp (continuous_apply j))
  exact hd.mul hp


end M15.Jost522.Fredholm.ComplexWave.AllWave
