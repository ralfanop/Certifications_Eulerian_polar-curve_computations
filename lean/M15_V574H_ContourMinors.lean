import M15_V574G_StripHolomorphic

/-! Exact outgoing free Green minors on an ordered complex exterior contour.
The order is that of the real contour parameter, never a complex modulus. -/
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.Contour

variable (F : ℝ → ℂ) (k : ℂ)

def displacement (x y : ℝ) : ℂ := F (max x y) - F (min x y)

theorem displacement_ordered {x y : ℝ} (h : x ≤ y) :
    displacement F x y = F y - F x := by simp [displacement,max_eq_right h,min_eq_left h]

theorem displacement_symm (x y : ℝ) : displacement F x y = displacement F y x := by
  simp [displacement,max_comm,min_comm]

theorem displacement_diag (x : ℝ) : displacement F x x = 0 := by simp [displacement]

def waveKernel (x y : ℝ) : ℂ := Complex.exp ((Complex.I*k)*displacement F x y)

theorem waveKernel_diag (x : ℝ) : (waveKernel F k) x x = 1 := by simp [waveKernel,displacement_diag]
theorem waveKernel_symm (x y : ℝ) : (waveKernel F k) x y = (waveKernel F k) y x := by
  rw [waveKernel, waveKernel, displacement_symm F x y]

theorem waveKernel_ordered_mul {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (waveKernel F k) z x = (waveKernel F k) z y * (waveKernel F k) y x := by
  unfold waveKernel
  rw [displacement_symm F z x, displacement_symm F z y, displacement_symm F y x,
      displacement_ordered F (hxy.trans hyz), displacement_ordered F hyz,
      displacement_ordered F hxy, ← Complex.exp_add]
  congr 1
  ring

def waveMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (waveKernel F k) (x i) (x j)

theorem det_last_step {n : ℕ} (x : Fin (n+2) → ℝ) (hx : Monotone x) :
    ((waveMatrix F k) x).det =
      (1 - (waveKernel F k) (x (Fin.last (n+1))) (x (Fin.last n).castSucc)^2) *
      ((waveMatrix F k) (fun i : Fin (n+1) => x i.castSucc)).det := by
  let A := (waveMatrix F k) x
  let l : Fin (n+2) := Fin.last (n+1)
  let p : Fin (n+2) := (Fin.last n).castSucc
  let a := (waveKernel F k) (x l) (x p)
  have hp : p < l := Fin.castSucc_lt_last _
  let C := A.updateRow l (A l + (-a) • A p)
  have hdet : C.det = A.det := Matrix.det_updateRow_add_smul_self A hp.ne' (-a)
  have hzero (j : Fin (n+1)) : C l j.castSucc = 0 := by
    have hjp : j.castSucc ≤ p := by
      change j.val ≤ (Fin.last n).val
      exact Nat.le_of_lt_succ j.isLt
    have h := (waveKernel_ordered_mul F k) (hx hjp) (hx hp.le)
    simp only [C, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      A, waveMatrix, a]
    rw [h]
    ring
  have hd : C l l = 1-a^2 := by
    simp only [C, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      A, waveMatrix, waveKernel_diag, a]
    rw [(waveKernel_symm F k) (x p) (x l)]
    ring
  have hsub : C.submatrix l.succAbove l.succAbove =
      (waveMatrix F k) (fun i : Fin (n+1) => x i.castSucc) := by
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
    ((waveMatrix F k) x).det =
      ∏ j : Fin n, (1 - (waveKernel F k) (x j.succ) (x j.castSucc)^2) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Matrix.det_fin_one]
    simp [waveMatrix, waveKernel_diag]
  | succ n ih =>
    intro x hx
    rw [(det_last_step F k) x hx, ih (fun i : Fin (n+1) => x i.castSucc)
      (fun a b hab => hx (by exact hab)), Fin.prod_univ_castSucc]
    have hl : (Fin.last n).succ = Fin.last (n+1) := by ext; rfl
    rw [hl, mul_comm]
    congr 1

def freeGreen (x y : ℝ) : ℂ := (Complex.I / 2) * (waveKernel F k) x y

theorem outgoing_ordered_minors (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : Monotone x) :
    (Matrix.of fun i j => (freeGreen F k) (x i) (x j)).det =
      (Complex.I / 2)^(n+1) *
      ∏ j : Fin n, (1 - Complex.exp ((2*Complex.I*k)*
        (F (x j.succ) - F (x j.castSucc)))) := by
  have hM : (Matrix.of fun i j => (freeGreen F k) (x i) (x j)) =
      (Complex.I / 2) • (waveMatrix F k) x := by ext; rfl
  rw [hM, Matrix.det_smul, Fintype.card_fin, (wave_det F k) n x hx]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold waveKernel
  rw [displacement_symm F (x j.succ) (x j.castSucc),
    displacement_ordered F (hx (Fin.castSucc_le_succ j))]
  rw [pow_two, ← Complex.exp_add]
  congr 2
  ring

def weightedMinor {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => (freeGreen F k) (x i) (x j)).det * ∏ j : Fin n, U (x j)

theorem weightedMinor_perm {n : ℕ} (U : ℝ → ℂ) (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    (weightedMinor F k) U (x ∘ p) = (weightedMinor F k) U x := by
  unfold weightedMinor
  have h : (Matrix.of fun i j => (freeGreen F k) ((x ∘ p) i) ((x ∘ p) j)) =
      (Matrix.of fun i j => (freeGreen F k) (x i) (x j)).submatrix p p := rfl
  rw [h,Matrix.det_submatrix_equiv_self]
  congr 1
  exact Equiv.prod_comp p (fun i => U (x i))

theorem weightedMinor_collision {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n)
    (hx : ¬ Function.Injective x) : (weightedMinor F k) U x = 0 := by
  classical
  unfold weightedMinor
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,he,hne⟩ := hx
  have hd : (Matrix.of fun i j => (freeGreen F k) (x i) (x j)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext j₀
    change (freeGreen F k) (x i) (x j₀) = (freeGreen F k) (x j) (x j₀)
    rw [he]
  rw [hd,zero_mul]

theorem ordered_eq_strict_integral (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) :
    (∫ x in orderedDomain n, weightedMinor F k U x ∂productMeasure (n+1) ν) =
    ∫ x in strictChamber (Equiv.refl (Fin (n+1))), (weightedMinor F k) U x ∂productMeasure (n+1) ν := by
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
      rw [indicator_of_not_mem hn,(weightedMinor_collision F k) U x hi]
  · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := by
      intro hc
      apply h
      exact (show StrictMono x from hc).monotone
    rw [indicator_of_not_mem h,indicator_of_not_mem hn]

theorem freeGreen_cont (hF : Continuous F) : Continuous (fun q : ℝ × ℝ => (freeGreen F k) q.1 q.2) := by
  unfold freeGreen waveKernel displacement
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    ((hF.comp (continuous_fst.max continuous_snd)).sub (hF.comp (continuous_fst.min continuous_snd)))))

theorem weightedMinor_cont {n : ℕ} (hF : Continuous F) (U : ℝ → ℂ) (hU : Continuous U) :
    Continuous (weightedMinor F k (n:=n) U) := by
  unfold weightedMinor
  have hg : Continuous (fun x : TupleSpace n => Matrix.of fun i j => (freeGreen F k) (x i) (x j)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : TupleSpace n => freeGreen F k (x i) (x j))
    have hi : Continuous (fun x : TupleSpace n => x i) := continuous_apply i
    have hj : Continuous (fun x : TupleSpace n => x j) := continuous_apply j
    unfold freeGreen waveKernel displacement
    have hmax : Continuous (fun x : TupleSpace n => max (x i) (x j)) := hi.max hj
    have hmin : Continuous (fun x : TupleSpace n => min (x i) (x j)) := hi.min hj
    have hdiff : Continuous (fun x : TupleSpace n => F (max (x i) (x j)) - F (min (x i) (x j))) := (hF.comp hmax).sub (hF.comp hmin)
    have hexp : Continuous (fun x : TupleSpace n => Complex.exp ((Complex.I*k)*(F (max (x i) (x j)) - F (min (x i) (x j))))) := Complex.continuous_exp.comp (continuous_const.mul hdiff)
    exact continuous_const.mul hexp
  have hd : Continuous (fun x : TupleSpace n => (Matrix.of fun i j => (freeGreen F k) (x i) (x j)).det) :=
    Continuous.matrix_det hg
  have hp : Continuous (fun x : TupleSpace n => ∏ j : Fin n, U (x j)) :=
    continuous_finset_prod (f := fun j (x : TupleSpace n) => U (x j)) Finset.univ (fun j _ => by
      have hj : Continuous (fun x : TupleSpace n => x j) := continuous_apply j
      exact hU.comp hj)
  exact hd.mul hp


end M15.Jost522.Fredholm.ComplexWave.Contour
