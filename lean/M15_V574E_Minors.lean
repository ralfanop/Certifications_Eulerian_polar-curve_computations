import M15_V574D_SignedTransmission

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

structure UpperWave where
  q : ℂ
  im_nonneg : 0 ≤ q.im
  nonzero : q ≠ 0

variable (k : UpperWave)

def waveKernel (x y : ℝ) : ℂ := Complex.exp ((Complex.I*k.q)*(|x-y| : ℝ))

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
      ∏ j : Fin n, (1 - Complex.exp ((2*Complex.I*k.q)*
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

end M15.Jost522.Fredholm.ComplexWave
