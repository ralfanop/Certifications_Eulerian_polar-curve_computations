import M15_Jost540_StaticOperator
import M15_Jost522_Minors

/-! Static minors by consecutive-row subtraction, valid for every matrix
size. The determinant does not rely on numerical samples. -/
noncomputable section
set_option maxHeartbeats 1600000
open Matrix BigOperators
namespace M15.Jost522.Fredholm

def staticMaxMatrix {n : ℕ} (J : ℝ → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (J (max (x i) (x j)):ℂ)

theorem static_minor_first_step {n : ℕ} (J : ℝ → ℝ) (x : Fin (n+2) → ℝ) (hx : Monotone x) :
    (staticMaxMatrix J x).det =
      ((J (x 0):ℂ)-(J (x 1):ℂ)) *
      (staticMaxMatrix J (fun i : Fin (n+1) => x i.succ)).det := by
  let A := staticMaxMatrix J x
  let C := A.updateRow 0 (A 0 + (-1:ℂ) • A 1)
  have hdet : C.det = A.det := Matrix.det_updateRow_add_smul_self A (by intro h; have hh := congrArg Fin.val h; simp at hh : (0:Fin (n+2)) ≠ 1) (-1)
  have hz (j : Fin (n+1)) : C 0 j.succ = 0 := by
    have h0 : (0:Fin (n+2)) ≤ j.succ := Fin.zero_le _
    have h1 : (1:Fin (n+2)) ≤ j.succ := by
      change 1 ≤ j.val+1
      omega
    simp only [C,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,staticMaxMatrix,
      max_eq_right (hx h0),max_eq_right (hx h1)]
    ring
  have hd : C 0 0 = (J (x 0):ℂ)-(J (x 1):ℂ) := by
    have h1 : (0:Fin (n+2)) ≤ 1 := Fin.zero_le _
    simp only [C,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,staticMaxMatrix,
      max_self,max_eq_left (hx h1)]
    ring
  have hsub : C.submatrix (0:Fin (n+2)).succAbove (0:Fin (n+2)).succAbove =
      staticMaxMatrix J (fun i : Fin (n+1) => x i.succ) := by
    ext i j
    simp only [Fin.succAbove_zero,Matrix.submatrix_apply,C]
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
    rfl
  change A.det = _
  rw [← hdet,Matrix.det_succ_row C 0,Fin.sum_univ_succ]
  have hzero : (∑ j : Fin (n+1), (-1:ℂ)^(↑(0:Fin (n+2))+↑j.succ : ℕ) *
      C 0 j.succ * (C.submatrix (0:Fin (n+2)).succAbove j.succ.succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hz,mul_zero,zero_mul]
  rw [hzero,add_zero,hd,hsub]
  simp

theorem static_ordered_minor (J : ℝ → ℝ) (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    (staticMaxMatrix J x).det = (J (x (Fin.last n)):ℂ) *
      ∏ j : Fin n, ((J (x j.castSucc):ℂ)-(J (x j.succ):ℂ)) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_one]
    simp [staticMaxMatrix,Fin.last]
  | succ n ih =>
    rw [static_minor_first_step J x hx,ih (fun i : Fin (n+1) => x i.succ) (fun a b hab => hx (Fin.succ_le_succ_iff.mpr hab)),
      Fin.prod_univ_succ]
    have hl : (Fin.last n).succ = Fin.last (n+1) := by ext; rfl
    rw [hl]
    have hp (j : Fin n) : (j.succ).castSucc = (j.castSucc).succ := by ext; rfl
    simp_rw [hp]
    have h0 : (0:Fin (n+1)).castSucc = (0:Fin (n+2)) := by ext; simp
    have h1 : (0:Fin (n+1)).succ = (1:Fin (n+2)) := by ext; simp
    rw [h0,h1]
    ring

theorem static_ordered_minor_nonneg (J : ℝ → ℝ) (hJ : ∀ x, 0 ≤ J x)
    (hmono : Antitone J) (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    0 ≤ ((staticMaxMatrix J x).det).re := by
  rw [static_ordered_minor J n x hx]
  have h (j : Fin n) : 0 ≤ J (x j.castSucc)-J (x j.succ) :=
    sub_nonneg.mpr (hmono (hx (Fin.castSucc_le_succ j)))
  have he : (J (x (Fin.last n)):ℂ) * ∏ j : Fin n, ((J (x j.castSucc):ℂ)-(J (x j.succ):ℂ)) =
      ((J (x (Fin.last n))*∏ j : Fin n, (J (x j.castSucc)-J (x j.succ)) : ℝ):ℂ) := by
    push_cast
    rfl
  rw [he,Complex.ofReal_re]
  exact mul_nonneg (hJ _) (Finset.prod_nonneg fun i _ => h i)

theorem static_ordered_minor_diag_bound (J : ℝ → ℝ) (hJ : ∀ x, 0 ≤ J x)
    (hmono : Antitone J) (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    ((staticMaxMatrix J x).det).re ≤ ∏ j : Fin (n+1), J (x j) := by
  rw [static_ordered_minor J n x hx,Fin.prod_univ_castSucc]
  have he : (J (x (Fin.last n)):ℂ) * ∏ j : Fin n, ((J (x j.castSucc):ℂ)-(J (x j.succ):ℂ)) =
      ((J (x (Fin.last n))*∏ j : Fin n, (J (x j.castSucc)-J (x j.succ)) : ℝ):ℂ) := by
    push_cast
    rfl
  rw [he,Complex.ofReal_re,mul_comm (J (x (Fin.last n)))]
  apply mul_le_mul_of_nonneg_right _ (hJ _)
  apply Finset.prod_le_prod
  · intro j _
    exact sub_nonneg.mpr (hmono (hx (Fin.castSucc_le_succ j)))
  · intro j _
    exact sub_le_self _ (hJ _)

namespace Eulerian

theorem concrete_static_ordered_minor (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    (staticMaxMatrix staticJ x).det = (staticJ (x (Fin.last n)):ℂ) *
       ∏ j : Fin n, ((staticJ (x j.castSucc):ℂ)-(staticJ (x j.succ):ℂ)) :=
  static_ordered_minor staticJ n x hx

theorem concrete_static_minor_nonneg (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    0 ≤ ((staticMaxMatrix staticJ x).det).re :=
  static_ordered_minor_nonneg staticJ staticJ_nonneg staticJ_antitone n x hx

theorem concrete_static_minor_bound (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    ((staticMaxMatrix staticJ x).det).re ≤ ∏ j : Fin (n+1), staticJ (x j) :=
  static_ordered_minor_diag_bound staticJ staticJ_nonneg staticJ_antitone n x hx

end Eulerian
end M15.Jost522.Fredholm
