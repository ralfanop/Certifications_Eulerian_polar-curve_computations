import Mathlib
noncomputable section
namespace Manuscript17.Thm89HilbertSchmidt
open Finset
/-! Eq. m17-res-window-HS. The actual finite Hilbert--Schmidt
estimate in spectral coordinates and the symmetric bond
normalisation. The classical Daleckii--Krein formula is used as an
explicit input, not reproved. The infinite support compression limit
from M12 Lemma 5.12 is a separate dependency. -/
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def hsSq (A : ι → ι → ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖^2
def multiplier (K : ι → ι → ℝ) (A : ι → ι → ℂ) : ι → ι → ℂ :=
  fun i j => (K i j:ℂ)*A i j

theorem multiplier_hs_bound (K : ι → ι → ℝ) (A : ι → ι → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hK : ∀ i j, |K i j| ≤ ε) :
    hsSq (multiplier K A) ≤ ε^2*hsSq A := by
  unfold hsSq multiplier
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  have hh : |K i j|^2 ≤ ε^2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) (hK i j) 2
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem multiplier_hs_norm_bound (K : ι → ι → ℝ) (A : ι → ι → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hK : ∀ i j, |K i j| ≤ ε) :
    Real.sqrt (hsSq (multiplier K A)) ≤ ε*Real.sqrt (hsSq A) := by
  have h := Real.sqrt_le_sqrt (multiplier_hs_bound K A ε hε hK)
  rwa [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq_eq_abs,abs_of_nonneg hε] at h

def divided (g g' : ℝ→ℝ) (v w : ℝ) : ℝ :=
  if v=w then g' v else (g v-g w)/(v-w)

/-- The manuscript's divided-difference estimate on [-1,1], via
Mathlib's mean value inequality, including the coincident nodes. -/
theorem divided_bound (g g' : ℝ→ℝ) (ε v w : ℝ)
    (hv : v ∈ Set.Icc (-1:ℝ) 1) (hw : w ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, |g' x| ≤ ε) :
    |divided g g' v w| ≤ ε := by
  unfold divided
  split_ifs with he
  · exact hb v hv
  · rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).2
    have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hd x hx).differentiableAt)
      (fun x hx => by
        rw [(hd x hx).deriv,Real.norm_eq_abs]
        exact hb x hx) hv hw
    simpa [Real.norm_eq_abs,abs_sub_comm] using h

theorem divided_multiplier_bound (g g' : ℝ→ℝ) (eig : ι→ℝ) (A : ι→ι→ℂ)
    (ε : ℝ) (hε : 0≤ε) (heig : ∀ i, eig i ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, |g' x| ≤ ε) :
    Real.sqrt (hsSq (multiplier (fun i j => divided g g' (eig i) (eig j)) A)) ≤ ε*Real.sqrt (hsSq A) := by
  exact multiplier_hs_norm_bound _ A ε hε (fun i j => divided_bound g g' ε _ _ (heig i) (heig j) hd hb)

theorem compressed_bond_bound (E : (κ→ℂ)→(ι→ι→ℂ)) (B : (ι→ι→ℂ)→(κ→ℂ))
    (D : (ι→ι→ℂ)→(ι→ι→ℂ)) (v : κ→ℂ) (ε : ℝ)
    (hε : 0≤ε)
    (hE : Real.sqrt (hsSq (E v))=Real.sqrt 2*Real.sqrt (∑ i, ‖v i‖^2))
    (hB : ∀ A, Real.sqrt (∑ i, ‖B A i‖^2) ≤ Real.sqrt (hsSq A)/Real.sqrt 2)
    (hD : ∀ A, Real.sqrt (hsSq (D A)) ≤ ε*Real.sqrt (hsSq A)) :
    Real.sqrt (∑ i, ‖B (D (E v)) i‖^2) ≤ ε*Real.sqrt (∑ i, ‖v i‖^2) := by
  calc
    _ ≤ Real.sqrt (hsSq (D (E v)))/Real.sqrt 2 := hB _
    _ ≤ ε*Real.sqrt (hsSq (E v))/Real.sqrt 2 :=
      div_le_div_of_nonneg_right (hD _) (Real.sqrt_nonneg _)
    _ = _ := by rw [hE]; field_simp [(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']

/-- Symmetric nearest-neighbour perturbation in dimension n+1, whose
two off-diagonals carry exactly the bond vector. -/
def bondMatrix (n : ℕ) (v : Fin n→ℂ) (i j : Fin (n+1)) : ℂ :=
  ∑ k : Fin n, if (i.val=k.val ∧ j.val=k.val+1) ∨
    (j.val=k.val ∧ i.val=k.val+1) then v k else 0

theorem bond_matrix_symmetric (n : ℕ) (v : Fin n→ℂ) (i j : Fin (n+1)) :
    bondMatrix n v i j=bondMatrix n v j i := by
  unfold bondMatrix
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : (i.val=k.val ∧ j.val=k.val+1) ∨ (j.val=k.val ∧ i.val=k.val+1)
  · rw [if_pos h, if_pos (Or.comm.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (Or.comm.mp hh))]

theorem bond_matrix_zero_diagonal (n : ℕ) (v : Fin n→ℂ) (i : Fin (n+1)) :
    bondMatrix n v i i=0 := by
  unfold bondMatrix
  apply Finset.sum_eq_zero
  intro k hk
  rw [if_neg]
  omega

theorem bond_matrix_upper (n : ℕ) (v : Fin n→ℂ) (k : Fin n) :
    bondMatrix n v k.castSucc k.succ=v k := by
  unfold bondMatrix
  rw [Finset.sum_eq_single k]
  · simp
  · intro l hl hne
    rw [if_neg]
    simp only [Fin.val_castSucc,Fin.val_succ]
    have hval : l.val≠k.val := fun h => hne (Fin.ext h)
    omega
  · simp

theorem bond_matrix_lower (n : ℕ) (v : Fin n→ℂ) (k : Fin n) :
    bondMatrix n v k.succ k.castSucc=v k := by
  rw [bond_matrix_symmetric,bond_matrix_upper]

theorem bond_matrix_far (n : ℕ) (v : Fin n→ℂ) (i j : Fin (n+1))
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) :
    bondMatrix n v i j=0 := by
  unfold bondMatrix
  apply Finset.sum_eq_zero
  intro k hk
  rw [if_neg]
  omega

#print axioms multiplier_hs_bound
#print axioms multiplier_hs_norm_bound
#print axioms divided_bound
#print axioms divided_multiplier_bound
#print axioms compressed_bond_bound
#print axioms bond_matrix_symmetric
#print axioms bond_matrix_zero_diagonal
#print axioms bond_matrix_upper
#print axioms bond_matrix_lower
#print axioms bond_matrix_far
end Manuscript17.Thm89HilbertSchmidt
