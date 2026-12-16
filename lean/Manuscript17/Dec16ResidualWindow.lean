import Mathlib
noncomputable section
namespace Manuscript17.Dec16ResidualWindow
open Finset
/-! §8.9, eq:m17-res-window-IMS and the frozen-window comparison.
Finite matrix identities and quantitative transfer, with the Schur,
min-max and convergence results of the manuscript as explicit inputs.
No infinite-dimensional spectral theorem is reproved. -/
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def form (A : ι → ι → ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i)*A i j*v j
def cut (χ : κ → ι → ℝ) (l : κ) (v : ι → ℂ) : ι → ℂ :=
  fun i => (χ l i:ℂ)*v i
def defect (χ : κ → ι → ℝ) (i j : ι) : ℝ :=
  ∑ l, (χ l i-χ l j)^2
def sqMass (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem overlap_identity (χ : κ → ι → ℝ)
    (h : ∀ i, ∑ l, (χ l i)^2 = 1) (i j : ι) :
    (∑ l, χ l i*χ l j) - 1 = -(defect χ i j)/2 := by
  unfold defect
  have he : ∑ l, (χ l i-χ l j)^2 =
      (∑ l, χ l i^2)+(∑ l, χ l j^2)-2*(∑ l, χ l i*χ l j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [h i,h j] at he
  linarith

theorem cut_entry (χ : κ → ι → ℝ) (l : κ) (A : ι → ι → ℂ) (v : ι → ℂ) (i j : ι) :
    star (cut χ l v i)*A i j*cut χ l v j =
      (χ l i*χ l j:ℝ)* (star (v i)*A i j*v j) := by
  simp [cut, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc]

theorem cut_form (χ : κ → ι → ℝ) (l : κ) (A : ι → ι → ℂ) (v : ι → ℂ) :
    form A (cut χ l v) =
      ∑ i, ∑ j, ((χ l i*χ l j:ℝ):ℂ)*(star (v i)*A i j*v j) := by
  unfold form
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact cut_entry χ l A v i j

theorem localized_entry_sum (χ : κ → ι → ℝ)
    (h : ∀ i, ∑ l, (χ l i)^2 = 1) (A : ι → ι → ℂ) (v : ι → ℂ) (i j : ι) :
    (∑ l, star (cut χ l v i)*A i j*cut χ l v j)-star (v i)*A i j*v j =
      -((defect χ i j:ℝ):ℂ)/2*(star (v i)*A i j*v j) := by
  have he := overlap_identity χ h i j
  have hc : ((∑ l, χ l i*χ l j : ℝ):ℂ)-1 = -((defect χ i j:ℝ):ℂ)/2 := by exact_mod_cast he
  simp_rw [cut_entry,← Finset.sum_mul,← Complex.ofReal_sum]
  rw [← hc]
  ring

theorem ims_identity (χ : κ → ι → ℝ) (h : ∀ i, ∑ l, (χ l i)^2 = 1)
    (A : ι → ι → ℂ) (v : ι → ℂ) :
    (∑ l, form A (cut χ l v))-form A v =
      ∑ i, ∑ j, -((defect χ i j:ℝ):ℂ)/2*(star (v i)*A i j*v j) := by
  unfold form
  rw [show (∑ l : κ, ∑ i : ι, ∑ j : ι, star (cut χ l v i)*A i j*cut χ l v j) =
      ∑ i : ι, ∑ j : ι, ∑ l : κ, star (cut χ l v i)*A i j*cut χ l v j from by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact localized_entry_sum χ h A v i j

theorem defect_diagonal (χ : κ → ι → ℝ) (i : ι) : defect χ i i=0 := by simp [defect]
theorem defect_symmetric (χ : κ → ι → ℝ) (i j : ι) : defect χ i j=defect χ j i := by
  unfold defect
  apply Finset.sum_congr rfl
  intro l hl; ring
theorem defect_nonnegative (χ : κ → ι → ℝ) (i j : ι) : 0 ≤ defect χ i j := by
  unfold defect
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem defect_bound (χ : κ → ι → ℝ) (i j : ι) (B : ℝ)
    (h : ∀ l, |χ l i-χ l j| ≤ B) :
    defect χ i j ≤ (Fintype.card κ:ℝ)*B^2 := by
  unfold defect
  calc
    _ ≤ ∑ l : κ, B^2 := by
      apply Finset.sum_le_sum
      intro l hl
      have h' := h l
      have hp : 0 ≤ B := (abs_nonneg _).trans h'
      have hs := mul_le_mul h' h' (abs_nonneg _) hp
      simpa [← sq, sq_abs] using hs
    _ = _ := by simp

theorem cut_mass_entry (χ : κ → ι → ℝ) (l : κ) (v : ι → ℂ) (i : ι) :
    Complex.normSq (cut χ l v i) = (χ l i)^2*Complex.normSq (v i) := by
  simp [cut,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]
theorem partition_mass (χ : κ → ι → ℝ) (h : ∀ i, ∑ l, (χ l i)^2=1)
    (v : ι → ℂ) : ∑ l, sqMass (cut χ l v)=sqMass v := by
  unfold sqMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [cut_mass_entry,← Finset.sum_mul,h i,one_mul]
theorem local_lower_sum (χ : κ → ι → ℝ) (h : ∀ i, ∑ l, (χ l i)^2=1)
    (A : ι → ι → ℂ) (v : ι → ℂ) (edge err : ℝ)
    (hloc : ∀ l, (edge-err)*sqMass (cut χ l v) ≤ (form A (cut χ l v)).re) :
    (edge-err)*sqMass v ≤ ∑ l, (form A (cut χ l v)).re := by
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset κ)) => hloc l)
  rwa [← Finset.mul_sum,partition_mass χ h v] at hh
theorem local_upper_sum (χ : κ → ι → ℝ) (h : ∀ i, ∑ l, (χ l i)^2=1)
    (A : ι → ι → ℂ) (v : ι → ℂ) (edge err : ℝ)
    (hloc : ∀ l, (form A (cut χ l v)).re ≤ (edge+err)*sqMass (cut χ l v)) :
    ∑ l, (form A (cut χ l v)).re ≤ (edge+err)*sqMass v := by
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset κ)) => hloc l)
  rwa [← Finset.mul_sum,partition_mass χ h v] at hh
theorem lower_transfer (L loc err δ : ℝ) (h : L-err ≤ loc) (hd : |loc-δ| ≤ err) :
    L-2*err ≤ δ := by linarith [(abs_le.mp hd).2]
theorem upper_transfer (U loc err δ : ℝ) (h : loc ≤ U+err) (hd : |loc-δ| ≤ err) :
    δ ≤ U+2*err := by linarith [(abs_le.mp hd).1]
theorem lower_quasimode (actual frozen locVal ε η : ℝ)
    (ha : actual ≤ locVal) (hl : |locVal-frozen| ≤ ε+η) :
    actual ≤ frozen+ε+η := by linarith [(abs_le.mp hl).2]
theorem upper_quasimode (actual frozen locVal ε η : ℝ)
    (ha : locVal ≤ actual) (hl : |locVal-frozen| ≤ ε+η) :
    frozen-ε-η ≤ actual := by linarith [(abs_le.mp hl).1]
theorem lower_window_sandwich (actual frozen ε η : ℝ)
    (hlo : frozen-ε-η ≤ actual) (hhi : actual ≤ frozen+ε+η) :
    |actual-frozen| ≤ ε+η := abs_le.mpr ⟨by linarith,by linarith⟩
theorem normalized_lower_window (actual frozen ε : ℝ) (h : |actual-frozen| ≤ ε)
    (hf : 24 ≤ frozen) : 24-ε ≤ actual := by linarith [(abs_le.mp h).1]
theorem uniform_coercivity (actual frozen ε : ℝ) (h : |actual-frozen| ≤ ε)
    (hf : 24 ≤ frozen) (he : ε < 12) : 12 < actual := by
  linarith [normalized_lower_window actual frozen ε h hf]
theorem window_ratio_difference (L U l u : ℝ) (hL : L ≠ 0) (hl : l ≠ 0) :
    u/l-U/L=((u-U)*L+U*(L-l))/(l*L) := by
  field_simp [hL,hl]
  <;> ring
theorem window_ratio_error (L U l u ε M c : ℝ)
    (hc : 0 < c) (hL : c ≤ L) (hl : c ≤ l) (hM : |U| ≤ M)
    (hu : |u-U| ≤ ε) (he : |l-L| ≤ ε) :
    |u/l-U/L| ≤ ε/c+M*ε/c^2 := by
  have hLp : 0 < L := hc.trans_le hL
  have hlp : 0 < l := hc.trans_le hl
  have hε := (abs_nonneg _).trans hu
  have hMp := (abs_nonneg U).trans hM
  have hsplit : u/l-U/L=(u-U)/l+U*(L-l)/(l*L) := by
    field_simp [hLp.ne',hlp.ne']
    <;> ring
  rw [hsplit]
  calc
    _ ≤ |(u-U)/l| + |U*(L-l)/(l*L)| := abs_add_le _ _
    _ = |u-U|/l+ |U| * |l-L|/(l*L) := by rw [abs_div,abs_div,abs_mul,abs_of_pos hlp,abs_of_pos (mul_pos hlp hLp),abs_sub_comm L l]
    _ ≤ ε/c+M*ε/c^2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hu hlp.le).trans (div_le_div_of_nonneg_left hε hc hl)
      · have hh : c^2 ≤ l*L := by nlinarith [mul_le_mul hl hL hc.le hlp.le]
        exact (div_le_div_of_nonneg_right (mul_le_mul hM he (abs_nonneg _) hMp) (mul_pos hlp hLp).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hMp hε) (sq_pos_of_ne_zero hc.ne') hh)
theorem zero_extension_energy (A : ι → ι → ℂ) (v : ι → ℂ) (W : Finset ι)
    [DecidableEq ι] (hv : ∀ i ∉ W, v i=0) :
    form A v=∑ i ∈ W, ∑ j ∈ W, star (v i)*A i j*v j := by
  unfold form
  rw [← Finset.sum_subset (Finset.subset_univ W) (by intro i hi hn; simp [hv i hn])]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.sum_subset (Finset.subset_univ W)
  intro j hj hn
  simp [hv j hn]
theorem frozen_edge_minimum {α : Type*} [LinearOrder α] (f : α → ℝ)
    (hf : Monotone f) (W : Set α) (l : α) (hl : IsLeast W l) :
    IsLeast (f '' W) (f l) := by
  exact ⟨⟨l,hl.1,rfl⟩,by rintro _ ⟨a,ha,rfl⟩; exact hf (hl.2 ha)⟩
theorem frozen_edge_maximum {α : Type*} [LinearOrder α] (f : α → ℝ)
    (hf : Monotone f) (W : Set α) (r : α) (hr : IsGreatest W r) :
    IsGreatest (f '' W) (f r) := by
  exact ⟨⟨r,hr.1,rfl⟩,by rintro _ ⟨a,ha,rfl⟩; exact hf (hr.2 ha)⟩
#print axioms overlap_identity
#print axioms cut_entry
#print axioms cut_form
#print axioms localized_entry_sum
#print axioms ims_identity
#print axioms defect_diagonal
#print axioms defect_symmetric
#print axioms defect_nonnegative
#print axioms defect_bound
#print axioms cut_mass_entry
#print axioms partition_mass
#print axioms local_lower_sum
#print axioms local_upper_sum
#print axioms lower_transfer
#print axioms upper_transfer
#print axioms lower_quasimode
#print axioms upper_quasimode
#print axioms lower_window_sandwich
#print axioms normalized_lower_window
#print axioms uniform_coercivity
#print axioms window_ratio_difference
#print axioms window_ratio_error
#print axioms zero_extension_energy
#print axioms frozen_edge_minimum
#print axioms frozen_edge_maximum
end Manuscript17.Dec16ResidualWindow
