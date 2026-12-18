import Mathlib
noncomputable section
namespace Manuscript17.Dec17WindowDiagonal
open Finset
/-! M17 thm:m17-res-window: the actual hybrid bonds and the reciprocal
diagonal. Explicit uniform estimates on finite windows; the cited
M12 proportional convergence and analytic operator approximation
are hypotheses, not new proofs of classical theorems. -/
variable {ι : Type*} [DecidableEq ι]
def hybrid (W : Finset ι) (a c : ι→ℝ) (i : ι) := if i∈W then c i else a i
def path (W : Finset ι) (a c : ι→ℝ) (τ : ℝ) (i : ι) :=
  hybrid W a c i+τ*(a i-hybrid W a c i)
def diag (x a c : ℝ) := x/(a*c)
theorem hybrid_inside (W : Finset ι) (a c : ι→ℝ) (i : ι) (h : i∈W) : hybrid W a c i=c i := by simp [hybrid,h]
theorem hybrid_outside (W : Finset ι) (a c : ι→ℝ) (i : ι) (h : i∉W) : hybrid W a c i=a i := by simp [hybrid,h]
theorem path_zero (W : Finset ι) (a c : ι→ℝ) (i : ι) : path W a c 0 i=hybrid W a c i := by simp [path]
theorem path_one (W : Finset ι) (a c : ι→ℝ) (i : ι) : path W a c 1 i=a i := by simp [path]
theorem path_outside (W : Finset ι) (a c : ι→ℝ) (τ : ℝ) (i : ι) (h : i∉W) :
    path W a c τ i=a i := by simp [path,hybrid,h]
theorem path_inside (W : Finset ι) (a c : ι→ℝ) (τ : ℝ) (i : ι) (h : i∈W) :
    path W a c τ i=(1-τ)*c i+τ*a i := by simp [path,hybrid,h]; ring
theorem path_difference (W : Finset ι) (a c : ι→ℝ) (τ σ : ℝ) (i : ι) :
    path W a c τ i-path W a c σ i=(τ-σ)*(a i-hybrid W a c i) := by unfold path; ring
theorem hybrid_error (W : Finset ι) (a c b : ι→ℝ) (i : ι) (ε : ℝ)
    (ha : |a i-b i| ≤ ε) (hc : |c i-b i| ≤ ε) : |hybrid W a c i-b i| ≤ ε := by
  by_cases h : i∈W <;> simp [hybrid,h,ha,hc]
theorem path_error (W : Finset ι) (a c b : ι→ℝ) (i : ι) (τ ε : ℝ) (ht : 0≤τ) (ht' : τ≤1)
    (ha : |a i-b i|≤ε) (hc : |c i-b i|≤ε) : |path W a c τ i-b i|≤ε := by
  have hh := hybrid_error W a c b i ε ha hc
  have he : path W a c τ i-b i=(1-τ)*(hybrid W a c i-b i)+τ*(a i-b i) := by unfold path; ring
  rw [he]
  calc
    _ ≤ |(1-τ)*(hybrid W a c i-b i)|+|τ*(a i-b i)| := abs_add_le _ _
    _ = (1-τ)*|hybrid W a c i-b i|+τ*|a i-b i| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]
    _ ≤ (1-τ)*ε+τ*ε := add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left ha ht)
    _ = ε := by ring
theorem path_band (W : Finset ι) (a c : ι→ℝ) (i : ι) (τ L U : ℝ) (ht : 0≤τ) (ht' : τ≤1)
    (ha : L≤a i ∧ a i≤U) (hc : L≤c i ∧ c i≤U) : L≤path W a c τ i ∧ path W a c τ i≤U := by
  by_cases hi : i∈W
  · rw [path_inside W a c τ i hi]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc.1),mul_nonneg ht (sub_nonneg.mpr ha.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc.2),mul_nonneg ht (sub_nonneg.mpr ha.2)]
  · rw [path_outside W a c τ i hi]; exact ha
theorem diagonal_pos (x a c : ℝ) (hx : 0<x) (ha : 0<a) (hc : 0<c) : 0<diag x a c := by unfold diag; positivity
theorem diagonal_symm (x a c : ℝ) : diag x a c=diag x c a := by unfold diag; rw [mul_comm a c]
theorem diagonal_difference (x a c b : ℝ) (ha : a≠0) (hc : c≠0) (hb : b≠0) :
    diag x a c-diag x b b=x*(b^2-a*c)/(a*c*b^2) := by unfold diag; field_simp [ha,hc,hb] <;> ring
theorem bond_product_error (a c b ε : ℝ) (ha : |a-b|≤ε) (hc : |c-b|≤ε)
    (hb : 0≤b) (hca : |c|≤1/2) : |a*c-b^2|≤(1/2+b)*ε := by
  have he : a*c-b^2=(a-b)*c+b*(c-b) := by ring
  rw [he]
  calc
    _ ≤ |(a-b)*c|+|b*(c-b)| := abs_add_le _ _
    _ = |a-b| *|c|+b*|c-b| := by rw [abs_mul,abs_mul,abs_of_nonneg hb]
    _ ≤ ε*(1/2)+b*ε := add_le_add
      (mul_le_mul ha hca (abs_nonneg c) ((abs_nonneg _).trans ha))
      (mul_le_mul_of_nonneg_left hc hb)
    _ = _ := by ring
theorem bond_product_lower (a c b ε : ℝ) (hb : 0<b) (he : ε<b)
    (ha : |a-b|≤ε) (hc : |c-b|≤ε) : (b-ε)^2≤a*c := by
  have ha' : b-ε≤a := by linarith [(abs_le.mp ha).1]
  have hc' : b-ε≤c := by linarith [(abs_le.mp hc).1]
  have hp : 0≤b-ε := sub_nonneg.mpr he.le
  simpa [pow_two] using mul_le_mul ha' hc' hp (hp.trans ha')
theorem diagonal_uniform_bound (x a c b ε δ M : ℝ) (hx : |x|≤M) (hb : δ≤b) (hδ : 0<δ)
    (hε : ε≤δ/2) (ha : |a-b|≤ε) (hc : |c-b|≤ε) (hca : |c|≤1/2) (hb' : b≤1/2) :
    |diag x a c-diag x b b|≤4*M*ε/δ^4 := by
  have hbp : 0<b := hδ.trans_le hb
  have hap : δ/2≤a := by linarith [(abs_le.mp ha).1]
  have hcp : δ/2≤c := by linarith [(abs_le.mp hc).1]
  have hap' : 0<a := by linarith
  have hcp' : 0<c := by linarith
  have hM : 0≤M := (abs_nonneg _).trans hx
  have he : 0≤ε := (abs_nonneg _).trans ha
  have hn := bond_product_error a c b ε ha hc hbp.le hca
  have hn' : |b^2-a*c|≤ε := by
    rw [abs_sub_comm]
    exact hn.trans (by nlinarith [mul_nonneg he (show 0≤1/2-b by linarith)])
  have hden : 0<a*c*b^2 := by positivity
  have hden' : δ^4/4≤a*c*b^2 := by
    have hh : (δ/2)*(δ/2)≤a*c := mul_le_mul hap hcp (by positivity) hap'.le
    have hb2 : δ^2≤b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hδ.le hbp.le)]
    have hm := mul_le_mul hh hb2 (sq_nonneg δ) (mul_nonneg hap'.le hcp'.le)
    nlinarith only [hm]
  rw [diagonal_difference x a c b hap'.ne' hcp'.ne' hbp.ne',abs_div,abs_mul,abs_of_pos hden]
  calc
    _ ≤ M*ε/(a*c*b^2) := div_le_div_of_nonneg_right (mul_le_mul hx hn' (abs_nonneg _) hM) hden.le
    _ ≤ M*ε/(δ^4/4) := div_le_div_of_nonneg_left (mul_nonneg hM he) (by positivity) hden'
    _ = _ := by ring
theorem diagonal_at_frozen (x b : ℝ) : diag x b b=x/b^2 := by simp [diag,pow_two]
theorem reciprocal_derivative (x a : ℝ) (ha : a≠0) :
    HasDerivAt (fun t : ℝ => -x/t) (x/a^2) a := by
  convert (hasDerivAt_const a (-x)).div (hasDerivAt_id a) ha using 1
  <;> first | rfl | ring | (simp [id_eq] <;> ring)
theorem reciprocal_secant (x a c : ℝ) (ha : a≠0) (hc : c≠0) :
    -x/a-(-x/c)=diag x a c*(a-c) := by unfold diag; field_simp [ha,hc] <;> ring
theorem diagonal_lower_from_band (x a c δ : ℝ) (hx : δ≤x) (hd : 0<δ)
    (ha : 0<a ∧ a≤1/2) (hc : 0<c ∧ c≤1/2) : 4*δ≤diag x a c := by
  unfold diag
  apply (le_div_iff₀ (mul_pos ha.1 hc.1)).2
  have hh : a*c≤1/4 := by nlinarith [mul_le_mul ha.2 hc.2 hc.1.le (by norm_num : (0:ℝ)≤1/2)]
  nlinarith [mul_le_mul_of_nonneg_left hh hd.le]
theorem diagonal_upper_from_band (x a c δ M : ℝ) (hx : x≤M) (hM : 0≤M)
    (hd : 0<δ) (ha : δ≤a) (hc : δ≤c) : diag x a c≤M/δ^2 := by
  have hp : 0<a*c := mul_pos (hd.trans_le ha) (hd.trans_le hc)
  unfold diag
  exact (div_le_div_of_nonneg_right hx hp.le).trans
    (div_le_div_of_nonneg_left hM (sq_pos_of_ne_zero hd.ne') (by simpa [pow_two] using mul_le_mul ha hc hd.le (hd.le.trans ha)))
theorem compression_diagonal_error (W : Finset ι) (v e : ι→ℝ) (ε : ℝ)
    (h : ∀ i∈W, |e i|≤ε) :
    |∑ i∈W,e i*(v i)^2|≤ε*(∑ i∈W,(v i)^2) := by
  calc
    _ ≤ ∑ i∈W,|e i*(v i)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈W,ε*(v i)^2 := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (sq_nonneg (v i))]
      exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
    _ = _ := by rw [mul_sum]
theorem frozen_form_lower (W : Finset ι) (v d : ι→ℝ) (L : ℝ)
    (h : ∀ i∈W,L≤d i) : L*(∑ i∈W,(v i)^2)≤∑ i∈W,d i*(v i)^2 := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
theorem frozen_form_upper (W : Finset ι) (v d : ι→ℝ) (U : ℝ)
    (h : ∀ i∈W,d i≤U) : (∑ i∈W,d i*(v i)^2)≤U*(∑ i∈W,(v i)^2) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
theorem coercivity_transfer (L ε N Q Q' : ℝ) (hN : 0≤N) (h : L*N≤Q)
    (he : |Q'-Q|≤ε*N) : (L-ε)*N≤Q' := by linarith [(abs_le.mp he).1]
#print axioms hybrid_inside
#print axioms hybrid_outside
#print axioms path_zero
#print axioms path_one
#print axioms path_outside
#print axioms path_inside
#print axioms path_difference
#print axioms hybrid_error
#print axioms path_error
#print axioms path_band
#print axioms diagonal_pos
#print axioms diagonal_symm
#print axioms diagonal_difference
#print axioms bond_product_error
#print axioms bond_product_lower
#print axioms diagonal_uniform_bound
#print axioms diagonal_at_frozen
#print axioms reciprocal_derivative
#print axioms reciprocal_secant
#print axioms diagonal_lower_from_band
#print axioms diagonal_upper_from_band
#print axioms compression_diagonal_error
#print axioms frozen_form_lower
#print axioms frozen_form_upper
#print axioms coercivity_transfer
end Manuscript17.Dec17WindowDiagonal
