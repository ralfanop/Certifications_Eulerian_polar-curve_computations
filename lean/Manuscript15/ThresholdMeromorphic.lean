import Mathlib
noncomputable section
open Filter Set
open scoped Topology
namespace Manuscript15.ThresholdMeromorphic

def d (l j : ℕ) : ℂ := ((j+l+1 : ℕ) : ℂ)
def term (l : ℕ) (excluded : Option ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  if excluded=some j then 0 else z^2/(d l j)^2
def product (l : ℕ) (excluded : Option ℕ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1+term l excluded z j)
def threshold (l : ℕ) (z : ℂ) : ℂ := (product l none z)⁻¹

theorem d_ne (l j : ℕ) : d l j ≠ 0 := by
  unfold d
  exact_mod_cast (show j+l+1 ≠ 0 by omega)

theorem summable_bound (l : ℕ) (R : ℝ) :
    Summable (fun j : ℕ => R^2/((j:ℝ)+l+1)^2) := by
  have h := (summable_nat_add_iff (l+1)).2 hasSum_zeta_two.summable
  convert h.mul_left (R^2) using 1
  funext j
  push_cast
  ring

theorem term_bound (l : ℕ) (excluded : Option ℕ) (z : ℂ) (j : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖term l excluded z j‖ ≤ R^2/((j:ℝ)+l+1)^2 := by
  unfold term
  split_ifs
  · simp
    positivity
  · rw [norm_div,norm_pow,norm_pow]
    have hd : ‖d l j‖ = (j:ℝ)+l+1 := by
      unfold d
      rw [Complex.norm_natCast]
      push_cast <;> rfl
    rw [hd]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z]) (sq_nonneg _)

theorem term_summable (l : ℕ) (excluded : Option ℕ) (z : ℂ) :
    Summable (fun j => ‖term l excluded z j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => term_bound l excluded z j ‖z‖ (norm_nonneg _) le_rfl)
    (summable_bound l ‖z‖)

theorem product_multipliable (l : ℕ) (excluded : Option ℕ) (z : ℂ) :
    Multipliable (fun j => 1+term l excluded z j) :=
  multipliable_one_add_of_summable (term_summable l excluded z)

theorem product_normal (l : ℕ) (excluded : Option ℕ) (R : ℝ) (hR : 0 ≤ R) :
    HasProdLocallyUniformlyOn (fun j z => 1+term l excluded z j)
      (product l excluded) (Metric.ball (0:ℂ) R) := by
  unfold product
  apply (summable_bound l R).hasProdLocallyUniformlyOn_one_add Metric.isOpen_ball
  · exact Eventually.of_forall (fun j z hz => term_bound l excluded z j R hR (by
      simpa [Metric.mem_ball,dist_zero_right] using (show dist z 0<R from hz).le))
  · intro j
    unfold term
    split_ifs <;> fun_prop

theorem product_entire (l : ℕ) (excluded : Option ℕ) :
    Differentiable ℂ (product l excluded) := by
  intro z
  let R := ‖z‖+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R,Metric.mem_ball,dist_zero_right]
  have h := (product_normal l excluded R hR).differentiableOn
    (Eventually.of_forall fun s => by
      simpa only [Finset.prod_fn] using
        (DifferentiableOn.finsetProd (u:=s) (fun j _ => by
          change DifferentiableOn ℂ (fun z : ℂ => 1+term l excluded z j) (Metric.ball 0 R)
          unfold term
          by_cases hj : excluded = some j <;> simp only [hj,ite_true,ite_false] <;> fun_prop))) Metric.isOpen_ball
  exact (h z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem product_nonzero (l : ℕ) (excluded : Option ℕ) (z : ℂ)
    (h : ∀ j, 1+term l excluded z j ≠ 0) : product l excluded z ≠ 0 :=
  tprod_one_add_ne_zero_of_summable h (term_summable l excluded z)

theorem product_split (l k : ℕ) (z : ℂ) :
    product l none z = (1+z^2/(d l k)^2)*product l (some k) z := by
  have he : Function.update (fun j => 1+term l none z j) k 1 =
      fun j => 1+term l (some k) z j := by
    funext j
    by_cases h : j=k
    · subst j; simp [term]
    · simp [Function.update_of_ne h,term,h,Ne.symm h]
  have h := (product_multipliable l (some k) z)
  rw [← he] at h
  unfold product
  rw [Multipliable.tprod_eq_mul_tprod_ite' k h]
  have heq : (∏' j : ℕ, if j=k then 1 else 1+term l none z j) =
      (∏' j : ℕ, (1+term l (some k) z j)) := by
    apply tprod_congr
    intro j
    by_cases hj : j=k
    · subst j; simp [term]
    · simp [hj,Ne.symm hj,term]
  rw [heq]
  simp [term]

theorem threshold_meromorphic (l : ℕ) (z : ℂ) :
    MeromorphicAt (threshold l) z := by
  exact ((product_entire l none).analyticAt z).meromorphicAt.inv

theorem threshold_product (l : ℕ) (z : ℂ)
    (h : ∀ j, 1+z^2/(d l j)^2 ≠ 0) :
    threshold l z=∏' j : ℕ, (1+z^2/(d l j)^2)⁻¹ := by
  have hn := product_nonzero l none z (by simpa [term] using h)
  have hh := (product_multipliable l none z).tprod_inv₀ hn
  simpa [threshold,product,term] using hh.symm

theorem threshold_holomorphic_at (l : ℕ) (z : ℂ)
    (h : ∀ j, 1+z^2/(d l j)^2 ≠ 0) :
    DifferentiableAt ℂ (threshold l) z := by
  unfold threshold
  exact (product_entire l none z).inv (product_nonzero l none z (by simpa [term] using h))

theorem factor_roots (l j : ℕ) (z : ℂ) :
    1+z^2/(d l j)^2=0 ↔ z=d l j*Complex.I ∨ z= -(d l j*Complex.I) := by
  have hd := d_ne l j
  have hI : (d l j*Complex.I)^2= -(d l j)^2 := by
    rw [mul_pow,Complex.I_sq]
    ring
  have he : (1+z^2/(d l j)^2)*(d l j)^2=
      (z-d l j*Complex.I)*(z+d l j*Complex.I) := by
    field_simp [hd]
    linear_combination hI
  constructor
  · intro h
    rw [h,zero_mul] at he
    rcases mul_eq_zero.mp he.symm with h1|h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · intro h
    have hz : (z-d l j*Complex.I)*(z+d l j*Complex.I)=0 := by
      rcases h with h|h <;> rw [h] <;> ring
    rw [hz] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hd)

theorem distinct_square (l j k : ℕ) (h : j≠k) : (d l j)^2 ≠ (d l k)^2 := by
  intro he
  unfold d at he
  have hn : (j+l+1)^2=(k+l+1)^2 := by exact_mod_cast he
  have heq : j+l+1=k+l+1 := by nlinarith
  omega

theorem removed_nonzero (l k : ℕ) (r : ℂ) (hr : r^2= -(d l k)^2) :
    product l (some k) r ≠ 0 := by
  apply product_nonzero
  intro j
  by_cases hj : j=k
  · subst j; simp [term]
  · simp only [term,Option.some.injEq,Ne.symm hj,if_false]
    intro hz
    have he : r^2= -(d l j)^2 := by
      field_simp [d_ne l j] at hz
      linear_combination hz
    exact distinct_square l j k hj (neg_injective (he.symm.trans hr))

theorem simple_zero (l k : ℕ) (r : ℂ) (hr : r^2= -(d l k)^2) :
    meromorphicOrderAt (product l none) r = 1 := by
  have hd := d_ne l k
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,zero_pow (by norm_num : (2:ℕ)≠0)] at hr
    exact pow_ne_zero 2 hd (neg_eq_zero.mp hr.symm)
  apply (meromorphicOrderAt_eq_int_iff
    ((product_entire l none).analyticAt r).meromorphicAt).2
  refine ⟨fun z => ((z+r)/(d l k)^2)*product l (some k) z, ?_, ?_, ?_⟩
  · exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z+r)/(d l k)^2) r).mul
      ((product_entire l (some k)).analyticAt r)
  · apply mul_ne_zero (div_ne_zero _ (pow_ne_zero _ hd)) (removed_nonzero l k r hr)
    intro h
    apply hr0
    linear_combination h/2
  · apply Eventually.of_forall
    intro z
    rw [product_split]
    simp only [zpow_one,smul_eq_mul]
    have he : 1+z^2/(d l k)^2=(z-r)*((z+r)/(d l k)^2) := by
      field_simp [hd]
      linear_combination hr
    rw [he]
    ring

theorem simple_pole (l k : ℕ) (r : ℂ) (hr : r^2= -(d l k)^2) :
    meromorphicOrderAt (threshold l) r = -1 := by
  change meromorphicOrderAt (product l none)⁻¹ r = -1
  rw [meromorphicOrderAt_inv,simple_zero l k r hr]
  <;> rfl
end Manuscript15.ThresholdMeromorphic
#print axioms Manuscript15.ThresholdMeromorphic.d_ne
#print axioms Manuscript15.ThresholdMeromorphic.summable_bound
#print axioms Manuscript15.ThresholdMeromorphic.term_bound
#print axioms Manuscript15.ThresholdMeromorphic.term_summable
#print axioms Manuscript15.ThresholdMeromorphic.product_multipliable
#print axioms Manuscript15.ThresholdMeromorphic.product_normal
#print axioms Manuscript15.ThresholdMeromorphic.product_entire
#print axioms Manuscript15.ThresholdMeromorphic.product_nonzero
#print axioms Manuscript15.ThresholdMeromorphic.product_split
#print axioms Manuscript15.ThresholdMeromorphic.threshold_meromorphic
#print axioms Manuscript15.ThresholdMeromorphic.threshold_product
#print axioms Manuscript15.ThresholdMeromorphic.threshold_holomorphic_at
#print axioms Manuscript15.ThresholdMeromorphic.factor_roots
#print axioms Manuscript15.ThresholdMeromorphic.distinct_square
#print axioms Manuscript15.ThresholdMeromorphic.removed_nonzero
#print axioms Manuscript15.ThresholdMeromorphic.simple_zero
#print axioms Manuscript15.ThresholdMeromorphic.simple_pole
