import Mathlib
/- M15 PHYSICS, 448 pages. Source 15.tex SHA-256
293af6c7bc7e63abac7734f9c7a8aedebd1e832ceba6967d92a3a8a0c12ef1a3
Section 9.11, Theorem 9.34, equations 9.11.2–3, p. 155.
Works on the complex spectral L2 band. The unitary Mellin representation is separate.
-/
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate ENNReal
noncomputable section
namespace BandWinding
abbrev band := Icc (-(1:ℝ)/2) (1/2)
abbrev μ : Measure ℝ := volume.restrict band
abbrev H := Lp ℂ 2 μ

def weight (n : ℤ) (x : ℝ) := Real.exp (-2 * Real.pi * n * x)
def bound (n : ℤ) := Real.exp (Real.pi * |(n:ℝ)|)

theorem continuous_weight (n : ℤ) : Continuous (weight n) := by unfold weight; fun_prop

theorem formula (n : ℤ) (x : ℝ) : weight n x = 1 / Real.exp (2 * Real.pi * n * x) := by
  unfold weight
  rw [show -2 * Real.pi * (n:ℝ) * x = -(2 * Real.pi * n * x) by ring, Real.exp_neg, one_div]

theorem weight_add (n m : ℤ) (x : ℝ) : weight (n+m) x = weight n x * weight m x := by
  unfold weight
  rw [← Real.exp_add, Int.cast_add]; congr 1; ring

theorem upper (n : ℤ) {x : ℝ} (hx : x ∈ band) : weight n x ≤ bound n := by
  apply Real.exp_le_exp.mpr
  have hp := Real.pi_pos
  rcases le_total 0 (n:ℝ) with hn|hn
  · rw [abs_of_nonneg hn]
    nlinarith [mul_nonneg (mul_nonneg hp.le hn) (sub_nonneg.mpr hx.1)]
  · rw [abs_of_nonpos hn]
    nlinarith [mul_nonneg (mul_nonneg hp.le (neg_nonneg.mpr hn)) (sub_nonneg.mpr hx.2)]

theorem peak (n : ℤ) : ∃ x ∈ band, weight n x = bound n := by
  unfold weight bound
  rcases le_total 0 (n:ℝ) with hn|hn
  · refine ⟨-1/2, by norm_num [band], ?_⟩
    rw [abs_of_nonneg hn]; congr 1; ring
  · refine ⟨1/2, by norm_num [band], ?_⟩
    rw [abs_of_nonpos hn]; congr 1; ring

theorem ae_bound (n : ℤ) (f : H) : ∀ᵐ x ∂μ, ‖(weight n x : ℂ) * f x‖ ≤ bound n * ‖f x‖ := by
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet band from measurableSet_Icc)] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < weight n x from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (upper n hx) (norm_nonneg _)

theorem stable (n : ℤ) (f : H) : MemLp (fun x => (weight n x : ℂ) * f x) 2 μ := by
  apply (Lp.memLp f).of_le_mul _ (ae_bound n f)
  exact (Complex.continuous_ofReal.comp (continuous_weight n)).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable

def act (n : ℤ) (f : H) : H := (stable n f).toLp _

theorem action (n : ℤ) (f : H) : ∀ᵐ x ∂μ, act n f x = (weight n x : ℂ) * f x :=
  (stable n f).coeFn_toLp

theorem estimate (n : ℤ) (f : H) : ‖act n f‖ ≤ bound n * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [action n f, ae_bound n f] with x h a
  rw [h]; exact a

def linear (n : ℤ) : H →ₗ[ℂ] H where
  toFun := act n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [action n (f+g), Lp.coeFn_add f g, Lp.coeFn_add (act n f) (act n g),
      action n f, action n g] with x h a b c d
    rw [h,a,b,Pi.add_apply,Pi.add_apply,c,d,mul_add]
  map_smul' c f := by
    change act n (c • f) = c • act n f
    apply Lp.ext
    filter_upwards [action n (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (act n f), action n f] with x h a b d
    rw [h,a,b,Pi.smul_apply,Pi.smul_apply,d,smul_eq_mul,smul_eq_mul,mul_left_comm]

def op (n : ℤ) : H →L[ℂ] H := (linear n).mkContinuous (bound n) (estimate n)

theorem apply_op (n : ℤ) (f : H) : ∀ᵐ x ∂μ, op n f x = (weight n x : ℂ) * f x := action n f

theorem op_add (n m : ℤ) (f : H) : op n (op m f) = op (n+m) f := by
  apply Lp.ext
  filter_upwards [apply_op n (op m f),apply_op m f,apply_op (n+m) f] with x a b c
  rw [a,b,c,weight_add,Complex.ofReal_mul,mul_assoc]

theorem op_zero (f : H) : op 0 f = f := by
  apply Lp.ext
  filter_upwards [apply_op 0 f] with x h
  simpa [weight] using h

theorem inverse (n : ℤ) : Function.LeftInverse (op (-n)) (op n) ∧
    Function.RightInverse (op (-n)) (op n) := by
  constructor <;> intro f <;> simp [op_add, op_zero]

theorem sharp (n : ℤ) : ‖op n‖ = bound n := by
  apply le_antisymm ((op n).opNorm_le_bound (Real.exp_pos _).le (estimate n))
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hc0 : 0 < c := (norm_nonneg _).trans_lt hc
  let s := {x | c < weight n x} ∩ Ioo (-(1:ℝ)/2) (1/2)
  have hopen := isOpen_lt (continuous_const (y := c)) (continuous_weight n)
  have hs : IsOpen s := hopen.inter isOpen_Ioo
  obtain ⟨x,hx,hpeak⟩ := peak n
  have hx' : x ∈ closure (Ioo (-(1:ℝ)/2) (1/2)) := by
    rw [closure_Ioo (by norm_num : -(1:ℝ)/2 ≠ 1/2)]; exact hx
  have hmem : x ∈ {y | c < weight n y} := by
    change c < weight n x
    rw [hpeak]; exact hc'
  have hne : s.Nonempty := mem_closure_iff.mp hx' _ hopen hmem
  have he : μ s = volume s := by
    rw [Measure.restrict_apply hs.measurableSet, inter_eq_self_of_subset_left]
    exact fun _ ht => Ioo_subset_Icc_self ht.2
  have hf : μ s ≠ ∞ := by
    rw [he]
    exact ne_of_lt ((measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  let f : H := indicatorConstLp 2 hs.measurableSet.nullMeasurableSet hf (1:ℂ)
  have hf0 : 0 < ‖f‖ := by
    have hp : 0 < μ.real s := ENNReal.toReal_pos (by rw [he]; exact (hs.measure_pos volume hne).ne') hf
    unfold f
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one]
    positivity
  have hlow : ‖(c:ℂ) • f‖ ≤ ‖op n f‖ := by
    have hi : ∀ᵐ t ∂μ, f t = s.indicator (fun _ => (1:ℂ)) t := indicatorConstLp_coeFn
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hi, Lp.coeFn_smul (c:ℂ) f,apply_op n f] with t ht hb hd
    rw [hb, Pi.smul_apply, smul_eq_mul, hd, ht]
    by_cases hm : t ∈ s
    · have hh : c < weight n t := hm.1
      simp only [indicator_of_mem hm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc0, abs_of_pos (hc0.trans hh)]
      exact hh.le
    · simp [indicator_of_notMem hm]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0] at hlow
  exact (not_le.mpr (mul_lt_mul_of_pos_right hc hf0)) (hlow.trans ((op n).le_opNorm f))

end BandWinding

#print axioms BandWinding.continuous_weight
#print axioms BandWinding.formula
#print axioms BandWinding.weight_add
#print axioms BandWinding.upper
#print axioms BandWinding.peak
#print axioms BandWinding.ae_bound
#print axioms BandWinding.stable
#print axioms BandWinding.action
#print axioms BandWinding.estimate
#print axioms BandWinding.apply_op
#print axioms BandWinding.op_add
#print axioms BandWinding.op_zero
#print axioms BandWinding.inverse
#print axioms BandWinding.sharp
