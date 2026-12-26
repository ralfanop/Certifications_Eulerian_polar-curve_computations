import M15_V607B_HalfConsequences
import M15_V590Q_OperatorTaylor
import M15_V590P_ConcreteTailUpper

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open Set Filter Topology Complex
namespace M15.Threshold

def freeC (r t : ℝ) : ℂ := Complex.cosh ((r:ℂ)*(t:ℂ))
def freeS (r t : ℝ) : ℂ := Complex.sinh ((r:ℂ)*(t:ℂ))/(r:ℂ)
def freeFrame (r t : ℝ) (f p : ℂ) : ℂ × ℂ :=
  (freeC r t*f-freeS r t*p, -(r:ℂ)^2*freeS r t*f+freeC r t*p)

theorem freeC_deriv (r t : ℝ) :
    HasDerivAt (freeC r) ((r:ℂ)^2*freeS r t) t := by
  have h := ((hasDerivAt_id t).const_mul r).cosh.ofReal_comp
  simp only [id,mul_one,Complex.ofReal_mul,Complex.ofReal_sinh,Complex.ofReal_cosh] at h
  convert h using 1
  unfold freeS
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]
    <;> ring

theorem freeS_deriv {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (freeS r) (freeC r t) t := by
  have h := ((hasDerivAt_id t).const_mul r).sinh.ofReal_comp
  have h' := h.div_const (r:ℂ)
  simp only [id,mul_one,Complex.ofReal_mul,Complex.ofReal_sinh,Complex.ofReal_cosh] at h'
  convert h' using 1
  unfold freeC
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]

theorem freeFrame_at_zero (r : ℝ) (f p : ℂ) : freeFrame r 0 f p = (f,p) := by
  simp [freeFrame,freeC,freeS]

theorem freeFrame_recover {r : ℝ} (hr : r ≠ 0) (t : ℝ) (f p : ℂ) :
    freeC r t*(freeFrame r t f p).1+freeS r t*(freeFrame r t f p).2=f := by
  have h' : freeC r t^2-(r:ℂ)^2*freeS r t^2=1 := by
    unfold freeC freeS
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]
  unfold freeFrame
  dsimp
  linear_combination f*h'

theorem freeFrame_deriv {r : ℝ} (hr : r ≠ 0) {f p V : ℝ → ℂ} (t : ℝ)
    (hf : HasDerivAt f (p t) t)
    (hp : HasDerivAt p ((V t+(r:ℂ)^2)*f t) t) :
    HasDerivAt (fun t => freeFrame r t (f t) (p t))
      (-freeS r t*V t*f t, freeC r t*V t*f t) t := by
  have hc := freeC_deriv r t
  have hs := freeS_deriv hr t
  have h₁ := (hc.mul hf).sub (hs.mul hp)
  have h₂ := ((hs.const_mul (-(r:ℂ)^2)).mul hf).add (hc.mul hp)
  convert h₁.prodMk h₂ using 1 <;> try rfl
  · ring

theorem sinh_le_cosh_one_mul {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sinh u ≤ Real.cosh 1*u := by
  have h : MonotoneOn (fun x : ℝ => Real.cosh 1*x-Real.sinh x) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · fun_prop
    · fun_prop
    · intro x hx
      have hdx : HasDerivAt (fun x : ℝ => Real.cosh 1*x-Real.sinh x) (Real.cosh 1*1-Real.cosh x) x := ((hasDerivAt_id x).const_mul (Real.cosh 1)).sub (Real.hasDerivAt_sinh x)
      rw [hdx.deriv]
      simp only [mul_one]
      have hx' : x ∈ Icc (0:ℝ) 1 := interior_subset hx
      exact sub_nonneg.mpr (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx'.1,abs_one]; exact hx'.2))
  have := h (show (0:ℝ) ∈ Icc 0 1 by norm_num) ⟨hu,h1⟩ hu
  simpa using sub_nonneg.mp (by simpa using this : 0 ≤ Real.cosh 1*u-Real.sinh u)

theorem freeC_norm {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r*t ≤ 1) :
    ‖freeC r t‖ ≤ Real.cosh 1 := by
  unfold freeC
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (mul_nonneg hr ht),abs_one]; exact h)

theorem freeS_norm {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (h : r*t ≤ 1) :
    ‖freeS r t‖ ≤ Real.cosh 1*t := by
  unfold freeS
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hr.le ht)),
    Real.norm_of_nonneg hr.le]
  apply (div_le_iff₀ hr).mpr
  convert sinh_le_cosh_one_mul (mul_nonneg hr.le ht) h using 1 <;> ring

theorem freeFrame_f_bound {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (h : r*t ≤ 1) (f p : ℂ) :
    ‖f‖ ≤ Real.cosh 1*(1+t)*‖freeFrame r t f p‖ := by
  let z := freeFrame r t f p
  have hc := freeC_norm hr.le ht h
  have hs := freeS_norm hr ht h
  calc
    ‖f‖ = ‖freeC r t*z.1+freeS r t*z.2‖ := by rw [freeFrame_recover hr.ne']
    _ ≤ ‖freeC r t‖*‖z.1‖+‖freeS r t‖*‖z.2‖ := by simpa only [norm_mul] using norm_add_le (freeC r t*z.1) (freeS r t*z.2)
    _ ≤ Real.cosh 1*‖z‖+(Real.cosh 1*t)*‖z‖ :=
      add_le_add (mul_le_mul hc (norm_fst_le z) (norm_nonneg _) (Real.cosh_pos _).le)
        (mul_le_mul hs (norm_snd_le z) (norm_nonneg _) (mul_nonneg (Real.cosh_pos _).le ht))
    _ = _ := by ring

end M15.Threshold
