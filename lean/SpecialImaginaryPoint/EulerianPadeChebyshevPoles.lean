import SpecialImaginaryPoint.EulerianStieltjesPade
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-! Exact continuants, their Chebyshev representation, and uncancelled
negative-real denominator zeros. The polynomial parameter is s/4. -/
namespace M14.EulerianSpin
noncomputable section
open Polynomial

def continuant : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => continuant (n+1)+X*continuant n

def contEval (a : ℝ) (n : ℕ) := (continuant n).eval a

theorem contEval_zero (a : ℝ) : contEval a 0 = 1 := by simp [contEval,continuant]
theorem contEval_one (a : ℝ) : contEval a 1 = 1 := by simp [contEval,continuant]
theorem contEval_rec (a : ℝ) (n : ℕ) :
    contEval a (n+2) = contEval a (n+1)+a*contEval a n := by
  simp [contEval,continuant]

theorem contEval_positive_pair (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 < contEval a n ∧ 0 < contEval a (n+1) := by
  induction n with
  | zero => simp [contEval_zero,contEval_one]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [contEval_rec]
    exact add_pos_of_pos_of_nonneg ih.2 (mul_nonneg ha ih.1.le)

theorem pade_continuant (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    padeIter r n = contEval (r/(1-r)^2) n/contEval (r/(1-r)^2) (n+1) := by
  let a := r/(1-r)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change padeIter r n = contEval a n/contEval a (n+1)
  induction n with
  | zero => simp [padeIter,contEval_zero,contEval_one]
  | succ n ih =>
    rw [padeIter,ih]
    unfold padeStep
    change 1/(1+a*(contEval a n/contEval a (n+1))) =
      contEval a (n+1)/contEval a (n+2)
    have h1 := (contEval_positive_pair a ha n).2.ne'
    have h2 := (contEval_positive_pair a ha (n+1)).2.ne'
    have he : 1+a*(contEval a n/contEval a (n+1)) =
      contEval a (n+2)/contEval a (n+1) := by
      rw [contEval_rec]
      field_simp [h1] <;> ring
    rw [he]
    field_simp [h1,h2]

/-- Cassini identity excludes cancellation of adjacent continuants. -/
theorem contEval_cassini (a : ℝ) (n : ℕ) :
    contEval a (n+1)^2-contEval a n*contEval a (n+2) = (-a)^(n+1) := by
  induction n with
  | zero => rw [contEval_rec,contEval_zero,contEval_one]; ring
  | succ n ih =>
    have h1 := contEval_rec a n
    have h2 := contEval_rec a (n+1)
    rw [pow_succ (-a) (n+1)]
    calc
      _ = (-a)*(contEval a (n+1)^2-contEval a n*contEval a (n+2)) := by
        rw [h2,h1]
        ring
      _ = _ := by rw [ih]; ring

theorem contEval_no_cancel (a : ℝ) (ha : a ≠ 0) (n : ℕ)
    (hz : contEval a (n+1) = 0) : contEval a n ≠ 0 := by
  intro h
  have he := contEval_cassini a n
  rw [hz,h] at he
  have hpow : (-a)^(n+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ha)
  exact hpow (by simpa using he.symm)

theorem cheb_eval_rec (x : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n+2:ℕ)).eval x =
      x*(Polynomial.Chebyshev.S ℝ (n+1:ℕ)).eval x -
        (Polynomial.Chebyshev.S ℝ (n:ℕ)).eval x := by
  push_cast
  rw [Polynomial.Chebyshev.S_add_two]
  simp

theorem contEval_cheb_pair (u : ℝ) (hu : u ≠ 0) (n : ℕ) :
    contEval (-u^2) n = u^n*(Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (1/u) ∧
    contEval (-u^2) (n+1) = u^(n+1)*(Polynomial.Chebyshev.S ℝ (n+1:ℕ)).eval (1/u) := by
  induction n with
  | zero =>
    constructor
    · simp [contEval_zero]
    · simp [contEval_one,hu]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change contEval (-u^2) (n+2) = u^(n+2)*(Polynomial.Chebyshev.S ℝ (n+2:ℕ)).eval (1/u)
    rw [contEval_rec,ih.1,ih.2,cheb_eval_rec]
    rw [pow_succ u (n+1),pow_succ u n]
    field_simp [hu] <;> ring

theorem contEval_cheb (u : ℝ) (hu : u ≠ 0) (n : ℕ) :
    contEval (-u^2) n = u^n*(Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (1/u) :=
  (contEval_cheb_pair u hu n).1

theorem cheb_sine_rec (t : ℝ) (n : ℕ) :
    Real.sin (((n:ℝ)+3)*t) =
      2*Real.cos t*Real.sin (((n:ℝ)+2)*t)-Real.sin (((n:ℝ)+1)*t) := by
  rw [show ((n:ℝ)+3)*t=((n:ℝ)+2)*t+t by ring,
      show ((n:ℝ)+1)*t=((n:ℝ)+2)*t-t by ring,Real.sin_add,Real.sin_sub]
  ring

theorem cheb_sine_pair (t : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (2*Real.cos t)*Real.sin t =
      Real.sin (((n:ℝ)+1)*t) ∧
    (Polynomial.Chebyshev.S ℝ (n+1:ℕ)).eval (2*Real.cos t)*Real.sin t =
      Real.sin (((n:ℝ)+2)*t) := by
  induction n with
  | zero =>
    constructor
    · simp
    · simpa [Real.sin_two_mul] using (show 2*Real.cos t*Real.sin t = Real.sin (2*t) by rw [Real.sin_two_mul]; ring)
  | succ n ih =>
    refine ⟨?_,?_⟩
    · push_cast
      push_cast at ih
      convert ih.2 using 1 <;> ring_nf
    · change (Polynomial.Chebyshev.S ℝ (n+2:ℕ)).eval (2*Real.cos t)*Real.sin t =
        Real.sin ((((n+1:ℕ):ℝ)+2)*t)
      rw [cheb_eval_rec]
      push_cast
      have h := cheb_sine_rec t n
      have he : (2*Real.cos t*(Polynomial.Chebyshev.S ℝ (n+1:ℕ)).eval (2*Real.cos t) -
          (Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (2*Real.cos t))*Real.sin t =
          2*Real.cos t*((Polynomial.Chebyshev.S ℝ (n+1:ℕ)).eval (2*Real.cos t)*Real.sin t) -
          ((Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (2*Real.cos t)*Real.sin t) := by ring
      push_cast at he ih
      rw [he,ih.1,ih.2]
      convert h.symm using 1 <;> ring_nf

theorem cheb_sine (t : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n:ℕ)).eval (2*Real.cos t)*Real.sin t =
      Real.sin (((n:ℝ)+1)*t) := (cheb_sine_pair t n).1

def padePole (n k : ℕ) : ℝ :=
  -1/(Real.cos ((k:ℝ)*Real.pi/((n:ℝ)+2)))^2

theorem padePole_negative (n k : ℕ) (hk : 0 < k) (hk2 : 2*k < n+2) :
    padePole n k < 0 := by
  let t := (k:ℝ)*Real.pi/((n:ℝ)+2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hk' : 2*(k:ℝ) < (n:ℝ)+2 := by exact_mod_cast hk2
  have ht2 : t < Real.pi/2 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < (n:ℝ)+2-2*k by linarith)]
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],ht2⟩)
  unfold padePole
  change -1/(Real.cos t)^2 < 0
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hc _)

theorem padePole_zero (n k : ℕ) (hk : 0 < k) (hk2 : 2*k < n+2) :
    contEval (padePole n k/4) (n+1) = 0 := by
  let t := (k:ℝ)*Real.pi/((n:ℝ)+2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hk' : 2*(k:ℝ) < (n:ℝ)+2 := by exact_mod_cast hk2
  have ht2 : t < Real.pi/2 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < (n:ℝ)+2-2*k by linarith)]
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],ht2⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  let u := 1/(2*Real.cos t)
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have ha : padePole n k/4 = -u^2 := by
    unfold padePole
    change (-1/(Real.cos t)^2)/4 = -u^2
    dsimp [u]
    field_simp [hc.ne'] <;> ring
  have harg : 1/u=2*Real.cos t := by dsimp [u]; field_simp [hc.ne']
  rw [ha,contEval_cheb u hu,harg]
  have h := cheb_sine t (n+1)
  have he : (((n+1:ℕ):ℝ)+1)*t = (k:ℝ)*Real.pi := by
    dsimp [t]
    push_cast
    field_simp <;> ring
  rw [he,Real.sin_nat_mul_pi] at h
  have hz := (mul_eq_zero.mp h).resolve_right hs.ne'
  rw [hz,mul_zero]

theorem padePole_uncancelled (n k : ℕ) (hk : 0 < k) (hk2 : 2*k < n+2) :
    contEval (padePole n k/4) (n+1) = 0 ∧ contEval (padePole n k/4) n ≠ 0 := by
  have hz := padePole_zero n k hk hk2
  refine ⟨hz,contEval_no_cancel _ ?_ n hz⟩
  have h := padePole_negative n k hk hk2
  linarith

theorem contEval_four (a : ℝ) : contEval a 4 = 1+3*a+a^2 := by
  have h0 := contEval_rec a 0
  have h1 := contEval_rec a 1
  have h2 := contEval_rec a 2
  norm_num [contEval_zero,contEval_one] at h0 h1 h2
  rw [h2,h1,h0]
  ring

theorem golden_poles (s : ℝ) :
    contEval (s/4) 4 = 0 ↔ s = -6+2*Real.sqrt 5 ∨ s = -6-2*Real.sqrt 5 := by
  rw [contEval_four]
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hf : (s-(-6+2*Real.sqrt 5))*(s-(-6-2*Real.sqrt 5)) =
      16*(1+3*(s/4)+(s/4)^2) := by nlinarith
  constructor
  · intro h
    have hz : (s-(-6+2*Real.sqrt 5))*(s-(-6-2*Real.sqrt 5)) = 0 := by rw [hf,h]; ring
    rcases mul_eq_zero.mp hz with h1|h2
    · left; linarith
    · right; linarith
  · rintro (h|h) <;> rw [h] <;> nlinarith

#print axioms contEval_zero
#print axioms contEval_one
#print axioms contEval_rec
#print axioms contEval_positive_pair
#print axioms pade_continuant
#print axioms contEval_cassini
#print axioms contEval_no_cancel
#print axioms cheb_eval_rec
#print axioms contEval_cheb_pair
#print axioms contEval_cheb
#print axioms cheb_sine_rec
#print axioms cheb_sine_pair
#print axioms cheb_sine
#print axioms padePole_negative
#print axioms padePole_zero
#print axioms padePole_uncancelled
#print axioms contEval_four
#print axioms golden_poles
end
end M14.EulerianSpin
