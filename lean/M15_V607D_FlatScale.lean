import M15_V590S_ProperTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! All-orders filtration of errors in the inverse generator variable. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry

def StripFlat (B : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ N : ℕ, Tendsto (fun p => shifted p.2 p.1 ^ N * f p) (tailFilter B) (𝓝 0)

namespace StripFlat
variable {B : ℝ} {f g h : ℝ × ℝ → ℂ}

theorem congr (hf : StripFlat B f) (he : f =ᶠ[tailFilter B] g) : StripFlat B g :=
  fun N => (hf N).congr' (he.mono fun p hp => by rw [hp])

theorem tendsto (hf : StripFlat B f) : Tendsto f (tailFilter B) (𝓝 0) := by
  simpa using hf 0

theorem zero : StripFlat B (fun _ => 0) := by
  intro N
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(0:ℂ)) (f:=tailFilter B))

theorem add (hf : StripFlat B f) (hg : StripFlat B g) :
    StripFlat B (fun p => f p + g p) := by
  intro N
  simpa [mul_add] using (hf N).add (hg N)

theorem neg (hf : StripFlat B f) : StripFlat B (fun p => -f p) := by
  intro N
  simpa using (hf N).neg

theorem sub (hf : StripFlat B f) (hg : StripFlat B g) :
    StripFlat B (fun p => f p - g p) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul_limit (hf : StripFlat B f) {l : ℂ} (hg : Tendsto g (tailFilter B) (𝓝 l)) :
    StripFlat B (fun p => f p * g p) := by
  intro N
  simpa [mul_assoc] using (hf N).mul hg

theorem limit_mul {l : ℂ} (hg : Tendsto g (tailFilter B) (𝓝 l)) (hf : StripFlat B f) :
    StripFlat B (fun p => g p * f p) := by
  simpa only [mul_comm] using hf.mul_limit hg

theorem shift (hf : StripFlat B f) (m : ℕ) :
    StripFlat B (fun p => shifted p.2 p.1 ^ m * f p) := by
  intro N
  simpa [pow_add,mul_assoc] using hf (N+m)

theorem const_mul (hf : StripFlat B f) (a : ℂ) :
    StripFlat B (fun p => a*f p) :=
  limit_mul tendsto_const_nhds hf

theorem pow_succ (hf : StripFlat B f) (n : ℕ) :
    StripFlat B (fun p => f p ^ (n+1)) := by
  simpa only [pow_succ'] using hf.mul_limit (hf.tendsto.pow n)

theorem product_difference {f' g' : ℝ × ℝ → ℂ} {a b : ℂ}
    (hf : StripFlat B (fun p => f p - f' p)) (hg : StripFlat B (fun p => g p - g' p))
    (hf' : Tendsto f' (tailFilter B) (𝓝 a)) (hgt : Tendsto g (tailFilter B) (𝓝 b)) :
    StripFlat B (fun p => f p*g p-f' p*g' p) := by
  apply ((hf.mul_limit hgt).add (limit_mul hf' hg)).congr
  filter_upwards [] with p
  ring

theorem inverse_difference {a b : ℂ}
    (hf : StripFlat B (fun p => f p-g p))
    (hft : Tendsto f (tailFilter B) (𝓝 a)) (hgt : Tendsto g (tailFilter B) (𝓝 b))
    (ha : a ≠ 0) (hb : b ≠ 0) :
    StripFlat B (fun p => (f p)⁻¹-(g p)⁻¹) := by
  apply (hf.neg.mul_limit ((hft.mul hgt).inv₀ (mul_ne_zero ha hb))).congr
  filter_upwards [hft.eventually_ne ha,hgt.eventually_ne hb] with p hp hq
  field_simp [hp,hq]

theorem power_difference {a b : ℂ} (hf : StripFlat B (fun p => f p-g p))
    (hft : Tendsto f (tailFilter B) (𝓝 a)) (hgt : Tendsto g (tailFilter B) (𝓝 b)) (n : ℕ) :
    StripFlat B (fun p => f p^n-g p^n) := by
  induction n with
  | zero => simpa using (zero (B:=B))
  | succ n ih =>
    simpa only [pow_succ] using product_difference ih hf (hgt.pow n) hft

end StripFlat

theorem stripFlat_exp {k : ℝ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => Complex.exp (-(k:ℂ)*shifted p.2 p.1)) := by
  intro N
  have hh : Tendsto (fun x : ℝ => x^N * Real.exp (-k*x)) atTop (𝓝 0) := by
    convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N:ℝ) k hk using 1
    ext x
    rw [Real.rpow_natCast]
  have hc := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp hh
  have hc' : Tendsto (fun p : ℝ × ℝ => (p.1:ℂ)^N *
    Complex.exp (-(k:ℂ)*(p.1:ℂ))) (tailFilter B) (𝓝 0) := by
    simpa [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp] using
      hc.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (joint_shift_over_real hB).pow N |>.norm |>.mul hc'.norm
  simp only [one_pow,norm_one,norm_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [tail_eventually B 1] with p hp
  rw [norm_pow,norm_div,norm_mul,norm_pow,norm_mul,Complex.norm_exp,Complex.norm_exp]
  have hne : ‖(p.1:ℂ)‖ ≠ 0 := by simp; linarith [hp.1]
  rw [div_pow,div_mul_eq_mul_div]
  have he : (-(k:ℂ)*(p.1:ℂ)).re = (-(k:ℂ)*shifted p.2 p.1).re := by
    simp [Complex.mul_re,shifted_re]
  rw [he]
  field_simp [show p.1 ≠ 0 by linarith [hp.1]]
  <;> ring

end M15.Normalized.ComplexGeometry
