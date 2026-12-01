import Mathlib

/-! M15 855-equation edition, grav-antipodal-factorization,
grav-antipodal-monodromy, grav-eucl-tensor-factor.
Actual derivatives of fundamental solutions and factorized differential
expressions. No assumption of determinant preservation. -/
noncomputable section
namespace Manuscript15.PeriodicWronskianFactor20261201

def wronskian (u v p q : ℝ → ℝ) (t : ℝ) :=
  u t*q t-v t*p t

theorem wronskian_derivative (u v p q : ℝ → ℝ) (t K V : ℝ)
    (hu : HasDerivAt u (p t/K) t) (hv : HasDerivAt v (q t/K) t)
    (hp : HasDerivAt p (V*u t) t) (hq : HasDerivAt q (V*v t) t) :
    HasDerivAt (wronskian u v p q) 0 t := by
  have h := (hu.mul hq).sub (hv.mul hp)
  convert h using 1
  · rfl
  · ring

theorem wronskian_constant (u v p q K V : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (p t/K t) t)
    (hv : ∀ t, HasDerivAt v (q t/K t) t)
    (hp : ∀ t, HasDerivAt p (V t*u t) t)
    (hq : ∀ t, HasDerivAt q (V t*v t) t)
    (s t : ℝ) : wronskian u v p q t = wronskian u v p q s := by
  have hd : ∀ r : ℝ, HasDerivAt (wronskian u v p q) 0 r :=
    fun r => wronskian_derivative u v p q r (K r) (V r) (hu r) (hv r) (hp r) (hq r)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := wronskian u v p q) (f' := fun _ : ℝ => (0:ℝ))
    (s := Set.univ) (C := 0)
    (fun r _ => (hd r).hasDerivWithinAt)
    (fun _ _ => by simp) convex_univ (Set.mem_univ s) (Set.mem_univ t)
  have hzero : ‖wronskian u v p q t-wronskian u v p q s‖ = 0 :=
    le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

def fundamental (u v p q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u t, v t; p t, q t]

theorem fundamental_det (u v p q : ℝ → ℝ) (t : ℝ) :
    (fundamental u v p q t).det = wronskian u v p q t := by
  rw [Matrix.det_fin_two]
  simp [fundamental, wronskian]

theorem monodromy_det_one (u v p q K V : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (p t/K t) t)
    (hv : ∀ t, HasDerivAt v (q t/K t) t)
    (hp : ∀ t, HasDerivAt p (V t*u t) t)
    (hq : ∀ t, HasDerivAt q (V t*v t) t)
    (h0 : fundamental u v p q 0 = 1) (T : ℝ) :
    (fundamental u v p q T).det = 1 := by
  rw [fundamental_det, wronskian_constant u v p q K V hu hv hp hq 0 T,
    ← fundamental_det, h0, Matrix.det_one]

theorem first_order_derivative (u v W : ℝ → ℝ) (t acc w : ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v acc t)
    (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => v s-W s*u s) (acc-w*u t-W t*v t) t := by
  convert hv.sub (hW.mul hu) using 1 <;> ring

theorem factorized_expression (u v W : ℝ → ℝ) (t acc w R : ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v acc t)
    (hW : HasDerivAt W w t) :
    -deriv (fun s => v s-W s*u s) t-W t*(v t-W t*u t)+R*u t =
      -acc+(w+(W t)^2+R)*u t := by
  rw [(first_order_derivative u v W t acc w hu hv hW).deriv]
  ring

theorem logarithmic_derivative (a v : ℝ → ℝ) (t acc : ℝ)
    (ha0 : a t ≠ 0) (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v acc t) :
    HasDerivAt (fun s => v s/a s)
      (acc/a t-(v t/a t)^2) t := by
  convert hv.div ha ha0 using 1
  · rfl
  · field_simp [ha0] <;> ring

theorem tensor_factorization (a av u uv : ℝ → ℝ) (t aacc uacc m : ℝ)
    (ha0 : a t ≠ 0)
    (ha : HasDerivAt a (av t) t) (hav : HasDerivAt av aacc t)
    (hu : HasDerivAt u (uv t) t) (huv : HasDerivAt uv uacc t) :
    -deriv (fun s => uv s-(av s/a s)*u s) t-
      (av t/a t)*(uv t-(av t/a t)*u t)+m*u t =
      -uacc+(m+aacc/a t)*u t := by
  rw [factorized_expression u uv (fun s => av s/a s) t uacc
    (aacc/a t-(av t/a t)^2) m hu huv
    (logarithmic_derivative a av t aacc ha0 ha hav)]
  ring

end Manuscript15.PeriodicWronskianFactor20261201

#print axioms Manuscript15.PeriodicWronskianFactor20261201.wronskian_derivative
#print axioms Manuscript15.PeriodicWronskianFactor20261201.wronskian_constant
#print axioms Manuscript15.PeriodicWronskianFactor20261201.fundamental_det
#print axioms Manuscript15.PeriodicWronskianFactor20261201.monodromy_det_one
#print axioms Manuscript15.PeriodicWronskianFactor20261201.first_order_derivative
#print axioms Manuscript15.PeriodicWronskianFactor20261201.factorized_expression
#print axioms Manuscript15.PeriodicWronskianFactor20261201.logarithmic_derivative
#print axioms Manuscript15.PeriodicWronskianFactor20261201.tensor_factorization
