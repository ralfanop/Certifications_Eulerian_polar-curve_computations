import M15_V607T_LeadingVelocity

/-! Exact closed-form universal coefficients of the spatial leading
kernel (sinh w/w)^2; no numerical or asymptotic definition is needed. -/
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
open M15.CentralODE

theorem iteratedDeriv_cosh_even (j : ℕ) : iteratedDeriv (2*j) Complex.cosh=Complex.cosh := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ,ih]
    rw [Complex.deriv_cosh,Complex.deriv_sinh]

theorem fixedTaylor_cosh_even (j : ℕ) :
    fixedTaylor Complex.cosh (2*j)=1/((2*j).factorial:ℂ) := by
  rw [fixedTaylor_derivative Complex.differentiable_cosh,iteratedDeriv_cosh_even,Complex.cosh_zero]

theorem regularS_sinh_square (w : ℂ) :
    w^2 • (regularS w 1)^2 = (Complex.sinh w)^2 := by
  by_cases hw : w=0
  · simp [hw,regularS]
  · simp only [regularS,if_neg hw,Complex.ofReal_one,mul_one,smul_eq_mul]
    field_simp [hw]

theorem leadingSpatialCoefficient_fst_even (j : ℕ) :
    (leadingSpatialCoefficient (2*j)).1=(2:ℂ)^(2*j+1)/((2*j+2).factorial:ℂ) := by
  have hfst := fixedTaylor_clm fstL leadingSpatialKernel_entire (2*j)
  have hf : (fun w => fstL (leadingSpatialKernel w))=(fun w => (regularS w 1)^2) := by funext w; rfl
  have he : fstL (fixedTaylor leadingSpatialKernel (2*j))=(leadingSpatialCoefficient (2*j)).1 := rfl
  rw [hf,he] at hfst
  rw [← hfst,← fixedTaylor_mul_square (fun w => (regularS w 1)^2) (2*j)]
  simp only [regularS_sinh_square]
  have hfun : (fun w : ℂ => (Complex.sinh w)^2)=
      fun w => (1/2:ℂ) • (Complex.cosh (w*2)-1) := by
    funext w
    rw [smul_eq_mul,mul_comm w 2,Complex.cosh_two_mul]
    have h := Complex.cosh_sq_sub_sinh_sq w
    linear_combination -(1/2:ℂ)*h
  rw [hfun]
  let L : ℂ→L[ℂ] ℂ := (1/2:ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hC : Differentiable ℂ (fun w => Complex.cosh (w*2)) :=
    Complex.differentiable_cosh.comp (differentiable_id.mul (differentiable_const _))
  have hc : Differentiable ℂ (fun w => Complex.cosh (w*2)-1) := hC.sub (differentiable_const _)
  have H := fixedTaylor_clm L hc (2*j+2)
  have hL (z : ℂ) : L z=(1/2:ℂ) • z := rfl
  simp only [hL] at H
  rw [H,fixedTaylor_sub hC (differentiable_const (1:ℂ)),
    fixedTaylor_constant_positive (1:ℂ) (by omega),sub_zero]
  have hs := fixedTaylor_scale_real Complex.differentiable_cosh (t:=2) (by norm_num) (2*j+2)
  simp only [Complex.ofReal_ofNat] at hs
  rw [hs,show 2*j+2=2*(j+1) by ring,fixedTaylor_cosh_even]
  simp only [smul_eq_mul]
  rw [show 2*(j+1)=2*j+2 by ring,pow_succ (2:ℂ) (2*j+1)]
  ring

theorem leadingSpatialCoefficient_snd (m : ℕ) : (leadingSpatialCoefficient m).2=0 := by
  have h := fixedTaylor_clm sndL leadingSpatialKernel_entire m
  have hf : (fun w => sndL (leadingSpatialKernel w)) = (fun _ : ℂ => (0:ℂ)) := by funext w; rfl
  have he : sndL (fixedTaylor leadingSpatialKernel m)=(leadingSpatialCoefficient m).2 := rfl
  rw [hf,he] at h
  rw [← h]
  by_cases hm : m=0
  · subst m
    exact fixedTaylor_zero (differentiable_const _)
  · exact fixedTaylor_constant_positive 0 (Nat.pos_of_ne_zero hm)

theorem leadingSpatialCoefficient_even_closed (j : ℕ) :
    leadingSpatialCoefficient (2*j)=((2:ℂ)^(2*j+1)/((2*j+2).factorial:ℂ),0) :=
  Prod.ext (leadingSpatialCoefficient_fst_even j) (leadingSpatialCoefficient_snd _)

end M15.Threshold
