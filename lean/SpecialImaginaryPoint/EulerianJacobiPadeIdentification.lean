import SpecialImaginaryPoint.EulerianJacobiResolvent
import Mathlib.Tactic

/-! An explicit complex Green column for the finite tridiagonal matrix
I + itJ. Separating its real and imaginary equations identifies the
actual inverse of I+t²J² with the continuant quotient. -/
namespace M14.EulerianSpin
noncomputable section
open Matrix
open scoped BigOperators

def greenZ (t : ℝ) : ℂ := -(t:ℂ)*Complex.I/2
def greenColumn (t : ℝ) (N i : ℕ) : ℂ :=
  if i < N then greenZ t^i * (contEval (t^2/4) (N-1-i):ℂ) else 0

theorem greenZ_sq (t : ℝ) : greenZ t^2 = -((t^2/4:ℝ):ℂ) := by
  unfold greenZ
  push_cast
  linear_combination ((t:ℂ)^2/4)*Complex.I_sq

theorem greenColumn_outside (t : ℝ) (N i : ℕ) (h : N ≤ i) :
    greenColumn t N i = 0 := by simp [greenColumn,not_lt.mpr h]

theorem greenColumn_inside (t : ℝ) (N i : ℕ) (h : i < N) :
    greenColumn t N i = greenZ t^i * (contEval (t^2/4) (N-1-i):ℂ) := by
  simp [greenColumn,h]

theorem greenColumn_zero (t : ℝ) (N : ℕ) (h : 0 < N) :
    greenColumn t N 0 = (contEval (t^2/4) (N-1):ℂ) := by
  rw [greenColumn_inside t N 0 h]
  simp

theorem green_cont_rec (t : ℝ) (j : ℕ) :
    (contEval (t^2/4) (j+2):ℂ) =
    (contEval (t^2/4) (j+1):ℂ)+((t^2/4:ℝ):ℂ)*(contEval (t^2/4) j:ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (contEval_rec (t^(2:ℕ)/4) j)
  push_cast at h ⊢
  exact h

theorem greenColumn_first (t : ℝ) (N : ℕ) (h : 0 < N) :
    greenColumn t N 0-greenZ t*greenColumn t N 1 =
      (contEval (t^2/4) N:ℂ) := by
  by_cases hN : N=1
  · subst N
    rw [greenColumn_zero t 1 (by decide),greenColumn_outside t 1 1 (by decide)]
    norm_num [contEval_zero,contEval_one]
  · have h1 : 1 < N := by omega
    rw [greenColumn_zero t N h,greenColumn_inside t N 1 h1,pow_one]
    have hr := green_cont_rec t (N-2)
    have hA : N-2+1=N-1 := by omega
    have hB : N-2+2=N := by omega
    have hC : N-1-1=N-2 := by omega
    rw [hA,hB] at hr
    rw [hC,hr]
    linear_combination -(contEval (t^2/4) (N-2):ℂ)*greenZ_sq t

theorem greenColumn_interior (t : ℝ) (N i : ℕ) (hi : 0 < i) (hN : i < N) :
    greenColumn t N i-greenZ t*(greenColumn t N (i-1)+greenColumn t N (i+1)) = 0 := by
  have hL : i-1 < N := by omega
  have hp : i-1+1=i := by omega
  have hpow : greenZ t^i = greenZ t^(i-1)*greenZ t := by
    rw [← pow_succ, hp]
  by_cases hR : i+1 < N
  · rw [greenColumn_inside t N i hN,greenColumn_inside t N (i-1) hL,
      greenColumn_inside t N (i+1) hR,pow_succ (greenZ t) i,hpow]
    let j := N-1-(i+1)
    have h0 : N-1-i=j+1 := by dsimp [j]; omega
    have h1 : N-1-(i-1)=j+2 := by dsimp [j]; omega
    rw [h0,h1,green_cont_rec t j]
    linear_combination -(greenZ t^(i-1)*greenZ t*(contEval (t^2/4) j:ℂ))*greenZ_sq t
  · have h0 : N-1-i=0 := by omega
    have h1 : N-1-(i-1)=1 := by omega
    rw [greenColumn_inside t N i hN,greenColumn_inside t N (i-1) hL,
      greenColumn_outside t N (i+1) (by omega),h0,h1,contEval_zero,contEval_one,hpow]
    push_cast
    ring

def greenReal (t : ℝ) (N : ℕ) (i : Fin N) : ℝ := (greenColumn t N i.val).re
def greenImag (t : ℝ) (N : ℕ) (i : Fin N) : ℝ := (greenColumn t N i.val).im
def greenSource (t : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  if i.val=0 then contEval (t^2/4) N else 0

theorem finiteJacobi_neighbor (N : ℕ) (v : ℕ → ℝ) (hv : ∀ j, N ≤ j → v j=0)
    (i : Fin N) :
    (finiteJacobi N *ᵥ (fun j : Fin N => v j.val)) i =
      (1/2)*((if i.val=0 then 0 else v (i.val-1))+v (i.val+1)) := by
  classical
  have hi := i.isLt
  change (∑ j : Fin N, ((if i.val+1=j.val then (1:ℝ)/2 else 0)+
      (if j.val+1=i.val then 1/2 else 0))*v j.val) = _
  simp only [add_mul,Finset.sum_add_distrib]
  have hR : (∑ j : Fin N, (if i.val+1=j.val then (1:ℝ)/2 else 0)*v j.val) =
      (1/2)*v (i.val+1) := by
    by_cases h : i.val+1 < N
    · exact finiteJacobi_right_sum N i _ h
    · have he : ∀ j : Fin N, i.val+1 ≠ j.val := fun j => by
        have hj := j.isLt
        omega
      simp [he,hv _ (by omega : N ≤ i.val+1)]
  have hL : (∑ j : Fin N, (if j.val+1=i.val then (1:ℝ)/2 else 0)*v j.val) =
      (1/2)*(if i.val=0 then 0 else v (i.val-1)) := by
    by_cases h : 0 < i.val
    · rw [if_neg (by omega : i.val ≠ 0)]
      exact finiteJacobi_left_sum N i _ h
    · have hz : i.val=0 := by omega
      have he : ∀ j : Fin N, j.val+1 ≠ i.val := fun j => by omega
      simp [he,hz]
  rw [hR,hL]
  ring

theorem greenReal_action (t : ℝ) (N : ℕ) (i : Fin N) :
    (finiteJacobi N *ᵥ greenReal t N) i =
      (1/2)*((if i.val=0 then 0 else (greenColumn t N (i.val-1)).re)+
        (greenColumn t N (i.val+1)).re) := by
  exact finiteJacobi_neighbor N (fun j => (greenColumn t N j).re)
    (fun j h => by rw [greenColumn_outside t N j h]; simp) i

theorem greenImag_action (t : ℝ) (N : ℕ) (i : Fin N) :
    (finiteJacobi N *ᵥ greenImag t N) i =
      (1/2)*((if i.val=0 then 0 else (greenColumn t N (i.val-1)).im)+
        (greenColumn t N (i.val+1)).im) := by
  exact finiteJacobi_neighbor N (fun j => (greenColumn t N j).im)
    (fun j h => by rw [greenColumn_outside t N j h]; simp) i

theorem greenColumn_equation (t : ℝ) (N : ℕ) (i : Fin N) :
    greenColumn t N i.val-greenZ t*
      ((if i.val=0 then 0 else greenColumn t N (i.val-1))+greenColumn t N (i.val+1)) =
      (greenSource t N i:ℂ) := by
  unfold greenSource
  by_cases h : i.val=0
  · rw [h,if_pos rfl,if_pos rfl,zero_add]
    norm_num
    exact greenColumn_first t N (by have hi := i.isLt; omega)
  · rw [if_neg h,if_neg h]
    push_cast
    exact greenColumn_interior t N i.val (by omega) i.isLt

theorem greenZ_re (t : ℝ) : (greenZ t).re=0 := by
  simp [greenZ,Complex.div_re,Complex.mul_re]
theorem greenZ_im (t : ℝ) : (greenZ t).im= -t/2 := by
  simp [greenZ,Complex.div_im,Complex.mul_im] <;> ring

theorem green_real_equation (t : ℝ) (N : ℕ) :
    greenReal t N-t • (finiteJacobi N *ᵥ greenImag t N)=greenSource t N := by
  funext i
  have h := congrArg Complex.re (greenColumn_equation t N i)
  rw [Complex.sub_re,Complex.mul_re,greenZ_re,greenZ_im,Complex.ofReal_re] at h
  change (greenColumn t N i.val).re-t*(finiteJacobi N *ᵥ greenImag t N) i=_
  rw [greenImag_action]
  by_cases hi : i.val=0
  · simp [hi,Complex.add_im] at h ⊢
    linarith
  · simp [hi,Complex.add_im] at h ⊢
    linarith

theorem green_imag_equation (t : ℝ) (N : ℕ) :
    greenImag t N= -t • (finiteJacobi N *ᵥ greenReal t N) := by
  funext i
  have h := congrArg Complex.im (greenColumn_equation t N i)
  rw [Complex.sub_im,Complex.mul_im,greenZ_re,greenZ_im,Complex.ofReal_im] at h
  change (greenColumn t N i.val).im=(-t)*(finiteJacobi N *ᵥ greenReal t N) i
  rw [greenReal_action]
  by_cases hi : i.val=0
  · simp [hi,Complex.add_re] at h ⊢
    linarith
  · simp [hi,Complex.add_re] at h ⊢
    linarith

theorem green_shift_equation (t : ℝ) (N : ℕ) :
    jacobiShift N (t^2) *ᵥ greenReal t N=greenSource t N := by
  have h := green_real_equation t N
  rw [green_imag_equation t N,Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec] at h
  unfold jacobiShift
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  rw [← h]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem green_inverse_equation (t : ℝ) (N : ℕ) :
    greenReal t N=jacobiSpectralResolvent N (t^2) *ᵥ greenSource t N := by
  rw [← green_shift_equation t N,Matrix.mulVec_mulVec,
    jacobiSpectralResolvent_mul_shift N (t^2) (sq_nonneg t),Matrix.one_mulVec]

theorem green_resolvent_continuant (t : ℝ) (N : ℕ) (hN : 0 < N) :
    jacobiSpectralScalar N (t^2) = contEval (t^2/4) (N-1)/contEval (t^2/4) N := by
  let i : Fin N := ⟨0,hN⟩
  have h := congrFun (green_inverse_equation t N) i
  have hL : greenReal t N i = contEval (t^2/4) (N-1) := by
    unfold greenReal
    change (greenColumn t N 0).re=_
    rw [greenColumn_zero t N hN,Complex.ofReal_re]
  have hR : (jacobiSpectralResolvent N (t^2) *ᵥ greenSource t N) i =
      jacobiSpectralScalar N (t^2)*contEval (t^2/4) N := by
    change (∑ j : Fin N,jacobiSpectralResolvent N (t^2) i j*greenSource t N j)=_
    rw [Finset.sum_eq_single i]
    · have he := jacobi_resolvent_entry N (t^2) (sq_nonneg t) hN
      rw [← jacobiSpectralResolvent_eq_inv N (t^2) (sq_nonneg t)] at he
      change jacobiSpectralResolvent N (t^2) i i=jacobiSpectralScalar N (t^2) at he
      rw [he]
      simp [greenSource,i]
    · intro j _ hj
      have hz : j.val ≠ 0 := by
        intro hz
        apply hj
        apply Fin.ext
        exact hz
      simp [greenSource,hz]
    · simp
  rw [hL,hR] at h
  have hd : 0 < contEval (t^2/4) N := (contEval_positive_pair _ (by positivity) N).1
  exact (eq_div_iff hd.ne').2 h.symm

theorem jacobi_pade_exact (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    jacobiSpectralScalar (n+1) (4*r/(1-r)^2)=padeIter r n := by
  let s := 4*r/(1-r)^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h := green_resolvent_continuant (Real.sqrt s) (n+1) (by omega)
  rw [Real.sq_sqrt hs] at h
  change jacobiSpectralScalar (n+1) s = _
  rw [h,pade_continuant r hr hr1 n]
  have he : s/4=r/(1-r)^2 := by dsimp [s]; ring
  rw [he]
  simp

theorem jacobi_matrix_pade_exact (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ((jacobiShift (n+1) (4*r/(1-r)^2))⁻¹) ⟨0,by omega⟩ ⟨0,by omega⟩ =
      padeIter r n := by
  rw [jacobi_resolvent_entry _ _ (by positivity),jacobi_pade_exact r hr hr1]

#print axioms greenZ_sq
#print axioms greenColumn_outside
#print axioms greenColumn_inside
#print axioms greenColumn_zero
#print axioms green_cont_rec
#print axioms greenColumn_first
#print axioms greenColumn_interior
#print axioms finiteJacobi_neighbor
#print axioms greenReal_action
#print axioms greenImag_action
#print axioms greenColumn_equation
#print axioms greenZ_re
#print axioms greenZ_im
#print axioms green_real_equation
#print axioms green_imag_equation
#print axioms green_shift_equation
#print axioms green_inverse_equation
#print axioms green_resolvent_continuant
#print axioms jacobi_pade_exact
#print axioms jacobi_matrix_pade_exact
end
end M14.EulerianSpin
