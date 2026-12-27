import M15_V607L_CoefficientDerivative
import M15_V607K_FixedCoordinates

/-! Frequency-independent triangular Volterra equations obtained by
conjugation by the exact zero-energy fundamental matrix. The zeroth-order
spatial evolution cancels, so each positive energy coefficient is driven
only by its predecessor. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
open M15.CentralODE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem fixedTaylor_clm (L : E→L[ℂ] F) {f : ℂ→E} (hf : Differentiable ℂ f) (m : ℕ) :
    fixedTaylor (fun w => L (f w)) m=L (fixedTaylor f m) := by
  have h := hf.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)
  have hL := L.comp_hasFPowerSeriesOnBall h
  have h' := (L.differentiable.comp hf).hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)
  have he := h'.hasFPowerSeriesAt.eq_formalMultilinearSeries hL.hasFPowerSeriesAt
  change cauchyPowerSeries (L ∘ f) 0 1 m (fun _ => 1)=_
  simp only [NNReal.coe_one] at he
  rw [he]
  rfl

theorem fixedTaylor_mul_square (f : ℂ→E) (m : ℕ) :
    fixedTaylor (fun w => w^2 • f w) (m+2)=fixedTaylor f m := by
  unfold fixedTaylor
  simp only [cauchyPowerSeries_apply,sub_zero,one_div]
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro w hw
  have hn : w≠0 := by
    have h := mem_sphere_zero_iff_norm.mp hw
    intro he
    simpa [he] using h
  simp only [← mul_smul,pow_add]
  congr 1
  field_simp [hn]
  <;> ring

def triangularKernel (a b : ℂ) : State →L[ℂ] State :=
  (a • fstL + b • sndL).smulRight (-b,a)

theorem triangularKernel_apply (a b : ℂ) (z : State) :
    triangularKernel a b z=(-b*(a*z.1+b*z.2),a*(a*z.1+b*z.2)) := by
  apply Prod.ext <;> simp [triangularKernel,fstL,sndL,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem triangularKernel_bound (a b : ℂ) (z : State) :
    ‖triangularKernel a b z‖≤(‖a‖+‖b‖)^2*‖z‖ := by
  have h : ‖a*z.1+b*z.2‖≤(‖a‖+‖b‖)*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))
  rw [triangularKernel_apply,Prod.norm_def,norm_mul,norm_mul,norm_neg]
  apply max_le
  · exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by
      rw [pow_two,mul_assoc]; gcongr <;> linarith [norm_nonneg a,norm_nonneg b])
  · exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by
      rw [pow_two,mul_assoc]; gcongr <;> linarith [norm_nonneg a,norm_nonneg b])

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.SpatialContinuation M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def zeroEven (t : ℝ) : State := (g.evenBasis c 0 t,g.evenMom c 0 t)
def zeroOdd (t : ℝ) : State := (g.oddBasis c 0 t,g.oddMom c 0 t)

theorem zeroBasis_det (t : ℝ) : frameDet (g.zeroEven c t) (g.zeroOdd c t)=1 :=
  g.parityWronskian_one c 0 t

def energyCoordinates (v : State) (w : ℂ) (t : ℝ) : State :=
  frameCoordinates (g.zeroEven c t) (g.zeroOdd c t)
    (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t)

theorem energyCoordinates_entire (v : State) (t : ℝ) :
    Differentiable ℂ (fun w => g.energyCoordinates c v w t) := by
  have h : Differentiable ℂ (fun w : ℂ => -w^2) := by fun_prop
  apply frameCoordinates_entire
  exact ((differentiableOn_univ.mp (g.basis_analytic c v t).differentiableOn).comp h).prodMk
    ((differentiableOn_univ.mp (g.basisMom_analytic c v t).differentiableOn).comp h)

theorem energyCoordinates_even (v : State) (w : ℂ) (t : ℝ) :
    g.energyCoordinates c v (-w) t=g.energyCoordinates c v w t := by simp [energyCoordinates]

theorem energyCoordinates_recover (v : State) (w : ℂ) (t : ℝ) :
    (g.energyCoordinates c v w t).1 • g.zeroEven c t+
      (g.energyCoordinates c v w t).2 • g.zeroOdd c t=
      (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t) :=
  frameCoordinates_expand _ _ _ (g.zeroBasis_det c t)

def zeroKernel (t : ℝ) : State→L[ℂ] State :=
  triangularKernel (g.zeroEven c t).1 (g.zeroOdd c t).1

theorem energyCoordinates_deriv (v : State) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t => g.energyCoordinates c v w t)
      (w^2 • g.zeroKernel c t (g.energyCoordinates c v w t)) t := by
  let f := g.basis c v (-w^2)
  let p := g.basisMom c v (-w^2)
  let a := g.evenBasis c 0
  let ap := g.evenMom c 0
  let b := g.oddBasis c 0
  let bp := g.oddMom c 0
  let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c t
  have hf := g.basis_deriv c v (-w^2) t
  have hp : HasDerivAt p ((V+w^2)*f t) t := by simpa [f,p,V,energyCoeff,sub_neg_eq_add] using g.basisMom_deriv c v (-w^2) t
  have ha : HasDerivAt a (ap t) t := g.basis_deriv c (1,0) 0 t
  have hap : HasDerivAt ap (V*a t) t := by simpa [a,ap,V,evenBasis,evenMom,energyCoeff] using g.basisMom_deriv c (1,0) 0 t
  have hb : HasDerivAt b (bp t) t := g.basis_deriv c (0,1) 0 t
  have hbp : HasDerivAt bp (V*b t) t := by simpa [b,bp,V,oddBasis,oddMom,energyCoeff] using g.basisMom_deriv c (0,1) 0 t
  have H := ((hf.mul hbp).sub (hp.mul hb)).prodMk ((ha.mul hp).sub (hap.mul hf))
  change HasDerivAt (fun t => (f t*bp t-p t*b t,a t*p t-ap t*f t)) _ t
  have hrec := congrArg Prod.fst (g.energyCoordinates_recover c v w t)
  change (g.energyCoordinates c v w t).1*a t+(g.energyCoordinates c v w t).2*b t=f t at hrec
  rw [zeroKernel,triangularKernel_apply]
  convert H using 1
  apply Prod.ext
  · change w^2*(-b t*(a t*(g.energyCoordinates c v w t).1+b t*(g.energyCoordinates c v w t).2))=_
    rw [show a t*(g.energyCoordinates c v w t).1+b t*(g.energyCoordinates c v w t).2=f t by simpa [mul_comm] using hrec]
    ring
  · change w^2*(a t*(a t*(g.energyCoordinates c v w t).1+b t*(g.energyCoordinates c v w t).2))=_
    rw [show a t*(g.energyCoordinates c v w t).1+b t*(g.energyCoordinates c v w t).2=f t by simpa [mul_comm] using hrec]
    ring

theorem basis_position_uniform :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 0≤t → ‖w‖*t≤1 →
      ‖g.basis c v (-w^2) t‖≤C*‖v‖*(1+t) := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  have hFC := zero_le_one.trans frameConstant_ge_one
  refine ⟨frameConstant*Real.exp K,by positivity,fun v w t ht hwt => ?_⟩
  have H := regularFrame_position_bound ht hwt (g.basis c v (-w^2) t) (g.basisMom c v (-w^2) t)
  exact H.trans ((mul_le_mul_of_nonneg_left ((h v w t ht hwt).1 t ⟨ht,le_rfl⟩) (by positivity)).trans_eq (by ring))

theorem zeroKernel_polynomial_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥0, ∀ z : State, ‖g.zeroKernel c t z‖≤C*(1+t)^2*‖z‖ := by
  obtain ⟨C,hC,h⟩ := g.basis_position_uniform c
  refine ⟨(2*C)^2,by positivity,fun t ht z => ?_⟩
  have ha := h (1,0) 0 t ht (by simp)
  have hb := h (0,1) 0 t ht (by simp)
  have ha' : ‖(g.zeroEven c t).1‖≤C*(1+t) := by
    simpa [zeroEven,evenBasis,Prod.norm_def] using ha
  have hb' : ‖(g.zeroOdd c t).1‖≤C*(1+t) := by
    simpa [zeroOdd,oddBasis,Prod.norm_def] using hb
  refine (triangularKernel_bound _ _ _).trans ?_
  have H := add_le_add ha' hb'
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) H 2) (norm_nonneg _)).trans_eq ?_
  ring

def energyCoordinateCoefficient (v : State) (t : ℝ) (m : ℕ) : State :=
  fixedTaylor (fun w => g.energyCoordinates c v w t) (2*m)

theorem energyCoordinate_coefficient_deriv (v : State) (m : ℕ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun t => g.energyCoordinateCoefficient c v t (m+1))
      (g.zeroKernel c t (g.energyCoordinateCoefficient c v t m)) t := by
  obtain ⟨C,hC,h⟩ := g.basis_position_uniform c
  let R := 1/(2*(1+t))
  let ε := min (t/2) 1
  have hR : 0<R := by dsimp [R]; positivity
  have hε : 0<ε := lt_min (by positivity) zero_lt_one
  let D := fun w u => w^2 • g.zeroKernel c u (g.energyCoordinates c v w u)
  have hD : Differentiable ℂ (fun w => D w t) := by
    have hw : Differentiable ℂ (fun w : ℂ => w^2) := by fun_prop
    exact hw.smul ((g.zeroKernel c t).differentiable.comp (g.energyCoordinates_entire c v t))
  have H := fixedTaylor_spatial_derivative (R:=R) (ε:=ε) (L:=R^2*C^2*‖v‖*(2+t)^2) hR hε
    (fun u => g.energyCoordinates_entire c v u) hD
    (fun w _ u _ => g.energyCoordinates_deriv c v w u) ?_ (2*m+2)
  · change HasDerivAt (fun u => fixedTaylor (fun w => g.energyCoordinates c v w u) (2*m+2)) _ t at H
    unfold energyCoordinateCoefficient
    rw [Nat.mul_succ]
    convert H using 1
    dsimp only [D]
    rw [fixedTaylor_mul_square, fixedTaylor_clm _ (g.energyCoordinates_entire c v t)]
  · intro w hw u hu
    have hab := mem_ball.mp hu
    rw [Real.dist_eq,abs_lt] at hab
    have he1 := min_le_left (t/2) 1
    have he2 := min_le_right (t/2) 1
    dsimp [ε] at hab
    have hu0 : 0≤u := by linarith
    have hule : 1+u≤2+t := by linarith
    have hwu : ‖w‖*u≤1 := by
      rw [hw]; dsimp [R]; rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have ha : ‖(g.zeroEven c u).1‖≤C*(1+u) := by
      simpa [zeroEven,evenBasis,Prod.norm_def] using h (1,0) 0 u hu0 (by simp)
    have hb : ‖(g.zeroOdd c u).1‖≤C*(1+u) := by
      simpa [zeroOdd,oddBasis,Prod.norm_def] using h (0,1) 0 u hu0 (by simp)
    have hf := h v w u hu0 hwu
    have hrec := congrArg Prod.fst (g.energyCoordinates_recover c v w u)
    change (g.energyCoordinates c v w u).1*(g.zeroEven c u).1+(g.energyCoordinates c v w u).2*(g.zeroOdd c u).1=g.basis c v (-w^2) u at hrec
    have hh : (g.zeroEven c u).1*(g.energyCoordinates c v w u).1+(g.zeroOdd c u).1*(g.energyCoordinates c v w u).2=g.basis c v (-w^2) u := by simpa [mul_comm] using hrec
    unfold D zeroKernel
    rw [triangularKernel_apply,hh,norm_smul,norm_pow,hw,Prod.norm_def,norm_mul,norm_mul,norm_neg]
    rw [← max_mul_of_nonneg _ _ (norm_nonneg _)]
    have hm : max ‖(g.zeroOdd c u).1‖ ‖(g.zeroEven c u).1‖≤C*(1+u) := max_le hb ha
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hm hf (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
    calc
      _ = R^2*C^2*‖v‖*(1+u)^2 := by ring
      _ ≤ _ := by gcongr

end M15.Normalized.ComplexGeometry.LogGeometry
