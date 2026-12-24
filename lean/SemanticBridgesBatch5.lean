import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option format.width 500

/- New direct manuscript bridge: Optics -/

noncomputable section
namespace M15.Semantic502Batch5.Optics

def D (a m r : ℝ) := a^2+(r-m)^2
def logLapse (a m r : ℝ) := (2*m/a)*(Real.arctan ((r-m)/a)-Real.pi/2)
def lapse (a m r : ℝ) := Real.exp (logLapse a m r)
def opticalRadius (a m r : ℝ) := Real.sqrt (D a m r) / lapse a m r
def superpotential (a m r : ℝ) := lapse a m r*(r-2*m)/D a m r

theorem D_pos (a m r : ℝ) (ha : 0<a) : 0<D a m r := by unfold D; positivity
theorem lapse_pos (a m r : ℝ) : 0<lapse a m r := Real.exp_pos _
theorem D_deriv (a m r : ℝ) : HasDerivAt (D a m) (2*(r-m)) r := by
  unfold D
  convert (hasDerivAt_const r (a^2)).add (((hasDerivAt_id r).sub_const m).pow 2) using 1 <;> simp only [id_eq] <;> ring

theorem logLapse_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (logLapse a m) (2*m/D a m r) r := by
  unfold logLapse
  have h := ((Real.hasDerivAt_arctan ((r-m)/a)).comp r (((hasDerivAt_id r).sub_const m).div_const a)).sub_const (Real.pi/2)
  convert h.const_mul (2*m/a) using 1
  unfold D
  have hD : a^2+(r-m)^2≠0 := by positivity
  have hS : 1+((r-m)/a)^2≠0 := by positivity
  field_simp [ne_of_gt ha,hD,hS]
  <;> ring
theorem log_lapse (a m r : ℝ) : Real.log (lapse a m r)=logLapse a m r :=
  Real.log_exp _
theorem agnesi_lapse (a m r : ℝ) (ha : 0<a) :
    deriv (fun s => Real.log (lapse a m s)) r =
      (2*m/a^2)*(1/(1+((r-m)/a)^2)) := by
  simp only [log_lapse]
  rw [(logLapse_deriv a m r ha).deriv]
  unfold D
  have hD : a^2+(r-m)^2≠0 := by positivity
  have hS : 1+((r-m)/a)^2≠0 := by positivity
  field_simp [ne_of_gt ha,hD,hS]
  <;> ring

theorem lapse_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (lapse a m) (2*m*lapse a m r/D a m r) r := by
  unfold lapse
  convert (logLapse_deriv a m r ha).exp using 1 <;> ring

theorem sqrtD_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (fun s => Real.sqrt (D a m s)) ((r-m)/Real.sqrt (D a m r)) r := by
  have hd := D_pos a m r ha
  have hs := Real.sqrt_pos.2 hd
  convert (D_deriv a m r).sqrt (ne_of_gt hd) using 1
  field_simp [ne_of_gt hs]
  <;> ring

theorem optical_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (opticalRadius a m) ((r-3*m)/(Real.sqrt (D a m r)*lapse a m r)) r := by
  have hd := D_pos a m r ha
  have hs := Real.sqrt_pos.2 hd
  have hf := lapse_pos a m r
  have hs2 := Real.sq_sqrt hd.le
  unfold opticalRadius
  convert (sqrtD_deriv a m r ha).div (lapse_deriv a m r ha) (ne_of_gt hf) using 1
  field_simp [ne_of_gt hd,ne_of_gt hs,ne_of_gt hf]
  generalize hu : Real.sqrt (D a m r)=u at hs2 ⊢
  rw [← hs2]
  ring

theorem optical_arclength_first (a m r : ℝ) (ha : 0<a) :
    lapse a m r * deriv (opticalRadius a m) r = (r-3*m)/Real.sqrt (D a m r) := by
  rw [(optical_deriv a m r ha).deriv]
  field_simp [ne_of_gt (lapse_pos a m r),ne_of_gt (Real.sqrt_pos.2 (D_pos a m r ha))]
  <;> ring

theorem optical_arclength_first_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (fun s => (s-3*m)/Real.sqrt (D a m s))
      ((a^2+2*m*(r-m))/(Real.sqrt (D a m r)^3)) r := by
  have hd := D_pos a m r ha
  have hs := Real.sqrt_pos.2 hd
  have hs2 := Real.sq_sqrt hd.le
  convert ((hasDerivAt_id r).sub_const (3*m)).div (sqrtD_deriv a m r ha) (ne_of_gt hs) using 1
  field_simp [ne_of_gt hs]
  rw [show Real.sqrt (D a m r)^3=Real.sqrt (D a m r)*D a m r by calc
    Real.sqrt (D a m r)^3 = Real.sqrt (D a m r)*Real.sqrt (D a m r)^2 := by ring
    _ = _ := by rw [hs2]]
  unfold D
  ring

def opticalGaussian (a m r : ℝ) :=
  -(lapse a m r * deriv (fun s => lapse a m s * deriv (opticalRadius a m) s) r) /
    opticalRadius a m r

theorem optical_curvature (a m r : ℝ) (ha : 0<a) :
    opticalGaussian a m r = -(lapse a m r)^2*(a^2+2*m*(r-m))/(D a m r)^2 := by
  unfold opticalGaussian
  rw [show (fun s => lapse a m s * deriv (opticalRadius a m) s) =
    (fun s => (s-3*m)/Real.sqrt (D a m s)) by funext s; exact optical_arclength_first a m s ha]
  rw [(optical_arclength_first_deriv a m r ha).deriv]
  unfold opticalRadius
  have hd := D_pos a m r ha
  have hs := Real.sqrt_pos.2 hd
  have hf := lapse_pos a m r
  have hs2 := Real.sq_sqrt hd.le
  field_simp [ne_of_gt hd,ne_of_gt hs,ne_of_gt hf]
  generalize hu : Real.sqrt (D a m r)=u at hs2 ⊢
  rw [← hs2]
  ring

theorem critical_radius (a m : ℝ) (ha : 0<a) :
    opticalGaussian a m (3*m) = -1/(opticalRadius a m (3*m))^2 := by
  rw [optical_curvature a m (3*m) ha]
  have hd := D_pos a m (3*m) ha
  have hs := Real.sqrt_pos.2 hd
  have hf := lapse_pos a m (3*m)
  unfold opticalRadius
  rw [div_pow, Real.sq_sqrt hd.le]
  rw [show a^2+2*m*(3*m-m)=D a m (3*m) by unfold D; ring]
  field_simp [ne_of_gt hd,ne_of_gt hf]
  <;> ring

theorem superpotential_deriv (a m r : ℝ) (ha : 0<a) :
    HasDerivAt (superpotential a m)
    (lapse a m r*(2*m*(r-2*m)+D a m r-2*(r-m)*(r-2*m))/(D a m r)^2) r := by
  have hd := D_pos a m r ha
  unfold superpotential
  convert ((lapse_deriv a m r ha).mul ((hasDerivAt_id r).sub_const (2*m))).div (D_deriv a m r) (ne_of_gt hd) using 1
  field_simp [ne_of_gt hd]
  <;> ring

theorem scalar_potential (a m r n l : ℝ) (ha : 0<a) (hn : n^2=a^2+m^2) :
  (superpotential a m r)^2 + lapse a m r * deriv (superpotential a m) r + l*(l+1)*lapse a m r^2 / D a m r =
    l*(l+1)*lapse a m r^2/D a m r + lapse a m r^2*(2*m*r+n^2-4*m^2)/(D a m r)^2 := by
  rw [(superpotential_deriv a m r ha).deriv]
  unfold superpotential
  have hd := D_pos a m r ha
  field_simp [ne_of_gt hd]
  rw [hn]
  unfold D
  ring

end M15.Semantic502Batch5.Optics

/- New direct manuscript bridge: StationPhase -/

noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Batch5.StationPhase

def S (R q I : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1+R*q*I, R^2*I; 2*q/R+q^2*I, 1+R*q*I]
def Slimit (a H : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2*H-1, 2*a*H*(H-1); 2/a,2*H-1]
theorem station_det (R q I : ℝ) (hR : R≠0) : (S R q I).det=1 := by
  simp [S, Matrix.det_fin_two]
  field_simp [hR]
  <;> ring

theorem station_endpoint (R q I D0 Dp B C : ℝ) (hR : R≠0)
  (hB : B=D0/R) (hC : C=R*Dp+q*D0) :
  R*(B+C*I) = (1+R*q*I)*D0+(R^2*I)*Dp ∧
  q*(B+C*I)+C/R = (2*q/R+q^2*I)*D0+(1+R*q*I)*Dp := by
  rw [hB,hC]
  constructor <;> field_simp [hR] <;> ring

theorem station_exact_limit (a H : ℝ) (ha : 0<a) (hH : 1<H) :
    S (a*H) 1 (2/a*(1-1/H))=Slimit a H := by
  have haH : a*H ≠ 0 := by positivity
  have hn : H≠0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S,Slimit] <;>
    field_simp [ha.ne',hn,haH] <;> ring

theorem station_entries_limit (a H : ℝ) (ha : 0<a) (hH : 1<H)
    (q I : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 1))
    (hI : Tendsto I atTop (𝓝 (2/a*(1-1/H)))) :
    Tendsto (fun n => 1+a*H*q n*I n) atTop (𝓝 (2*H-1)) ∧
    Tendsto (fun n => (a*H)^2*I n) atTop (𝓝 (2*a*H*(H-1))) ∧
    Tendsto (fun n => 2*q n/(a*H)+(q n)^2*I n) atTop (𝓝 (2/a)) := by
  have hn : H≠0 := by linarith
  constructor
  · have ht := (tendsto_const_nhds (x:=(1:ℝ))).add (((tendsto_const_nhds (x:=a*H)).mul hq).mul hI)
    convert ht using 1 <;> field_simp [ha.ne',hn] <;> ring
  constructor
  · have ht := (tendsto_const_nhds (x:=(a*H)^2)).mul hI
    convert ht using 1 <;> field_simp [ha.ne',hn] <;> ring
  · have ht := (((tendsto_const_nhds (x:=(2:ℝ))).mul hq).div_const (a*H)).add ((hq.pow 2).mul hI)
    convert ht using 1 <;> field_simp [ha.ne',hn] <;> ring

theorem station_parallel_limits (a H D0 : ℝ) (ha : 0<a) (hH : 1<H) (hD : D0≠0)
  (q I : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 1))
  (hI : Tendsto I atTop (𝓝 (2/a*(1-1/H)))) :
  Tendsto (fun n => (1+a*H*q n*I n)*D0/D0) atTop (𝓝 (2*H-1)) ∧
  Tendsto (fun n => (2*q n/(a*H)+(q n)^2*I n)*D0/D0) atTop (𝓝 (2/a)) := by
  have h := station_entries_limit a H ha hH q I hq hI
  simpa only [mul_div_cancel_right₀ _ hD] using And.intro h.1 h.2.2

def freeFlight (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,d;0,1]
def impulse (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;2/a,1]
theorem station_limit_factorization (a H : ℝ) (ha : 0<a) :
    freeFlight (a*(H-1))*impulse a*freeFlight (a*(H-1))=Slimit a H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeFlight,impulse,Slimit,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [ha.ne'] <;> ring

def rotNum (I c : ℝ) := 4*c/I+(c-1)/4
theorem phase_quantization (I c : ℝ) (hI : 0<I) (m : ℤ) :
  rotNum I c = (m:ℝ) ↔ c = (4*(m:ℝ)+1)*I/(16+I) := by
  have hp : 0<16+I := by linarith
  unfold rotNum
  constructor <;> intro h
  · apply (eq_div_iff hp.ne').2
    field_simp [hI.ne'] at h
    linarith
  · rw [h]
    field_simp [hI.ne',hp.ne']
    <;> ring

theorem golden_inertia (I : ℝ) (hI : 0<I) (m : ℤ) :
    rotNum I (3/2)=m ↔ (1≤m ∧ I=48/(8*(m:ℝ)-1)) := by
  have h : rotNum I (3/2)=6/I+1/8 := by unfold rotNum; ring
  rw [h]
  constructor
  · intro he
    have hpos : 0<6/I := by positivity
    have hm : (1:ℤ)≤m := by
      by_contra hn
      have hm0 : m≤0 := by omega
      have hm0' : (m:ℝ)≤0 := by exact_mod_cast hm0
      linarith
    have hm' : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    have hp : 0<8*(m:ℝ)-1 := by linarith
    refine ⟨hm,(eq_div_iff hp.ne').2 ?_⟩
    field_simp [hI.ne'] at he
    linarith
  · rintro ⟨hm,he⟩
    have hm' : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    have hp : 0<8*(m:ℝ)-1 := by linarith
    rw [he]
    field_simp [hp.ne']
    <;> ring

theorem golden_rational_inertia (I p q : ℝ) (hI : 0<I) (hq : 0<q) :
    rotNum I (3/2)=p/q ↔ 8*p>q ∧ I=48*q/(8*p-q) := by
  have h : rotNum I (3/2)=6/I+1/8 := by unfold rotNum; ring
  rw [h]
  constructor
  · intro he
    have hpos : 0<6/I := by positivity
    have hp : q<8*p := by
      have hv : (1:ℝ)/8 < p/q := by linarith
      have hv' := (lt_div_iff₀ hq).1 hv
      linarith
    refine ⟨hp,(eq_div_iff (sub_ne_zero.mpr hp.ne')).2 ?_⟩
    field_simp [hI.ne',hq.ne'] at he
    linarith
  · rintro ⟨hp,he⟩
    rw [he]
    field_simp [hq.ne',sub_ne_zero.mpr hp.ne']
    <;> ring

theorem charge_from_lagrangian (I xdot y alphadot : ℝ) (hy : y≠0) :
    HasDerivAt (fun z => (I/2)*(z-xdot/(4*y))^2) (I*(alphadot-xdot/(4*y))) alphadot := by
  convert (((hasDerivAt_id alphadot).sub_const (xdot/(4*y))).pow 2).const_mul (I/2) using 1
  simp only [id_eq]
  ring

theorem routh_reduction (I xdot ydot y q : ℝ) (hI : I≠0) (hy : y≠0) :
  let alpha := q/I+xdot/(4*y)
  (xdot^2+ydot^2)/(2*y^2)+I/2*(alpha-xdot/(4*y))^2-q*alpha =
    (xdot^2+ydot^2)/(2*y^2)-q*xdot/(4*y)-q^2/(2*I) := by
  dsimp
  field_simp [hI,hy]
  <;> ring

end M15.Semantic502Batch5.StationPhase

/- New direct manuscript bridge: EllisIntegral -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Semantic502Batch5.EllisIntegral

def R (a x : ℝ) := Real.sqrt (a^2+x^2)
def V (a x : ℝ) := a^2/(a^2+x^2)^2
def primitive (a x : ℝ) := x/(2*(a^2+x^2))+Real.arctan (x/a)/(2*a)

theorem radius_deriv (a x : ℝ) (ha : 0<a) :
  HasDerivAt (R a) (x/R a x) x := by
  have hd : 0<a^2+x^2 := by positivity
  have h := ((hasDerivAt_const x (a^2)).add ((hasDerivAt_id x).pow 2)).sqrt hd.ne'
  unfold R
  convert h using 1
  simp only [id_eq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hd)]
  <;> ring

theorem radius_second (a x : ℝ) (ha : 0<a) :
  HasDerivAt (fun t => deriv (R a) t) (a^2/(R a x)^3) x := by
  have hd : 0<a^2+x^2 := by positivity
  have hs : 0<R a x := Real.sqrt_pos.2 hd
  have hh : R a x^2=a^2+x^2 := Real.sq_sqrt hd.le
  simp only [(radius_deriv a _ ha).deriv]
  convert (hasDerivAt_id x).div (radius_deriv a x ha) hs.ne' using 1
  simp only [id_eq]
  field_simp [hs.ne']
  have he : R a x * R a x=a^2+x^2 := by rw [← pow_two,hh]
  rw [he]
  ring

theorem curvature_potential (a x : ℝ) (ha : 0<a) :
  deriv (deriv (R a)) x / R a x = V a x := by
  rw [(radius_second a x ha).deriv]
  unfold V
  have hd : 0<a^2+x^2 := by positivity
  have hs : 0<R a x := Real.sqrt_pos.2 hd
  have hh : R a x^2=a^2+x^2 := Real.sq_sqrt hd.le
  field_simp [hs.ne',hd.ne']
  nlinarith [congrArg (fun z : ℝ => z^2) hh]

theorem V_pos (a x : ℝ) (ha : 0<a) : 0<V a x := by unfold V; positivity

theorem null_energy (a x G : ℝ) (ha : 0<a) (hG : 0<G) :
  -2*(1/(8*Real.pi*G))*V a x = -V a x/(4*Real.pi*G) ∧
  -V a x/(4*Real.pi*G)<0 := by
  constructor
  · field_simp [Real.pi_ne_zero,hG.ne']
    <;> ring
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (V_pos a x ha)) (by positivity)

theorem primitive_deriv (a x : ℝ) (ha : 0<a) :
  HasDerivAt (primitive a) (V a x) x := by
  have hd : 0<a^2+x^2 := by positivity
  have h := ((hasDerivAt_id x).div (((hasDerivAt_const x (a^2)).add ((hasDerivAt_id x).pow 2)).const_mul 2) (by positivity : 2*(a^2+x^2)≠0)).add
    (((Real.hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id x).div_const a)).div_const (2*a))
  unfold primitive V
  convert h using 1
  simp only [id_eq]
  have hS : 1+(x/a)^2≠0 := by positivity
  field_simp [ha.ne',hd.ne',hS]
  <;> ring

theorem rational_term_limit (a : ℝ) :
  Tendsto (fun x : ℝ => x/(2*(a^2+x^2))) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := h.div ((tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add (((tendsto_const_nhds (x:=a)).mul h).pow 2))) (by norm_num : (2:ℝ)*(1+(a*0)^2)≠0)
  simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_one,zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hd : a^2+x^2≠0 := by positivity
  have hs : 1+(a*x⁻¹)^2≠0 := by positivity
  field_simp [hx.ne',hd,hs]
  <;> ring

theorem primitive_limit (a : ℝ) (ha : 0<a) :
  Tendsto (primitive a) atTop (𝓝 (Real.pi/(4*a))) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ((tendsto_div_const_atTop_of_pos ha).2 tendsto_id)
  have hh := (rational_term_limit a).add (h.div_const (2*a))
  convert hh using 1
  field_simp [ha.ne']
  <;> ring <;> simp

theorem half_integrable (a : ℝ) (ha : 0<a) : IntegrableOn (V a) (Ioi (0:ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => primitive_deriv a x ha) (fun x _ => (V_pos a x ha).le) (primitive_limit a ha)

theorem half_integral (a : ℝ) (ha : 0<a) :
  (∫ x in Ioi (0:ℝ), V a x)=Real.pi/(4*a) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun x _ => primitive_deriv a x ha) (fun x _ => (V_pos a x ha).le) (primitive_limit a ha)
  simpa [primitive] using h

theorem even_V (a x : ℝ) : V a (-x)=V a x := by simp [V]

theorem whole_integral (a : ℝ) (ha : 0<a) :
    (∫ x, V a x)=Real.pi/(2*a) := by
  have he : (fun x : ℝ => V a |x|)=V a := by
    funext x
    unfold V
    rw [sq_abs]
  calc
    (∫ x, V a x) = ∫ x, V a |x| := by rw [he]
    _ = 2*(∫ x in Ioi (0:ℝ), V a x) := integral_comp_abs
    _ = Real.pi/(2*a) := by rw [half_integral a ha]; ring

end M15.Semantic502Batch5.EllisIntegral

/- New direct manuscript bridge: RobustMinimax -/

noncomputable section
namespace M15.Semantic502Batch5.RobustMinimax

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def gains (T : E ≃ₗ[ℂ] F) : Set ℝ := Set.range (fun u : {u : E // ‖u‖=1} => ‖T u.val‖)
def lowerGain (T : E ≃ₗ[ℂ] F) : ℝ := sInf (gains T)
def admissible (P : E →ₗ[ℂ] E) (rho : ℝ) := ∀ x, ‖P x‖ ≤ rho*‖x‖

theorem min_gain (T : E ≃ₗ[ℂ] F) (f : E) :
    lowerGain T * ‖f‖ ≤ ‖T f‖ := by
  by_cases hf : f=0
  · simp [hf]
  have hn : 0<‖f‖ := norm_pos_iff.mpr hf
  let u := ((‖f‖⁻¹:ℝ):ℂ) • f
  have hu : ‖u‖=1 := by
    change ‖((‖f‖⁻¹:ℝ):ℂ) • f‖=1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hb : BddBelow (gains T) := by
    refine ⟨0,?_⟩
    rintro y ⟨v,rfl⟩
    exact norm_nonneg _
  have h := csInf_le hb (show ‖T u‖ ∈ gains T from ⟨⟨u,hu⟩,rfl⟩)
  change lowerGain T ≤ ‖T u‖ at h
  change lowerGain T ≤ ‖T (((‖f‖⁻¹:ℝ):ℂ) • f)‖ at h
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),← div_eq_inv_mul] at h
  exact (le_div_iff₀ hn).1 h

theorem upper (T : E ≃ₗ[ℂ] F) (M rho eps : ℝ)
    (hM : 0≤M) (hrho : 0≤rho) (heps : 0≤eps) (hg : 0<lowerGain T) :
    ∃ D : F → E, ∀ (u : E) (P : E →ₗ[ℂ] E) (n : F),
      ‖u‖≤M → admissible P rho → ‖n‖≤eps →
      ‖D (T (u+P u)+n)-u‖≤min M (rho*M+eps/lowerGain T) := by
  by_cases h : M≤rho*M+eps/lowerGain T
  · refine ⟨fun _=>0,?_⟩
    intro u P n hu hp hn
    simpa [min_eq_left h] using hu
  · refine ⟨T.symm,?_⟩
    intro u P n hu hp hn
    have ht := min_gain T (T.symm n)
    rw [LinearEquiv.apply_symm_apply] at ht
    have hi : ‖T.symm n‖ ≤ eps/lowerGain T := by
      apply (le_div_iff₀ hg).2
      rw [mul_comm]
      exact ht.trans hn
    rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    rw [map_add,LinearEquiv.symm_apply_apply]
    have he : u+P u+T.symm n-u=P u+T.symm n := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((hp u).trans (mul_le_mul_of_nonneg_left hu hrho)) hi)

-- The worst-case uncertainty can be realized by a complex scalar map,
-- not just independent additive perturbations.
def scalarP (c : ℂ) : E →ₗ[ℂ] E := c • LinearMap.id

theorem scalar_bound (c : ℂ) (rho : ℝ) (hc : ‖c‖≤rho) :
    admissible (scalarP (E:=E) c) rho := by
  intro x
  simp only [scalarP,LinearMap.smul_apply,LinearMap.id_coe,id_eq,norm_smul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem scalar_observation_pair (T : E ≃ₗ[ℂ] F) (u : E) (hu : ‖u‖=1)
  (M d e : ℝ) (hM : 0<M) (hd : 0≤d) (hdM : d≤M) (he : 0≤e) (hed : e≤d) :
  ∃ v₁ v₂ : E, ∃ P₁ P₂ : E →ₗ[ℂ] E, ∃ n₁ n₂ : F,
    ‖v₁‖=M ∧ ‖v₂‖=M ∧
    admissible P₁ (e/M) ∧ admissible P₂ (e/M) ∧
    ‖n₁‖=(d-e)*‖T u‖ ∧ ‖n₂‖=(d-e)*‖T u‖ ∧
    T (v₁+P₁ v₁)+n₁=T (v₂+P₂ v₂)+n₂ ∧ ‖v₁-v₂‖=2*d := by
  let b := Real.sqrt (M^2-d^2)
  have hb : b^2=M^2-d^2 := Real.sq_sqrt (by nlinarith)
  let z₁ : ℂ := (b:ℂ)+(d:ℂ)*Complex.I
  let z₂ : ℂ := (b:ℂ)-(d:ℂ)*Complex.I
  have hz₁ : ‖z₁‖=M := by
    apply sq_eq_sq₀ (norm_nonneg _) hM.le |>.mp
    rw [Complex.sq_norm]
    simp [z₁,Complex.normSq_apply]
    nlinarith
  have hz₂ : ‖z₂‖=M := by
    apply sq_eq_sq₀ (norm_nonneg _) hM.le |>.mp
    rw [Complex.sq_norm]
    simp [z₂,Complex.normSq_apply]
    nlinarith
  have hne₁ : z₁≠0 := norm_ne_zero_iff.mp (by rw [hz₁]; exact hM.ne')
  have hne₂ : z₂≠0 := norm_ne_zero_iff.mp (by rw [hz₂]; exact hM.ne')
  let c₁ : ℂ := -((e:ℂ)*Complex.I)/z₁
  let c₂ : ℂ := ((e:ℂ)*Complex.I)/z₂
  have hc₁ : ‖c₁‖=e/M := by
    simp [c₁, norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,hz₁]
  have hc₂ : ‖c₂‖=e/M := by
    simp [c₂, norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,hz₂]
  let k : ℂ := ((d-e:ℝ):ℂ)*Complex.I
  have hk : ‖k‖=d-e := by
    change ‖((d-e:ℝ):ℂ)*Complex.I‖=d-e
    rw [norm_mul, Complex.norm_I, mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hed)]
  refine ⟨z₁ • u,z₂ • u,scalarP c₁,scalarP c₂,-(k • T u),k • T u,?_,?_,scalar_bound c₁ _ hc₁.le,scalar_bound c₂ _ hc₂.le,?_,?_,?_,?_⟩
  · rw [norm_smul,hz₁,hu,mul_one]
  · rw [norm_smul,hz₂,hu,mul_one]
  · rw [norm_neg,norm_smul,hk]
  · rw [norm_smul,hk]
  · simp only [scalarP,LinearMap.smul_apply,LinearMap.id_coe,id_eq,smul_smul,← add_smul,map_smul,← neg_smul]
    repeat rw [← add_smul]
    congr 1
    have h₁ : c₁*z₁=-(e:ℂ)*Complex.I := by dsimp [c₁]; field_simp [hne₁] <;> ring
    have h₂ : c₂*z₂=(e:ℂ)*Complex.I := by dsimp [c₂]; field_simp [hne₂]
    rw [mul_comm z₁ c₁,mul_comm z₂ c₂,h₁,h₂]
    dsimp [k,z₁,z₂]
    push_cast
    <;> ring
  · rw [← sub_smul,norm_smul,hu,mul_one]
    have hx : z₁-z₂=(2:ℂ)*(d:ℂ)*Complex.I := by dsimp [z₁,z₂]; ring
    rw [hx,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    norm_num

theorem lower (T : E ≃ₗ[ℂ] F) (M rho eps r : ℝ)
    (hM : 0≤M) (hrho : 0≤rho) (heps : 0≤eps) (hg : 0<lowerGain T)
    (hne : (gains T).Nonempty) (D : F → E)
    (hD : ∀ (u : E) (P : E →ₗ[ℂ] E) (n : F),
      ‖u‖≤M → admissible P rho → ‖n‖≤eps →
      ‖D (T (u+P u)+n)-u‖≤r) :
    min M (rho*M+eps/lowerGain T)≤r := by
  have hzero : admissible (0 : E →ₗ[ℂ] E) rho := by
    intro x; simp; positivity
  have hr : 0≤r := (norm_nonneg _).trans (hD 0 0 0 (by simpa) hzero (by simpa))
  by_contra! hb
  let d := (r+min M (rho*M+eps/lowerGain T))/2
  have hdr : r<d := by dsimp [d]; linarith
  have hd : 0<d := hr.trans_lt hdr
  have hdmin : d<min M (rho*M+eps/lowerGain T) := by dsimp [d]; linarith
  have hdM : d<M := hdmin.trans_le (min_le_left _ _)
  have hMp : 0<M := hd.trans hdM
  have hdu : d<rho*M+eps/lowerGain T := hdmin.trans_le (min_le_right _ _)
  let e := min d (rho*M)
  have he : 0≤e := le_min hd.le (mul_nonneg hrho hM)
  have hed : e≤d := min_le_left _ _
  have herho : e/M≤rho := (div_le_iff₀ hMp).2 (min_le_right _ _)
  obtain ⟨u,hu,huBound⟩ : ∃ u : E, ‖u‖=1 ∧ (d-e)*‖T u‖≤eps := by
    by_cases hdE : d≤rho*M
    · obtain ⟨_,u,rfl⟩ := hne
      exact ⟨u.val,u.property,by simp [e,min_eq_left hdE,heps]⟩
    · have heq : e=rho*M := min_eq_right (le_of_not_ge hdE)
      have hde : 0<d-e := by rw [heq]; linarith
      have hgt : lowerGain T < eps/(d-e) := by
        apply (lt_div_iff₀ hde).2
        have h' : d-e<eps/lowerGain T := by rw [heq]; linarith
        have hh := (lt_div_iff₀ hg).1 h'
        simpa [mul_comm] using hh
      obtain ⟨_,⟨u,rfl⟩,hut⟩ := exists_lt_of_csInf_lt hne hgt
      exact ⟨u.val,u.property,by rw [mul_comm]; exact ((lt_div_iff₀ hde).1 hut).le⟩
  obtain ⟨v₁,v₂,P₁,P₂,n₁,n₂,hv₁,hv₂,hp₁,hp₂,hn₁,hn₂,hy,hsep⟩ :=
    scalar_observation_pair T u hu M d e hMp hd.le hdM.le he hed
  have hpc (P : E →ₗ[ℂ] E) (hp : admissible P (e/M)) : admissible P rho :=
    fun v => (hp v).trans (mul_le_mul_of_nonneg_right herho (norm_nonneg _))
  have h₁ := hD v₁ P₁ n₁ hv₁.le (hpc P₁ hp₁) (by rw [hn₁]; exact huBound)
  have h₂ := hD v₂ P₂ n₂ hv₂.le (hpc P₂ hp₂) (by rw [hn₂]; exact huBound)
  rw [← hy] at h₂
  let y := T (v₁+P₁ v₁)+n₁
  have ht := norm_sub_le (D y-v₂) (D y-v₁)
  have hEq : D y-v₂-(D y-v₁)=v₁-v₂ := by abel
  rw [hEq,hsep] at ht
  change ‖D y-v₁‖≤r at h₁
  change ‖D y-v₂‖≤r at h₂
  linarith

end M15.Semantic502Batch5.RobustMinimax

/- Historical replay (pinned Lean 4.19 compatibility adaptations): EBInverseReconstruction -/

/- Historical replay: EBInverseReconstruction.lean -/

noncomputable section

namespace M15.Semantic502Batch5.EBInverseReconstruction

def invariant (a m l : ℝ) : ℝ := a^2 + m^2/(l+1)^2
def gamma (l : ℝ) : ℝ := (2*l+1)^2*(2*l+3)^2/(l*(l+2))
def scaleSq (l i j : ℝ) : ℝ := ((l+2)^2*j-(l+1)^2*i)/(2*l+3)
def massSq (l i j : ℝ) : ℝ := (l+1)^2*(l+2)^2/(2*l+3)*(i-j)

/-- The exact ratio supplied by the normalized Maxwell threshold hierarchy. -/
theorem invariant_from_threshold_ratio (a m l t tnext : ℝ)
    (ha : 0<a) (hl : 1≤l) (ht : 0<t)
    (h : tnext = t*a^2/gamma l*(1+(m/a)^2/(l+1)^2)) :
    gamma l*(tnext/t)=invariant a m l := by
  have hg : gamma l ≠ 0 := by unfold gamma; positivity
  have h1 : l+1 ≠ 0 := by linarith
  rw [h]
  unfold invariant
  field_simp [ne_of_gt ha,ne_of_gt ht,hg,h1]
  <;> ring

theorem reconstruct_scaleSq (a m l : ℝ) (hl : 1≤l) :
    scaleSq l (invariant a m l) (invariant a m (l+1))=a^2 := by
  have h1 : l+1 ≠ 0 := by linarith
  have h2 : l+2 ≠ 0 := by linarith
  have h3 : 2*l+3 ≠ 0 := by linarith
  unfold scaleSq invariant
  rw [show l+1+1=l+2 by ring]
  field_simp [h1,h2,h3]
  <;> ring

theorem reconstruct_massSq (a m l : ℝ) (hl : 1≤l) :
    massSq l (invariant a m l) (invariant a m (l+1))=m^2 := by
  have h1 : l+1 ≠ 0 := by linarith
  have h2 : l+2 ≠ 0 := by linarith
  have h3 : 2*l+3 ≠ 0 := by linarith
  unfold massSq invariant
  rw [show l+1+1=l+2 by ring]
  field_simp [h1,h2,h3]
  <;> ring

theorem reconstruct_scale (a m l : ℝ) (ha : 0≤a) (hl : 1≤l) :
    Real.sqrt (scaleSq l (invariant a m l) (invariant a m (l+1)))=a := by
  rw [reconstruct_scaleSq a m l hl,Real.sqrt_sq ha]

theorem reconstruct_mass (a m l : ℝ) (hm : 0≤ m) (hl : 1≤l) :
    Real.sqrt (massSq l (invariant a m l) (invariant a m (l+1)))=m := by
  rw [reconstruct_massSq a m l hl,Real.sqrt_sq hm]

theorem inverse_unique (a m a' m' l : ℝ)
    (ha : 0≤a) (hm : 0≤ m) (ha' : 0≤a') (hm' : 0≤ m') (hl : 1≤l)
    (h1 : invariant a m l=invariant a' m' l)
    (h2 : invariant a m (l+1)=invariant a' m' (l+1)) :
    a=a' ∧ m=m' := by
  constructor
  · rw [← reconstruct_scale a m l ha hl, h1,h2,reconstruct_scale a' m' l ha' hl]
  · rw [← reconstruct_mass a m l hm hl,h1,h2,reconstruct_mass a' m' l hm' hl]

theorem gamma_first : gamma 1=75 ∧ gamma 2=1225/8 := by norm_num [gamma]

theorem first_three (a m : ℝ) (ha : 0≤a) (hm : 0≤ m) :
    a=Real.sqrt ((9*invariant a m 2-4*invariant a m 1)/5) ∧
    m=6/Real.sqrt 5*Real.sqrt (invariant a m 1-invariant a m 2) := by
  have hs : (9*invariant a m 2-4*invariant a m 1)/5 = a^2 := by
    unfold invariant
    norm_num
    <;> ring
  have hm2 : invariant a m 1-invariant a m 2 = (5/36:ℝ)*m^2 := by
    unfold invariant
    norm_num
    <;> ring
  constructor
  · rw [hs,Real.sqrt_sq ha]
  · rw [hm2,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5/36),Real.sqrt_sq hm]
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    have hroot : Real.sqrt (5/36:ℝ) = Real.sqrt 5/6 := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5)]
      rw [show Real.sqrt (36:ℝ)=6 by rw [show (36:ℝ)=6^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤6)]]
    rw [hroot]
    field_simp [h5]
    <;> ring

theorem scale_error (l i j di dj ei ej : ℝ) (hl : 1≤l)
    (hi : |di| ≤ ei) (hj : |dj| ≤ ej) :
    |scaleSq l (i+di) (j+dj)-scaleSq l i j| ≤
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by
  have hp : 0<2*l+3 := by linarith
  have he : scaleSq l (i+di) (j+dj)-scaleSq l i j =
      ((l+2)^2*dj-(l+1)^2*di)/(2*l+3) := by unfold scaleSq; ring
  rw [he,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have ht := abs_add_le ((l+2)^2*dj) (-((l+1)^2*di))
  rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (l+2)),
    abs_of_nonneg (sq_nonneg (l+1))] at ht
  exact ht.trans (by
    have h1 := mul_le_mul_of_nonneg_left hi (sq_nonneg (l+1))
    have h2 := mul_le_mul_of_nonneg_left hj (sq_nonneg (l+2))
    linarith)

theorem mass_error (l i j di dj ei ej : ℝ) (hl : 1≤l)
    (hi : |di| ≤ ei) (hj : |dj| ≤ ej) :
    |massSq l (i+di) (j+dj)-massSq l i j| ≤
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by
  have hp : 0<2*l+3 := by linarith
  have hc : 0≤(l+1)^2*(l+2)^2/(2*l+3) := by positivity
  have he : massSq l (i+di) (j+dj)-massSq l i j =
      ((l+1)^2*(l+2)^2/(2*l+3))*(di-dj) := by unfold massSq; ring
  rw [he,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  have ht := abs_add_le di (-dj)
  rw [← sub_eq_add_neg,abs_neg] at ht
  exact ht.trans (by linarith)

theorem scale_error_sharp (l i j ei ej : ℝ) (hl : 1≤l) (hi : 0≤ei) (hj : 0≤ej) :
    |scaleSq l (i-ei) (j+ej)-scaleSq l i j| =
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by
  have he : scaleSq l (i-ei) (j+ej)-scaleSq l i j =
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by unfold scaleSq; ring
  rw [he,abs_of_nonneg (by positivity)]

theorem mass_error_sharp (l i j ei ej : ℝ) (hl : 1≤l) (hi : 0≤ei) (hj : 0≤ej) :
    |massSq l (i+ei) (j-ej)-massSq l i j| =
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by
  have he : massSq l (i+ei) (j-ej)-massSq l i j =
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by unfold massSq; ring
  rw [he,abs_of_nonneg (by positivity)]

/-- Relative finite-frequency error of the threshold ratio, using the actual positive square root. -/
theorem finite_ratio_error (x y eta : ℝ) (he0 : 0≤eta) (he1 : eta<1)
    (hx : |x| ≤ eta) (hy : |y| ≤ eta) :
    |Real.sqrt ((1+x)/(1+y))-1| ≤ Real.sqrt ((1+eta)/(1-eta))-1 := by
  rw [abs_le] at hx hy
  have hypos : 0<1+y := by linarith [hy.1]
  have hxpos : 0<1+x := by linarith [hx.1]
  have hmin : 0<1-eta := by linarith
  have hmax : 0<1+eta := by linarith
  have hu : (1+x)/(1+y)≤(1+eta)/(1-eta) :=
    (div_le_div_of_nonneg_right (by linarith [hx.2] : 1+x≤1+eta) hypos.le).trans
      (div_le_div_of_nonneg_left hmax.le hmin (by linarith [hy.1]))
  have hl : (1-eta)/(1+eta)≤(1+x)/(1+y) :=
    (div_le_div_of_nonneg_left hmin.le hypos (by linarith [hy.2])).trans
      (div_le_div_of_nonneg_right (by linarith [hx.1] : 1-eta≤1+x) hypos.le)
  have hU := Real.sqrt_le_sqrt hu
  have hL := Real.sqrt_le_sqrt hl
  have hA : 1≤Real.sqrt ((1+eta)/(1-eta)) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((1+eta)/(1-eta)) := Real.sqrt_le_sqrt ((le_div_iff₀ hmin).2 (by linarith))
  have hprod : Real.sqrt ((1+eta)/(1-eta))*Real.sqrt ((1-eta)/(1+eta))=1 := by
    rw [← Real.sqrt_mul (by positivity : 0≤(1+eta)/(1-eta))]
    have he : (1+eta)/(1-eta)*((1-eta)/(1+eta))=1 := by
      field_simp [ne_of_gt hmin,ne_of_gt hmax]
    rw [he,Real.sqrt_one]
  have hB : 1-Real.sqrt ((1-eta)/(1+eta))≤Real.sqrt ((1+eta)/(1-eta))-1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hA)
    have hc : 0<Real.sqrt ((1+eta)/(1-eta)) := by positivity
    apply (le_of_mul_le_mul_right _ hc)
    nlinarith [hprod,hh]
  apply abs_le.mpr
  constructor <;> linarith

end M15.Semantic502Batch5.EBInverseReconstruction


/- Historical replay (pinned Lean 4.19 compatibility adaptations): EBTwoThreshold -/

/- Historical replay: EBTwoThreshold.lean -/

noncomputable section
open Filter Set
open scoped Topology

namespace M15.Semantic502Batch5.EBTwoThreshold

def logTerm (l : ℕ) (mu : ℝ) (j : ℕ) : ℝ :=
  Real.log (1+mu^2/((j:ℝ)+l+1)^2)

def logTail (l : ℕ) (mu : ℝ) : ℝ := ∑' j, logTerm l mu j

def spectralTail (l : ℕ) (mu : ℝ) : ℝ :=
  ∏' j : ℕ, (1+mu^2/((j:ℝ)+l+1)^2)⁻¹

theorem logTerm_nonneg (l : ℕ) (mu : ℝ) (j : ℕ) : 0 ≤ logTerm l mu j := by
  unfold logTerm
  apply Real.log_nonneg
  have h : 0 ≤ mu^2/((j:ℝ)+l+1)^2 := by positivity
  linarith

theorem logTerm_bound (l : ℕ) (mu : ℝ) (j : ℕ) :
    logTerm l mu j ≤ mu^2/((j:ℝ)+l+1)^2 := by
  unfold logTerm
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+mu^2/((j:ℝ)+l+1)^2 by positivity)
  linarith

theorem logTerm_summable (l : ℕ) (mu : ℝ) : Summable (logTerm l mu) := by
  have h := (Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)
  have hs := (summable_nat_add_iff (l+1)).2 h
  have hg : Summable (fun j : ℕ => mu^2/((j:ℝ)+l+1)^2) := by
    convert hs.mul_left (mu^2) using 1
    funext j
    push_cast
    ring
  exact Summable.of_nonneg_of_le (logTerm_nonneg l mu) (logTerm_bound l mu) hg

theorem spectralTail_exp (l : ℕ) (mu : ℝ) :
    spectralTail l mu = Real.exp (-logTail l mu) := by
  have hf : ∀ j : ℕ, 0 < (1+mu^2/((j:ℝ)+l+1)^2)⁻¹ := fun j => by positivity
  have hs := (logTerm_summable l mu).hasSum.neg
  have hsum : HasSum (fun j : ℕ => Real.log ((1+mu^2/((j:ℝ)+l+1)^2)⁻¹)) (-logTail l mu) := by
    simpa only [Real.log_inv,logTerm,logTail] using hs
  have hprod := Real.continuous_exp.continuousAt.tendsto.comp hsum
  have h' : HasProd (fun j : ℕ => (1+mu^2/((j:ℝ)+l+1)^2)⁻¹) (Real.exp (-logTail l mu)) := by
    simp only [HasProd, HasSum] at hsum ⊢
    apply hprod.congr
    intro s
    simp only [Function.comp_apply]
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    exact Real.exp_log (hf j)
  exact h'.tprod_eq

theorem spectralTail_pos (l : ℕ) (mu : ℝ) : 0 < spectralTail l mu := by
  rw [spectralTail_exp]
  positivity

theorem logTerm_strict (l : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (j : ℕ) :
    logTerm l x j < logTerm l y j := by
  have hsq : x^2 < y^2 := by nlinarith
  unfold logTerm
  apply Real.log_lt_log (by positivity)
  have hden : 0 < ((j:ℝ)+l+1)^2 := by positivity
  have h := div_lt_div_of_pos_right hsq hden
  linarith

theorem spectralTail_strict (l : ℕ) : StrictAntiOn (spectralTail l) (Ici 0) := by
  intro x hx y hy hxy
  have h := Summable.tsum_lt_tsum
    (fun j => (logTerm_strict l x y hx hxy j).le)
    (logTerm_strict l x y hx hxy 0)
    (logTerm_summable l x) (logTerm_summable l y)
  rw [spectralTail_exp,spectralTail_exp]
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg h

theorem spectralTail_le_one (l : ℕ) (mu : ℝ) : spectralTail l mu ≤ 1 := by
  rw [spectralTail_exp,← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact neg_nonpos.mpr (tsum_nonneg (logTerm_nonneg l mu))

def normalizedThreshold (l : ℕ) (C mu : ℝ) : ℝ :=
  C*spectralTail l mu/(1+mu^2/((l:ℝ)+1)^2)^((l:ℝ)+1/2)

theorem normalizedThreshold_strict (l : ℕ) (C : ℝ) (hC : 0<C) :
    StrictAntiOn (normalizedThreshold l C) (Ici 0) := by
  intro x hx y hy hxy
  have ht := spectralTail_strict l hx hy hxy
  have hp : 0 < 1+x^2/((l:ℝ)+1)^2 := by positivity
  have hp' : 0 < 1+y^2/((l:ℝ)+1)^2 := by positivity
  have hs : x^2 ≤ y^2 := by nlinarith [show 0≤x from hx,show 0≤y from hy]
  have hb : 1+x^2/((l:ℝ)+1)^2 ≤ 1+y^2/((l:ℝ)+1)^2 :=
    by
      have hden : 0 ≤ ((l:ℝ)+1)^2 := by positivity
      have h := div_le_div_of_nonneg_right hs hden
      linarith
  unfold normalizedThreshold
  refine (div_le_div_of_nonneg_left (mul_nonneg hC.le (spectralTail_pos l y).le)
    (by positivity : 0 < (1+x^2/((l:ℝ)+1)^2)^((l:ℝ)+1/2))
    (Real.rpow_le_rpow hp.le hb (by positivity))).trans_lt ?_
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht hC) (by positivity)

/-- Equation (eb-inverse-two): uniqueness of the actual normalized spectral tail. -/
theorem two_threshold_unique (l : ℕ) (C x y : ℝ) (hC : 0<C)
    (hx : 0≤x) (hy : 0≤y)
    (h : normalizedThreshold l C x=normalizedThreshold l C y) : x=y :=
  (normalizedThreshold_strict l C hC).injOn hx hy h

theorem recover_scale_mass (l : ℕ) (a b m n : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hmu : m/a=n/b)
    (hI : a^2+m^2/((l:ℝ)+1)^2=b^2+n^2/((l:ℝ)+1)^2) :
    a=b ∧ m=n := by
  have hmn : m*b=n*a := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hmu
  have he : m=a*(n/b) := by
    field_simp [ne_of_gt hb]
    nlinarith
  have hfac : 0<1+(n/b)^2/((l:ℝ)+1)^2 := by positivity
  have hh : a^2*(1+(n/b)^2/((l:ℝ)+1)^2)=b^2*(1+(n/b)^2/((l:ℝ)+1)^2) := by
    calc
      _ = a^2+m^2/((l:ℝ)+1)^2 := by rw [he]; ring
      _ = b^2+n^2/((l:ℝ)+1)^2 := hI
      _ = _ := by field_simp [ne_of_gt hb] <;> ring
  have hsq := mul_right_cancel₀ (ne_of_gt hfac) hh
  have hab : a=b := by nlinarith
  exact ⟨hab,by rw [hab] at hmn; exact mul_right_cancel₀ (ne_of_gt hb) hmn⟩

end M15.Semantic502Batch5.EBTwoThreshold


/- Historical replay (pinned Lean 4.19 compatibility adaptations): EBDilogarithm -/

/- Historical replay: EBDilogarithm.lean -/

noncomputable section
open Filter Set
open scoped Topology

namespace M15.Semantic502Batch5.EBDilogarithm

def coeff (n : ℕ) : ℝ := 1/((n:ℝ)+2)^2
def tail (z : ℝ) : ℝ := ∑' n : ℕ, coeff n*z^n
def dilog (z : ℝ) : ℝ := ∑' n : ℕ, z^(n+1)/((n:ℝ)+1)^2
def invariant (a m : ℝ) (l : ℕ) : ℝ := a^2+m^2/((l:ℝ)+1)^2
def resolvent (a m z : ℝ) : ℝ := ∑' n : ℕ, invariant a m (n+1)*z^n

theorem coeff_summable : Summable coeff := by
  have hs := (summable_nat_add_iff 2).2 hasSum_zeta_two.summable
  change Summable (fun n : ℕ => 1/((n:ℝ)+2)^2)
  simpa [Nat.cast_add] using hs

theorem coeff_sum : (∑' n, coeff n) = Real.pi^2/6-1 := by
  let f : ℕ → ℝ := fun n => 1/(n:ℝ)^2
  have h := hasSum_zeta_two.tsum_eq
  change (∑' n, f n)=Real.pi^2/6 at h
  have hf : Summable f := hasSum_zeta_two.summable
  have hg := (summable_nat_add_iff 1).2 hf
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add] at h
  have he : (fun n : ℕ => f (n+1+1)) = coeff := by
    funext n
    simp [f,coeff,Nat.cast_add]
    ring_nf
  rw [he] at h
  norm_num [f] at h
  linarith

theorem tail_summable (z : ℝ) (hz : |z| < 1) : Summable (fun n => coeff n*z^n) := by
  apply Summable.of_norm_bounded _ (summable_geometric_of_abs_lt_one (r:=|z|) (by simpa using hz))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (show 0≤coeff n by unfold coeff; positivity)]
  have hc : coeff n≤1 := by
    unfold coeff
    apply (div_le_one (by positivity)).2
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simpa using mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg z) n)

theorem dilog_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => z^(n+1)/((n:ℝ)+1)^2) := by
  apply (summable_nat_add_iff 1).1
  have hs := (tail_summable z hz).mul_left (z^2)
  convert hs using 1
  funext n
  unfold coeff
  push_cast
  rw [show n+1+1=n+2 by omega,pow_add]
  ring

theorem dilog_split (z : ℝ) (hz : |z| < 1) : dilog z=z+z^2*tail z := by
  unfold dilog tail
  rw [(dilog_summable z hz).tsum_eq_zero_add,← tsum_mul_left]
  norm_num
  congr 1
  funext n
  unfold coeff
  push_cast
  rw [show n+1+1=n+2 by omega,pow_add]
  ring

theorem dilog_quotient (z : ℝ) (hz : |z| < 1) (hz0 : z≠0) :
    (dilog z-z)/z^2=tail z := by
  rw [dilog_split z hz]
  field_simp [hz0]
  <;> ring

theorem resolvent_split (a m z : ℝ) (hz : |z| < 1) :
    resolvent a m z=a^2/(1-z)+m^2*tail z := by
  have hg := (summable_geometric_of_abs_lt_one hz).mul_left (a^2)
  have ht := (tail_summable z hz).mul_left (m^2)
  have he : (fun n : ℕ => invariant a m (n+1)*z^n)=
      fun n => a^2*z^n+m^2*(coeff n*z^n) := by
    funext n
    unfold invariant coeff
    push_cast
    ring_nf
  unfold resolvent tail
  rw [he,hg.tsum_add ht,tsum_mul_left,tsum_mul_left,tsum_geometric_of_abs_lt_one hz]
  ring

theorem resolvent_dilog (a m z : ℝ) (hz : |z| < 1) (hz0 : z≠0) :
    resolvent a m z=a^2/(1-z)+m^2*((dilog z-z)/z^2) := by
  rw [dilog_quotient z hz hz0,resolvent_split a m z hz]

theorem tail_at_zero : tail 0=1/4 := by
  unfold tail
  rw [tsum_eq_single 0]
  · norm_num [coeff]
  · intro n hn
    simp [zero_pow hn]


end M15.Semantic502Batch5.EBDilogarithm

/- Historical replay (pinned Lean 4.19 compatibility adaptations): HankelVariational -/

/- Historical replay: HankelVariational.lean -/
noncomputable section
open Finset
namespace M15.Semantic502Batch5.HankelVariational
variable {ι : Type*} [Fintype ι]
def pairing (K : ι → ι → ℝ) (x y : ι → ℝ) :=
  ∑ i, ∑ j, x i*K i j*y j
theorem quadratic_split (K : ι → ι → ℝ) (x y : ι → ℝ) :
    pairing K (fun i => x i+y i) (fun i => x i+y i)=
    pairing K x x+pairing K x y+pairing K y x+pairing K y y := by
  unfold pairing
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  ring
theorem endpoint_minimizer (K : ι → ι → ℝ) (w p : ι → ℝ) (t : ℝ)
    (hs : ∀ i j, K i j=K j i)
    (hp : ∑ i, p i=1) (hw : ∑ i, w i=1)
    (hKw : ∀ i, ∑ j, K i j*w j=t)
    (hpos : ∀ q, 0 ≤ pairing K q q) :
    pairing K w w ≤ pairing K p p := by
  let q := fun i => p i-w i
  have hq : ∑ i,q i=0 := by simp [q,Finset.sum_sub_distrib,hp,hw]
  have hright : pairing K q w=0 := by
    unfold pairing
    simp only [mul_assoc,← Finset.mul_sum,hKw,← Finset.sum_mul,hq,zero_mul]
  have hleft : pairing K w q=pairing K q w := by
    unfold pairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  have he : (fun i => w i+q i)=p := by funext i; dsimp [q]; ring
  have h := quadratic_split K w q
  rw [he,hleft,hright] at h
  linarith [hpos q]
theorem scale_bound (a m v : ℝ) (hv : 0 ≤ v) :
    a^2 ≤ a^2+m^2*v := by nlinarith [mul_nonneg (sq_nonneg m) hv]
theorem weight_lower (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    x*(1-x) ≤ x*Real.log (1/x) := by
  rw [one_div,Real.log_inv]
  have h := Real.log_le_sub_one_of_pos hx
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le
theorem weight_upper (x : ℝ) (hx : 0 < x) :
    x*Real.log (1/x) ≤ 1-x := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have he : x*(1/x-1)=1-x := by field_simp [hx.ne'] <;> ring
  rwa [he] at hm
theorem weight_order (x p : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    x*(1-x)*p^2 ≤ x*Real.log (1/x)*p^2 ∧
    x*Real.log (1/x)*p^2 ≤ (1-x)*p^2 :=
  ⟨mul_le_mul_of_nonneg_right (weight_lower x hx hx1) (sq_nonneg p),
   mul_le_mul_of_nonneg_right (weight_upper x hx) (sq_nonneg p)⟩
end M15.Semantic502Batch5.HankelVariational

/- Historical replay (pinned Lean 4.19 compatibility adaptations): EBJacobiCubical -/

/- Historical replay: EBJacobiCubical.lean -/

noncomputable section
open Finset

namespace M15.Semantic502Batch5.EBJacobiCubical

def volume (n : ℕ) (x : ℝ) : ℝ := x*(x+n)^(n-1)/(n.factorial:ℝ)
def reducedVolume (n : ℕ) (x : ℝ) : ℝ := (x+n)^(n-1)/(n.factorial:ℝ)

theorem reduced_volume (n : ℕ) (x : ℝ) (hx : 0<x) :
    volume n x/x = reducedVolume n x := by
  unfold volume reducedVolume
  field_simp [ne_of_gt hx]
  <;> ring

theorem reduced_positive (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) :
    0<reducedVolume n x := by
  unfold reducedVolume
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  positivity

theorem log_reduced (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    Real.log (reducedVolume n x) =
      ((n-1:ℕ):ℝ)*Real.log (x+n)-Real.log (n.factorial:ℝ) := by
  unfold reducedVolume
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]

theorem log_reduced_deriv (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    deriv (fun t => Real.log (reducedVolume n t)) x = ((n-1:ℕ):ℝ)/(x+n) := by
  have hloc : (fun t : ℝ => Real.log (reducedVolume n t)) =ᶠ[nhds x]
      (fun t => ((n-1:ℕ):ℝ)*Real.log (t+n)-Real.log (n.factorial:ℝ)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hx)] with t ht
    exact log_reduced n t ht
  rw [hloc.deriv_eq]
  have h := ((Real.hasDerivAt_log (ne_of_gt hx)).comp x
    ((hasDerivAt_id x).add_const (n:ℝ)))
  have h' := (h.const_mul ((n-1:ℕ):ℝ)).sub_const (Real.log (n.factorial:ℝ))
  simpa [Function.comp_def,div_eq_mul_inv] using h'.deriv

theorem log_curvature (n : ℕ) (hn : 2≤n) (x : ℝ) (hx : 0≤x) :
    -deriv (deriv (fun t => Real.log (reducedVolume n t))) x / ((n-1:ℕ):ℝ) =
      1/(x+n)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 0<x+n := by positivity
  have hc : ((n-1:ℕ):ℝ)≠0 := by exact_mod_cast (show n-1≠0 by omega)
  have he : deriv (fun t => Real.log (reducedVolume n t)) =ᶠ[nhds x]
      (fun t : ℝ => ((n-1:ℕ):ℝ)/(t+n)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hp)] with t ht
    exact log_reduced_deriv n t ht
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const x ((n-1:ℕ):ℝ)).div
      ((hasDerivAt_id x).add_const (n:ℝ)) (ne_of_gt hp)
  have hd' : HasDerivAt (fun t : ℝ => ((n-1:ℕ):ℝ)/(t+n))
      ((0*(x+n)-((n-1:ℕ):ℝ)*1)/(x+n)^2) x := by
    convert hd using 1 <;> rfl
  rw [hd'.deriv]
  simp only [zero_mul,zero_sub,mul_one]
  simp only [neg_div,neg_neg]
  rw [div_div, mul_comm ((x+(n:ℝ))^2)]
  exact (div_eq_iff (mul_ne_zero hc (pow_ne_zero _ hp.ne'))).2 (by field_simp [hp.ne'])

theorem normalized_volume_count (n : ℕ) :
    (n.factorial:ℝ)*volume n 1=(n+1:ℝ)^(n-1) := by
  unfold volume
  rw [one_mul,mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ)≠0)]
  congr 1
  ring

theorem volume_inverse_link (n : ℕ) (hn : 1≤n) :
    (n.factorial:ℝ)*volume n 1/(n+1:ℝ)^(n+1)=1/(n+1:ℝ)^2 := by
  rw [normalized_volume_count,show n+1=n-1+2 by omega,pow_add]
  field_simp
  <;> ring

def variance (n : ℝ) : ℝ := n*(n-1)/(n+1)^2

theorem variance_inverse_link (n : ℝ) (hn : 2≤n) :
    variance n/(n*(n-1))=1/(n+1)^2 := by
  unfold variance
  have h1 : n≠0 := by linarith
  have h2 : n-1≠0 := by linarith
  have h3 : n+1≠0 := by linarith
  field_simp [h1,h2,h3]
  <;> ring

/-- Exact endpoint kernel summands of the two imported Jacobi normalizations. -/
def jacobiTerm (beta j : ℕ) : ℝ := ((j:ℝ)+1)*(2*(j:ℝ)+beta+2)*((j:ℝ)+beta+1)

theorem jacobi_sum_zero (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 0 j) = ((N:ℝ)+1)^2*((N:ℝ)+2)^2/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

theorem jacobi_sum_one (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 1 j) =
      ((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3)/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

/-- Pointwise comparison of the exact logarithmic weight with both Jacobi weights. -/
theorem jacobi_weights (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    x*(1-x)≤x*Real.log (1/x) ∧ x*Real.log (1/x)≤1-x := by
  rw [one_div,Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have h := mul_le_mul_of_nonneg_left h2 hx.le
    have he : x*(x⁻¹-1)=1-x := by field_simp [ne_of_gt hx] <;> ring
    rwa [he] at h

def lower (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3))
def upper (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)^2*((N:ℝ)+2)^2)

theorem jacobi_bounds_order (m : ℝ) (N : ℕ) : lower m N≤upper m N := by
  unfold lower upper
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 0≤((N:ℝ)+1)*((N:ℝ)+2)^2 := by positivity
  have h' := mul_nonneg h (show 0≤(N:ℝ)+3-((N:ℝ)+1) by linarith)
  nlinarith

/-- The reciprocal finite Jacobi sums are exactly the stated quartic bounds. -/
theorem jacobi_reciprocals (m : ℝ) (N : ℕ) :
    m^2/(∑ j ∈ range (N+1),jacobiTerm 1 j)=lower m N ∧
    m^2/(∑ j ∈ range (N+1),jacobiTerm 0 j)=upper m N := by
  rw [jacobi_sum_one,jacobi_sum_zero]
  unfold lower upper
  constructor <;> field_simp <;> ring

end M15.Semantic502Batch5.EBJacobiCubical


/- Historical replay (pinned Lean 4.19 compatibility adaptations): HausdorffDifferences -/

/- Historical replay: HausdorffDifferences.lean -/
noncomputable section
open MeasureTheory Filter Set
namespace M15.Semantic502Batch5.HausdorffDifferences
def difference (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,l => f l
  | k+1,l => difference f k l-difference f k (l+1)
theorem difference_zero (f : ℕ → ℝ) (l : ℕ) : difference f 0 l=f l := rfl
theorem difference_succ (f : ℕ → ℝ) (k l : ℕ) :
    difference f (k+1) l=difference f k l-difference f k (l+1) := rfl
def moments (ν : Measure ℝ) (l : ℕ) := ∫ x, x^l ∂ν
theorem difference_integral (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν) (k l : ℕ) :
    difference (moments ν) k l=∫ x, x^l*(1-x)^k ∂ν := by
  induction k generalizing l with
  | zero => simp [difference,moments]
  | succ k ih =>
    rw [difference_succ,ih l,ih (l+1),← integral_sub (hi k l) (hi k (l+1))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [pow_succ]; ring
theorem difference_nonnegative (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (k l : ℕ) :
    0 ≤ difference (moments ν) k l := by
  rw [difference_integral ν hi]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
theorem difference_strict (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1) (hν : ν ≠ 0) (k l : ℕ) :
    0 < difference (moments ν) k l := by
  rw [difference_integral ν hi]
  have hpos : ∀ᵐ x ∂ν, 0 < x^l*(1-x)^k := by
    filter_upwards [hs] with x hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  exact (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) (hi k l)).2
    (by
      have he : Function.support (fun x : ℝ => x^l*(1-x)^k) =ᵐ[ν] univ := by
        filter_upwards [hpos] with x hx
        change (x^l*(1-x)^k ≠ 0) = True
        exact propext (iff_true_intro hx.ne')
      rw [measure_congr he]
      exact pos_iff_ne_zero.mpr (fun h => hν (by simpa using h))
      )
theorem atom_cancels (a : ℝ) (f : ℕ → ℝ) (k l : ℕ) :
    difference (fun n => a+f n) (k+1) l=difference f (k+1) l := by
  induction k generalizing l with
  | zero => simp [difference]
  | succ k ih => simp only [difference_succ (fun n => a+f n) (k+1),difference_succ f (k+1),ih]
end M15.Semantic502Batch5.HausdorffDifferences

/- Historical replay (pinned Lean 4.19 compatibility adaptations): Sections9To12Geometry20261125 -/

/- Historical replay: Sections9To12Geometry20261125.lean -/

/-! M15 §§9–12, 25 Nov 2026, EQ499_508_SEPARATE revision.
First exact algebraic and scalar layer. Stable TeX labels identify the
statements independently of editorial equation renumbering. -/

namespace M15.Semantic502Batch5.Sections9To12Geometry20261125

noncomputable section

-- §9: prop:ridge-metric. The tangent vectors are written in the
-- rotating orthonormal radial, azimuthal, vertical frame.
theorem ridge_metric_determinant (R Rp Zp r rp q : ℝ) :
    (Zp^2 + Rp^2*r^2 + R^2*r^2*q^2)*(R^2*(r^2+rp^2)) -
      (R*Rp*r*rp + R^2*r^2*q)^2 =
    R^2*(Zp^2*(r^2+rp^2) + r^2*(Rp*r-R*q*rp)^2) := by
  ring

theorem ridge_metric_positive (R Rp Zp r rp q : ℝ)
    (hR : 0 < R) (hZ : 0 < Zp) (hr : 0 < r) :
    0 < R^2*(Zp^2*(r^2+rp^2) + r^2*(Rp*r-R*q*rp)^2) := by
  positivity

theorem ridge_normal_orthogonal_x (R Rp Zp r rp q : ℝ) :
    (Zp*r)*(Rp*r) + (-Zp*rp)*(R*r*q) +
      (-r*(Rp*r-R*q*rp))*Zp = 0 := by
  ring

theorem ridge_normal_orthogonal_theta (R Zp r rp : ℝ) :
    (Zp*r)*(R*rp) + (-Zp*rp)*(R*r) = 0 := by
  ring

theorem ridge_normal_squared (R Rp Zp r rp q : ℝ) :
    (Zp*r)^2 + (-Zp*rp)^2 + (-r*(Rp*r-R*q*rp))^2 =
      Zp^2*(r^2+rp^2) + r^2*(Rp*r-R*q*rp)^2 := by
  ring

-- cor:ridge-crease: vanishing criterion for the displayed scalar
-- curvature formula, not yet the differential-geometric derivation.
theorem neck_curvature_zero_iff (a d k : ℝ) (ha : 0 < a)
    (hd : 0 < d) (hk : 0 ≤ k) :
    d*|1-k^2|/(a*(1+d^2*k^2)) = 0 ↔ k = 1 := by
  have hden : 0 < a*(1+d^2*k^2) := by positivity
  constructor
  · intro h
    have hn : d*|1-k^2| = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hden)
    have hz : |1-k^2| = 0 := (mul_eq_zero.mp hn).resolve_left (ne_of_gt hd)
    have hsq : 1-k^2 = 0 := abs_eq_zero.mp hz
    nlinarith
  · intro h
    subst k
    simp

-- eq:ridge-agnesi: actual self-dual orbit differential.
theorem self_dual_agnesi (x : ℝ) :
    (1 / Real.sqrt 2) /
      Real.sqrt ((1+x^2)*(1+x^2-(1/Real.sqrt 2)^2)) =
    1 / Real.sqrt ((1+x^2)*(1+2*x^2)) := by
  have h2 : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : (1/Real.sqrt (2:ℝ))^2 = 1/2 := by
    rw [div_pow, one_pow, hs]
  rw [hb]
  have hA : 0 ≤ (1+x^2)*(1+x^2-1/2) := by
    apply mul_nonneg <;> nlinarith [sq_nonneg x]
  have hB : (1+x^2)*(1+2*x^2) = 2*((1+x^2)*(1+x^2-1/2)) := by ring
  rw [hB, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

-- §10: prop:ridge-maxwell. Actual 3 x 3 tensor, inverse and determinant.
def tensor (s u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1+s^2*u^2, s^2*u*v, -s^2*u;
     s^2*u*v, 1+s^2*v^2, -s^2*v;
     -s^2*u, -s^2*v, s^2]

def inverseTensor (s u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, u; 0, 1, v; u, v, 1/s^2+u^2+v^2]

theorem tensor_det (s u v : ℝ) : (tensor s u v).det = s^2 := by
  simp [tensor, Matrix.det_fin_three]
  <;> ring

theorem tensor_quadratic_form (s u v A B C : ℝ) :
    (1+s^2*u^2)*A^2 + (1+s^2*v^2)*B^2 + s^2*C^2 +
      2*s^2*u*v*A*B - 2*s^2*u*A*C - 2*s^2*v*B*C =
    A^2+B^2+s^2*(u*A+v*B-C)^2 := by ring

theorem tensor_quadratic_positive (s u v A B C : ℝ)
    (hs : s ≠ 0) (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    0 < A^2+B^2+s^2*(u*A+v*B-C)^2 := by
  rcases hn with hA | hB | hC
  · have h : 0 < A^2 := sq_pos_of_ne_zero hA
    positivity
  · have h : 0 < B^2 := sq_pos_of_ne_zero hB
    positivity
  · by_cases hA : A = 0
    · by_cases hB : B = 0
      · subst A
        subst B
        simpa using (mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero hC))
      · have h : 0 < B^2 := sq_pos_of_ne_zero hB
        positivity
    · have h : 0 < A^2 := sq_pos_of_ne_zero hA
      positivity

theorem throat_characteristic (u v t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - tensor 1 u v).det =
      (t-1)*(t^2-(2+u^2+v^2)*t+1) := by
  simp [tensor, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  <;> ring

theorem golden_throat_roots :
    let g := (1+Real.sqrt 5)/2
    g^2 + 1/g^2 = 3 ∧ g^2*(1/g^2) = 1 := by
  dsimp
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hg : 0 < (1+Real.sqrt (5:ℝ))/2 := by positivity
  have hq : ((1+Real.sqrt (5:ℝ))/2)^2 =
      (1+Real.sqrt (5:ℝ))/2+1 := by nlinarith
  constructor
  · field_simp [ne_of_gt hg]
    nlinarith [congrArg (fun y : ℝ => y^2) hq]
  · field_simp [ne_of_gt hg]

-- prop:ridge-node-new: local algebraic normal form, not the
-- inverse-function theorem or its analytic gluing.
theorem node_factorization (h f g : ℝ) :
    (h-f)*(h-g) = (h-(f+g)/2)^2-((f-g)/2)^2 := by ring

-- prop:ridge-area-new: quartic smoothing polynomial and its primitive.
theorem quartic_difference (t : ℝ) :
    (3+6*t^2-t^4)/8-t = (1-t)^3*(t+3)/8 := by ring

theorem quartic_difference_nonnegative (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (3+6*t^2-t^4)/8-t := by
  rw [quartic_difference]
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht1
  positivity

theorem quartic_area_primitive :
    (3*(1:ℝ)/8 - (1:ℝ)^2/2 + (1:ℝ)^3/4 - (1:ℝ)^5/40) -
    (3*(0:ℝ)/8 - (0:ℝ)^2/2 + (0:ℝ)^3/4 - (0:ℝ)^5/40) = 1/10 := by
  norm_num

theorem quartic_central_height_squared (d : ℝ) :
    (3*(2/Real.pi^2)*d/8)^2 = 9*d^2/(16*Real.pi^4) := by
  field_simp [Real.pi_ne_zero]
  <;> ring

-- prop:ridge-error-test-new: rigorous conditional a posteriori bound.
theorem selectivity_error_bound
    (C w S S0 Sh Sh0 B e e0 : ℝ) (hw : 0 < w)
    (hr : |S-S0-w*C| ≤ B) (h1 : |Sh-S| ≤ e) (h0 : |Sh0-S0| ≤ e0) :
    |C-(Sh-Sh0)/w| ≤ (B+e+e0)/w := by
  have h := abs_le.mp hr
  have ha := abs_le.mp h1
  have hb := abs_le.mp h0
  have heq : C-(Sh-Sh0)/w = (w*C-(Sh-Sh0))/w := by
    field_simp [ne_of_gt hw] <;> ring
  rw [heq, abs_div, abs_of_pos hw]
  apply (div_le_div_iff_of_pos_right hw).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- §11: prop:grav-hyd-comparison. Consequences of the geometric
-- perimeter estimate; the integral inequality is a separate obligation.
theorem hydraulic_pi_bound : 1+Real.pi^2/64 < (2:ℝ) := by
  have h := mul_pos (sub_pos.mpr Real.pi_lt_four)
    (show 0 < 4+Real.pi by positivity)
  nlinarith

theorem hydraulic_euler_base (D : ℝ) (hD : 0 < D)
    (hbound : D^2 ≤ 1+Real.pi^2/64) :
    1 < Real.sqrt 2/D := by
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : D < Real.sqrt 2 := by
    by_contra! hn
    have hm := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ D+Real.sqrt 2 by positivity)
    nlinarith [hydraulic_pi_bound]
  exact (lt_div_iff₀ hD).2 (by simpa using ht)

theorem hydraulic_deltoid_base : Real.pi/4 < (1:ℝ) := by
  linarith [Real.pi_lt_four]

theorem hydraulic_euler_velocity (D : ℝ) (hD : 0 < D)
    (hbound : D^2 ≤ 1+Real.pi^2/64) :
    1 < (Real.sqrt 2/D) ^ (2/3:ℝ) :=
  Real.one_lt_rpow (hydraulic_euler_base D hD hbound) (by norm_num)

theorem hydraulic_deltoid_velocity : (Real.pi/4) ^ (2/3:ℝ) < 1 := by
  have h := Real.rpow_lt_rpow (show 0 ≤ Real.pi/4 by positivity)
    hydraulic_deltoid_base (show (0:ℝ) < 2/3 by norm_num)
  simpa using h

-- §12: cor:cross-amplitude15, exact pointwise normalized potential
-- identity. Fourth root is expressed as two nonnegative square roots.
theorem quartic_potential_bridge (b bp x : ℝ) (hb : 0 < b)
    (hp : 0 < bp) (hc : bp^2 = 1-b^2) :
    b / Real.sqrt ((1+x^2)*(1+x^2-b^2)) =
    (b/bp)*Real.sqrt (Real.sqrt ((1/(1+x^2))^2 *
      (bp^2/(x^2+bp^2))^2)) := by
  have hX : 0 < 1+x^2 := by positivity
  have hY : 0 < x^2+bp^2 := by positivity
  have hZ : 0 < (1+x^2)*(x^2+bp^2) := mul_pos hX hY
  have hden : 0 < Real.sqrt ((1+x^2)*(x^2+bp^2)) := Real.sqrt_pos.2 hZ
  have hsq : (Real.sqrt ((1+x^2)*(x^2+bp^2)))^2 = (1+x^2)*(x^2+bp^2) :=
    Real.sq_sqrt hZ.le
  have he : 1+x^2-b^2 = x^2+bp^2 := by linarith
  rw [he]
  have hprod : (1/(1+x^2))^2*(bp^2/(x^2+bp^2))^2 =
      ((bp/Real.sqrt ((1+x^2)*(x^2+bp^2)))^2)^2 := by
    have hquot : (bp/Real.sqrt ((1+x^2)*(x^2+bp^2)))^2 =
        bp^2/((1+x^2)*(x^2+bp^2)) := by rw [div_pow, hsq]
    rw [hquot]
    field_simp [ne_of_gt hX, ne_of_gt hY] <;> ring
  rw [hprod, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (div_nonneg hp.le hden.le)]
  field_simp [ne_of_gt hp, ne_of_gt hden]

end

end M15.Semantic502Batch5.Sections9To12Geometry20261125


/- Historical replay (pinned Lean 4.19 compatibility adaptations): EllisSection20Overlap -/

/- Historical replay: EllisSection20Overlap.lean -/

/-!
M15 20261219 SECTION19_ELLIS_BRONNIKOV_COMPLETE, source 15.tex
SHA256 edf5736b09849166cc9fcdb449cf0e39c069b247d0e484afa921bd3df9d4c9d4.
Supports Proposition "Two-scale throat overlap" by exact scalar reductions.
The elliptic-integral evaluation itself is not claimed here.
-/
noncomputable section
namespace M15.Semantic502Batch5.EllisSection20Overlap

def throatV (a ell : ℝ) : ℝ := a^2 / (a^2 + ell^2)^2

def normalizedV (a ell : ℝ) : ℝ := throatV a ell / throatV a 0

def twoScaleProduct (a c x : ℝ) : ℝ :=
  normalizedV a (a*x) * normalizedV (a*c) (a*x)

def quarticCore (c x : ℝ) : ℝ := (1+x^2) * (c^2+x^2)

def overlapRootSq (c x : ℝ) : ℝ := c^2 / quarticCore c x

theorem throatV_zero (a : ℝ) (ha : a ≠ 0) :
    throatV a 0 = 1/a^2 := by
  unfold throatV
  field_simp [ha]
  <;> ring

theorem throatV_even (a ell : ℝ) :
    throatV a (-ell) = throatV a ell := by
  simp [throatV, neg_sq]

theorem throatV_positive (a ell : ℝ) (ha : a ≠ 0) :
    0 < throatV a ell := by
  unfold throatV
  have ha2 : 0 < a^2 := by positivity
  have hs : 0 < a^2 + ell^2 := by nlinarith [sq_nonneg ell]
  exact div_pos ha2 (pow_pos hs 2)

theorem throatV_scale (a ell k : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    throatV (k*a) (k*ell) = throatV a ell / k^2 := by
  unfold throatV
  have hs : a^2 + ell^2 ≠ 0 := by
    have : 0 < a^2 + ell^2 := by positivity
    exact ne_of_gt this
  field_simp [ha, hk, hs]
  <;> ring

theorem normalizedV_zero (a : ℝ) (ha : a ≠ 0) :
    normalizedV a 0 = 1 := by
  unfold normalizedV
  have hv := throatV_positive a 0 ha
  field_simp [ne_of_gt hv]

theorem normalizedV_scaled (a x : ℝ) (ha : a ≠ 0) :
    normalizedV a (a*x) = 1/(1+x^2)^2 := by
  unfold normalizedV throatV
  have h1 : a^2 + (a*x)^2 ≠ 0 := by positivity
  have h2 : 1+x^2 ≠ 0 := by positivity
  field_simp [ha, h1, h2]
  <;> ring

theorem normalizedV_second_scale (a c x : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    normalizedV (a*c) (a*x) = c^4/(c^2+x^2)^2 := by
  unfold normalizedV throatV
  have hac : a*c ≠ 0 := mul_ne_zero ha hc
  have h1 : (a*c)^2 + (a*x)^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [ha, hc, hac, h1, h2]
  <;> ring

theorem twoScaleProduct_formula (a c x : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    twoScaleProduct a c x =
      c^4 / ((1+x^2)^2 * (c^2+x^2)^2) := by
  unfold twoScaleProduct
  rw [normalizedV_scaled a x ha, normalizedV_second_scale a c x ha hc]
  have h1 : 1+x^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [h1, h2]
  <;> ring

theorem twoScaleProduct_even (a c x : ℝ) :
    twoScaleProduct a c (-x) = twoScaleProduct a c x := by
  unfold twoScaleProduct normalizedV throatV
  ring_nf

theorem quarticCore_even (c x : ℝ) :
    quarticCore c (-x) = quarticCore c x := by
  simp [quarticCore, neg_sq]

theorem quarticCore_positive (c x : ℝ) (hc : c ≠ 0) :
    0 < quarticCore c x := by
  unfold quarticCore
  have h1 : 0 < 1+x^2 := by positivity
  have h2 : 0 < c^2+x^2 := by positivity
  exact mul_pos h1 h2

theorem overlapRootSq_positive (c x : ℝ) (hc : c ≠ 0) :
    0 < overlapRootSq c x := by
  unfold overlapRootSq
  exact div_pos (by positivity) (quarticCore_positive c x hc)

theorem overlapRootSq_square (c x : ℝ) (hc : c ≠ 0) :
    overlapRootSq c x ^ 2 =
      c^4 / ((1+x^2)^2 * (c^2+x^2)^2) := by
  unfold overlapRootSq quarticCore
  have h1 : 1+x^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [h1, h2]
  <;> ring

theorem product_eq_overlapRootSq_square (a c x : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    twoScaleProduct a c x = overlapRootSq c x ^ 2 := by
  rw [twoScaleProduct_formula a c x ha hc, overlapRootSq_square c x hc]

theorem complement_nonnegative (b : ℝ) (hb : |b| ≤ 1) :
    0 ≤ 1-b^2 := by
  have h := abs_le.mp hb
  have hp : 0 ≤ (1-b)*(1+b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem complement_positive (b : ℝ) (hb : |b| < 1) :
    0 < 1-b^2 := by
  have h := abs_lt.mp hb
  have hp : 0 < (1-b)*(1+b) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem selfDual_square :
    (1/Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem selfDual_complement :
    1-(1/Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [selfDual_square]
  norm_num

theorem selfDual_ratio :
    (1/Real.sqrt 2 : ℝ) / (1/Real.sqrt 2) = 1 := by
  apply div_self
  positivity

theorem twoScale_scale_invariant (a c x k : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0) :
    twoScaleProduct (k*a) c x = twoScaleProduct a c x := by
  rw [twoScaleProduct_formula (k*a) c x (mul_ne_zero hk ha) hc,
      twoScaleProduct_formula a c x ha hc]

end M15.Semantic502Batch5.EllisSection20Overlap


/- Historical replay (pinned Lean 4.19 compatibility adaptations): EllisSection20BirmanSchwinger -/

/- Historical replay: EllisSection20BirmanSchwinger.lean -/

/-!
M15 20261219, Corollary "Trace-class Birman--Schwinger operator of the throat".
This module certifies the exact scalar trace normalisation and finite-mode
Fredholm-product inequalities underlying the stated determinant bound.
Trace-class/self-adjoint operator construction is not claimed here.
-/
noncomputable section
namespace M15.Semantic502Batch5.EllisSection20BirmanSchwinger

def throatIntegral (a : ℝ) : ℝ := Real.pi/(2*a)

def bsTrace (a eta : ℝ) : ℝ := throatIntegral a/(2*eta)

def detUpper (a eta : ℝ) : ℝ := Real.exp (bsTrace a eta)

def twoModeDet (x y : ℝ) : ℝ := (1+x)*(1+y)

def threeModeDet (x y z : ℝ) : ℝ := (1+x)*(1+y)*(1+z)

theorem throatIntegral_positive (a : ℝ) (ha : 0 < a) :
    0 < throatIntegral a := by
  unfold throatIntegral
  positivity

theorem bsTrace_from_integral (a eta : ℝ) :
    bsTrace a eta = throatIntegral a/(2*eta) := by
  rfl

theorem bsTrace_closed (a eta : ℝ) (ha : a ≠ 0) (heta : eta ≠ 0) :
    bsTrace a eta = Real.pi/(4*a*eta) := by
  unfold bsTrace throatIntegral
  field_simp [ha, heta]
  <;> ring <;> simp

theorem bsTrace_positive (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    0 < bsTrace a eta := by
  unfold bsTrace
  exact div_pos (throatIntegral_positive a ha) (by positivity)

theorem bsTrace_scale_a (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace (k*a) eta = bsTrace a eta / k := by
  rw [bsTrace_closed (k*a) eta (mul_ne_zero hk ha) heta,
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring <;> simp

theorem bsTrace_scale_eta (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace a (k*eta) = bsTrace a eta / k := by
  rw [bsTrace_closed a (k*eta) ha (mul_ne_zero hk heta),
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring <;> simp

theorem bsTrace_joint_scale (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace (k*a) (eta/k) = bsTrace a eta := by
  rw [bsTrace_closed (k*a) (eta/k) (mul_ne_zero hk ha)
      (div_ne_zero heta hk),
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring

theorem bsTrace_at_unit :
    bsTrace 1 1 = Real.pi/4 := by
  unfold bsTrace throatIntegral
  ring

theorem detUpper_positive (a eta : ℝ) :
    0 < detUpper a eta := by
  exact Real.exp_pos _

theorem detUpper_gt_one (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    1 < detUpper a eta := by
  unfold detUpper
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (bsTrace_positive a eta ha heta)

theorem oneMode_exp_bound (x : ℝ) :
    1+x ≤ Real.exp x := by
  simpa [add_comm] using Real.add_one_le_exp x

theorem twoModeDet_nonnegative (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ twoModeDet x y := by
  unfold twoModeDet
  positivity

theorem twoModeDet_ge_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ twoModeDet x y := by
  unfold twoModeDet
  nlinarith [mul_nonneg hx hy]

theorem twoModeDet_exp_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    twoModeDet x y ≤ Real.exp (x+y) := by
  unfold twoModeDet
  have hxexp : 1+x ≤ Real.exp x := by
    simpa [add_comm] using Real.add_one_le_exp x
  have hyexp : 1+y ≤ Real.exp y := by
    simpa [add_comm] using Real.add_one_le_exp y
  calc
    (1+x)*(1+y) ≤ Real.exp x*(1+y) :=
      mul_le_mul_of_nonneg_right hxexp (by linarith)
    _ ≤ Real.exp x*Real.exp y :=
      mul_le_mul_of_nonneg_left hyexp (Real.exp_pos x).le
    _ = Real.exp (x+y) := by rw [Real.exp_add]

theorem threeModeDet_exp_bound (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    threeModeDet x y z ≤ Real.exp (x+y+z) := by
  unfold threeModeDet
  have hxy := twoModeDet_exp_bound x y hx hy
  unfold twoModeDet at hxy
  have hzexp : 1+z ≤ Real.exp z := by
    simpa [add_comm] using Real.add_one_le_exp z
  calc
    (1+x)*(1+y)*(1+z) ≤ Real.exp (x+y)*(1+z) :=
      mul_le_mul_of_nonneg_right hxy (by linarith)
    _ ≤ Real.exp (x+y)*Real.exp z :=
      mul_le_mul_of_nonneg_left hzexp (Real.exp_pos (x+y)).le
    _ = Real.exp (x+y+z) := by rw [← Real.exp_add]

theorem twoModeDet_bounded_by_trace (a eta x y : ℝ)
    (ha : 0 < a) (heta : 0 < eta)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ bsTrace a eta) :
    twoModeDet x y ≤ detUpper a eta := by
  have h1 := twoModeDet_exp_bound x y hx hy
  have h2 := Real.exp_le_exp.mpr hs
  exact le_trans h1 h2

theorem bsTrace_product_form (a eta : ℝ) (ha : a ≠ 0) (heta : eta ≠ 0) :
    bsTrace a eta = Real.pi/(4*(a*eta)) := by
  rw [bsTrace_closed a eta ha heta]
  ring

theorem same_product_same_trace (a eta A H : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hA : A ≠ 0) (hH : H ≠ 0)
    (hprod : a*eta = A*H) :
    bsTrace a eta = bsTrace A H := by
  rw [bsTrace_product_form a eta ha heta,
      bsTrace_product_form A H hA hH,
      hprod]

theorem bsTrace_target (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    bsTrace a (Real.pi/(4*a*t)) = t := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have he : Real.pi/(4*a*t) ≠ 0 := by positivity
  rw [bsTrace_closed a (Real.pi/(4*a*t)) (ne_of_gt ha) he]
  field_simp [hp, ne_of_gt ha, ne_of_gt ht]
  <;> ring

theorem detUpper_at_target (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    detUpper a (Real.pi/(4*a*t)) = Real.exp t := by
  unfold detUpper
  rw [bsTrace_target a t ha ht]

end M15.Semantic502Batch5.EllisSection20BirmanSchwinger


/- Historical replay (pinned Lean 4.19 compatibility adaptations): MaxwellFullPacketMinimax -/

/- Historical replay: MaxwellFullPacketMinimax.lean -/

/-!
# Deterministic minimax recovery on the full flux spectral packet space
The Maxwell scattering multiplier on a finite multipole band bounded
away from zero is represented by a real-linear equivalence (restriction
of complex scalars is sufficient). Its lower gain is the infimum over
all unit packets; no minimising eigenvector is assumed. The physical
identification of this infimum with the essential infimum of modal
transmission moduli uses the flux spectral representation and remains
separate from this theorem.
-/
namespace M15.Semantic502Batch5.MaxwellFullPacketMinimax

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def unitGains (T : E ≃ₗ[ℝ] F) : Set ℝ :=
  Set.range (fun u : {u : E // ‖u‖ = 1} => ‖T u.val‖)

noncomputable def minimumGain (T : E ≃ₗ[ℝ] F) : ℝ :=
  sInf (unitGains T)

private theorem unitGains_bddBelow (T : E ≃ₗ[ℝ] F) :
    BddBelow (unitGains T) := by
  refine ⟨0, ?_⟩
  rintro y ⟨u, rfl⟩
  exact norm_nonneg _

/-- The actual infimum of unit gains bounds every packet, including
arbitrary superpositions of frequencies and polarisation sectors. -/
theorem minimumGain_mul_norm_le (T : E ≃ₗ[ℝ] F) (f : E) :
    minimumGain T * ‖f‖ ≤ ‖T f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let u : E := ‖f‖⁻¹ • f
  have hu : ‖u‖ = 1 := by
    change ‖‖f‖⁻¹ • f‖ = 1
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hmem : ‖T u‖ ∈ unitGains T := ⟨⟨u,hu⟩,rfl⟩
  have h := csInf_le (unitGains_bddBelow T) hmem
  change minimumGain T ≤ ‖T u‖ at h
  have huT : ‖T u‖ = ‖T f‖ / ‖f‖ := by
    change ‖T (‖f‖⁻¹ • f)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le)]
    rw [div_eq_mul_inv, mul_comm]
  rw [huT] at h
  exact (le_div_iff₀ hn).mp h

/-- Exact inverse is bounded by the reciprocal minimum gain, without
any assumption that an extremal unit packet exists. -/
theorem inverse_packet_noise (T : E ≃ₗ[ℝ] F)
    (hs : 0 < minimumGain T) (f : E) (n : F) :
    ‖T.symm (T f+n)-f‖ ≤ ‖n‖ / minimumGain T := by
  have hb := minimumGain_mul_norm_le T (T.symm n)
  rw [LinearEquiv.apply_symm_apply] at hb
  have h : T.symm (T f+n)-f = T.symm n := by
    rw [map_add, LinearEquiv.symm_apply_apply]
    abel
  rw [h]
  apply (le_div_iff₀ hs).2
  simpa only [mul_comm] using hb

/-- Sharp lower bound for arbitrary estimators, based on an
approximately least-transmitted unit packet, not an eigenvector. -/
theorem packet_minimax_lower (T : E ≃ₗ[ℝ] F)
    (hne : (unitGains T).Nonempty) (hs : 0 < minimumGain T)
    (M eps r : ℝ) (hM : 0 ≤ M) (heps : 0 ≤ eps) (D : F → E)
    (hD : ∀ f n, ‖f‖ ≤ M → ‖n‖ ≤ eps → ‖D (T f+n)-f‖ ≤ r) :
    min M (eps/minimumGain T) ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans
    (hD 0 0 (by simpa using hM) (by simpa using heps))
  by_contra! hr
  let d := (r + min M (eps/minimumGain T))/2
  have hrd : r < d := by dsimp [d]; linarith
  have hd : 0 < d := hr0.trans_lt hrd
  have hdmin : d < min M (eps/minimumGain T) := by dsimp [d]; linarith
  have hdM : d < M := hdmin.trans_le (min_le_left _ _)
  have hde : d < eps/minimumGain T := hdmin.trans_le (min_le_right _ _)
  have hq : minimumGain T < eps/d := by
    apply (lt_div_iff₀ hd).2
    have hh := (lt_div_iff₀ hs).mp hde
    simpa only [mul_comm] using hh
  have hq' : sInf (unitGains T) < eps/d := hq
  obtain ⟨z,hz,hzq⟩ := exists_lt_of_csInf_lt hne hq'
  obtain ⟨u,rfl⟩ := hz
  let v : E := d • u.val
  have hv : ‖v‖ = d := by
    change ‖d • u.val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, u.property, mul_one]
  have hvM : ‖v‖ ≤ M := by rw [hv]; exact hdM.le
  have hnv : ‖T v‖ ≤ eps := by
    change ‖T (d • u.val)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm]
    exact ((lt_div_iff₀ hd).mp hzq).le
  have h₁ := hD v (-(T v)) hvM (by simpa only [norm_neg] using hnv)
  have h₂ := hD (-v) (T v) (by simpa only [norm_neg] using hvM) hnv
  rw [add_neg_cancel] at h₁
  rw [map_neg, neg_add_cancel, sub_neg_eq_add] at h₂
  have heq : (2 : ℝ) • v = (D 0+v)-(D 0-v) := by
    rw [two_smul]
    abel
  have htri := norm_sub_le (D 0+v) (D 0-v)
  rw [← heq, norm_smul, hv, Real.norm_eq_abs] at htri
  norm_num at htri
  linarith

/-- Attainment of the sharp minimax radius on the entire packet space. -/
theorem packet_minimax_attained (T : E ≃ₗ[ℝ] F)
    (hs : 0 < minimumGain T) (M eps : ℝ) (hM : 0 ≤ M) (heps : 0 ≤ eps) :
    ∃ D : F → E, ∀ f n, ‖f‖ ≤ M → ‖n‖ ≤ eps →
      ‖D (T f+n)-f‖ ≤ min M (eps/minimumGain T) := by
  by_cases h : M ≤ eps/minimumGain T
  · refine ⟨fun _ => 0, ?_⟩
    intro f n hf hn
    simpa only [zero_sub, norm_neg, min_eq_left h] using hf
  · refine ⟨fun y => T.symm y, ?_⟩
    intro f n hf hn
    rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    exact (inverse_packet_noise T hs f n).trans
      (div_le_div_of_nonneg_right hn hs.le)

end M15.Semantic502Batch5.MaxwellFullPacketMinimax


/- Historical replay (pinned Lean 4.19 compatibility adaptations): MaxwellSharpBandExtrema -/

/- Historical replay: MaxwellSharpBandExtrema.lean -/

/-!
# Sharp band extrema of Maxwell transmission (M15)
The relative Jost remainder of prop:eb-em-jost-remainder is used
with its finite-multipole uniform constant. The pointwise extrema
below concern the flux transmission fractions, not the existence of
the scattering representation. For continuous fractions and a
full-support band measure they agree with the essential extrema.
The two endpoint dominance hypotheses are eventual consequences
of the distinct threshold powers and positive coefficients.
-/
namespace M15.Semantic502Batch5.MaxwellSharpBandExtrema

def bandPowers (T : ℕ → ℝ → ℝ) (L : ℕ) (d : ℝ) : Set ℝ :=
  {y | ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ∃ x : ℝ,
    x ∈ Set.Icc d (2*d) ∧ y = T l x}

/-- The maximum multipole controls the lower band endpoint
to the same relative accuracy as the Jost estimate. -/
theorem band_min_sandwich (T : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (L : ℕ) (d e : ℝ) (hL : 1 ≤ L) (hd : 0 < d)
    (he : 0 ≤ e) (he1 : e < 1)
    (hC : ∀ l, 1 ≤ l → l ≤ L → 0 < C l)
    (hdom : ∀ l, 1 ≤ l → l ≤ L →
      C L*d^(4*L+2) ≤ C l*d^(4*l+2))
    (hJ : ∀ l, 1 ≤ l → l ≤ L → ∀ x ∈ Set.Icc d (2*d),
      (1-e)*(C l*x^(4*l+2)) ≤ T l x ∧
      T l x ≤ (1+e)*(C l*x^(4*l+2))) :
    (1-e)*(C L*d^(4*L+2)) ≤ sInf (bandPowers T L d) ∧
    sInf (bandPowers T L d) ≤ (1+e)*(C L*d^(4*L+2)) := by
  have hx : d ∈ Set.Icc d (2*d) := ⟨le_rfl, by linarith⟩
  have hm : T L d ∈ bandPowers T L d := ⟨L,hL,le_rfl,d,hx,rfl⟩
  have hne : (bandPowers T L d).Nonempty := ⟨_,hm⟩
  have hlo : ∀ y ∈ bandPowers T L d, (1-e)*(C L*d^(4*L+2)) ≤ y := by
    intro y hy
    obtain ⟨l,hl,hlL,x,hx',rfl⟩ := hy
    have hpow : d^(4*l+2) ≤ x^(4*l+2) :=
      pow_le_pow_left₀ hd.le hx'.1 _
    have hcx := mul_le_mul_of_nonneg_left hpow (hC l hl hlL).le
    calc
      (1-e)*(C L*d^(4*L+2)) ≤ (1-e)*(C l*d^(4*l+2)) :=
        mul_le_mul_of_nonneg_left (hdom l hl hlL) (by linarith)
      _ ≤ (1-e)*(C l*x^(4*l+2)) :=
        mul_le_mul_of_nonneg_left hcx (by linarith)
      _ ≤ T l x := (hJ l hl hlL x hx').1
  have hb : BddBelow (bandPowers T L d) := ⟨_,hlo⟩
  exact ⟨le_csInf hne hlo, (csInf_le hb hm).trans (hJ L hL le_rfl d hx).2⟩

/-- The dipole controls the upper band endpoint, including the factor
2 in the width of the band. -/
theorem band_max_sandwich (T : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (L : ℕ) (d e : ℝ) (hL : 1 ≤ L) (hd : 0 < d)
    (he : 0 ≤ e) (he1 : e < 1)
    (hC : ∀ l, 1 ≤ l → l ≤ L → 0 < C l)
    (hdom : ∀ l, 1 ≤ l → l ≤ L →
      C l*(2*d)^(4*l+2) ≤ C 1*(2*d)^6)
    (hJ : ∀ l, 1 ≤ l → l ≤ L → ∀ x ∈ Set.Icc d (2*d),
      (1-e)*(C l*x^(4*l+2)) ≤ T l x ∧
      T l x ≤ (1+e)*(C l*x^(4*l+2))) :
    (1-e)*(C 1*(2*d)^6) ≤ sSup (bandPowers T L d) ∧
    sSup (bandPowers T L d) ≤ (1+e)*(C 1*(2*d)^6) := by
  have hx : 2*d ∈ Set.Icc d (2*d) := ⟨by linarith,le_rfl⟩
  have hm : T 1 (2*d) ∈ bandPowers T L d := ⟨1,le_rfl,hL,2*d,hx,rfl⟩
  have hne : (bandPowers T L d).Nonempty := ⟨_,hm⟩
  have hhi : ∀ y ∈ bandPowers T L d, y ≤ (1+e)*(C 1*(2*d)^6) := by
    intro y hy
    obtain ⟨l,hl,hlL,x,hx',rfl⟩ := hy
    have hpow : x^(4*l+2) ≤ (2*d)^(4*l+2) :=
      pow_le_pow_left₀ (hd.le.trans hx'.1) hx'.2 _
    have hcx := mul_le_mul_of_nonneg_left hpow (hC l hl hlL).le
    calc
      T l x ≤ (1+e)*(C l*x^(4*l+2)) := (hJ l hl hlL x hx').2
      _ ≤ (1+e)*(C l*(2*d)^(4*l+2)) :=
        mul_le_mul_of_nonneg_left hcx (by linarith)
      _ ≤ (1+e)*(C 1*(2*d)^6) :=
        mul_le_mul_of_nonneg_left (hdom l hl hlL) (by linarith)
  have hb : BddAbove (bandPowers T L d) := ⟨_,hhi⟩
  have hlo := (hJ 1 le_rfl hL (2*d) hx).1
  exact ⟨(by norm_num at hlo; exact hlo.trans (le_csSup hb hm)),
    csSup_le hne hhi⟩

/-- Relative error after division by the nonzero threshold-weighted
incident energy. Applies to every nonzero packet. -/
theorem packet_normalized_defect (P W e : ℝ) (hW : 0 < W)
    (hlo : (1-e)*W ≤ P) (hhi : P ≤ (1+e)*W) :
    |P/W-1| ≤ e := by
  have h1 : 1-e ≤ P/W := (le_div_iff₀ hW).2 hlo
  have h2 : P/W ≤ 1+e := (div_le_iff₀ hW).2 hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end M15.Semantic502Batch5.MaxwellSharpBandExtrema


/- Historical replay (pinned Lean 4.19 compatibility adaptations): MaxwellPencil -/

/- Historical replay: MaxwellPencil.lean -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Semantic502Batch5.MaxwellPencil

def lapse (mu : ℂ) (psi : ℝ) : ℂ := Complex.exp (-mu*(psi:ℂ))
def invLapse (mu : ℂ) (psi : ℝ) : ℂ := Complex.exp (mu*(psi:ℂ))
def margin (mu : ℂ) : ℝ := Real.exp (-2*Real.pi*|mu.re|)*Real.cos (2*Real.pi*mu.im)

theorem lapse_inverse (mu : ℂ) (psi : ℝ) : invLapse mu psi=(lapse mu psi)⁻¹ := by
  unfold invLapse lapse
  rw [neg_mul,Complex.exp_neg,inv_inv]

theorem lapse_holomorphic (psi : ℝ) : Differentiable ℂ (fun mu => lapse mu psi) := by
  unfold lapse
  fun_prop

theorem inverse_lapse_holomorphic (psi : ℝ) : Differentiable ℂ (fun mu => invLapse mu psi) := by
  unfold invLapse
  fun_prop

theorem margin_positive (mu : ℂ) (h : |mu.im| < 1/4) : 0 < margin mu := by
  unfold margin
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have hh := abs_lt.mp h
  constructor
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < mu.im+1/4 by linarith [hh.1])]
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < 1/4-mu.im by linarith [hh.2])]

theorem cos_lower (eta psi : ℝ) (h : |eta| < 1/4) (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) :
    Real.cos (2*Real.pi*eta)≤Real.cos (eta*psi) := by
  rw [← Real.cos_abs (2*Real.pi*eta),← Real.cos_abs (eta*psi)]
  have hpi : 0 < 2*Real.pi := by positivity
  rw [abs_mul,abs_of_nonneg hpi.le,abs_mul,abs_of_nonneg hp]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have hh := mul_lt_mul_of_pos_left h hpi
    linarith [Real.pi_pos]
  · nlinarith [mul_nonneg (abs_nonneg eta) (sub_nonneg.mpr hp')]

theorem exp_cos_lower (beta eta psi : ℝ) (h : |eta| < 1/4)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) :
    Real.exp (-2*Real.pi*|beta|)*Real.cos (2*Real.pi*eta) ≤
      Real.exp (beta*psi)*Real.cos (eta*psi) := by
  have he : -2*Real.pi*|beta|≤beta*psi := by
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le beta) hp
    have h2 := mul_le_mul_of_nonneg_left hp' (abs_nonneg beta)
    nlinarith
  have hc := cos_lower eta psi h hp hp'
  have hc0 : 0 ≤ Real.cos (2*Real.pi*eta) := by
    apply (Real.cos_pos_of_mem_Ioo _).le
    have hh := abs_lt.mp h
    constructor
    · nlinarith [mul_pos Real.pi_pos (show 0 < eta+1/4 by linarith [hh.1])]
    · nlinarith [mul_pos Real.pi_pos (show 0 < 1/4-eta by linarith [hh.2])]
  exact mul_le_mul (Real.exp_le_exp.mpr he) hc hc0 (Real.exp_pos _).le

theorem lapse_real_lower (mu : ℂ) (h : |mu.im| < 1/4) (psi : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) : margin mu ≤ (lapse mu psi).re := by
  unfold margin lapse
  rw [Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add,zero_mul,Real.cos_neg,neg_mul]
  simpa only [abs_neg,mul_neg,neg_mul,neg_neg,Real.cos_neg] using exp_cos_lower (-mu.re) (-mu.im) psi (by simpa using h) hp hp'

theorem inv_lapse_real_lower (mu : ℂ) (h : |mu.im| < 1/4) (psi : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) : margin mu ≤ (invLapse mu psi).re := by
  unfold margin invLapse
  rw [Complex.exp_re]
  simpa [Complex.mul_re,Complex.mul_im] using exp_cos_lower mu.re mu.im psi h hp hp'

theorem energy_density_bound (mu : ℂ) (h : |mu.im| < 1/4) (psi k c v w : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) (hc : 0 ≤ c) :
    margin mu*min 1 (k^2)*(v^2+w^2) ≤
      (lapse mu psi).re*v^2 + (c*(lapse mu psi).re+k^2*(invLapse mu psi).re)*w^2 := by
  have hf := lapse_real_lower mu h psi hp hp'
  have hg := inv_lapse_real_lower mu h psi hp hp'
  have hm := margin_positive mu h
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (k^2)) hm.le) (sq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (k^2)) hm.le) (sq_nonneg w)
  have h3 := mul_le_mul_of_nonneg_right hf (sq_nonneg v)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg k)) (sq_nonneg w)
  have h5 := mul_nonneg (mul_nonneg hc (hm.le.trans hf)) (sq_nonneg w)
  nlinarith

theorem integrated_coercivity (mu : ℂ) (h : |mu.im| < 1/4) (k : ℝ)
    (psi c v w : ℝ → ℝ) (hp : ∀ x, 0 ≤ psi x) (hp' : ∀ x, psi x≤2*Real.pi)
    (hc : ∀ x, 0 ≤ c x) (hv : Integrable (fun x => v x^2+w x^2))
    (he : Integrable (fun x => (lapse mu (psi x)).re*v x^2+
      (c x*(lapse mu (psi x)).re+k^2*(invLapse mu (psi x)).re)*w x^2)) :
    margin mu*min 1 (k^2)*(∫ x : ℝ, v x^2+w x^2) ≤
      ∫ x : ℝ, (lapse mu (psi x)).re*v x^2+
        (c x*(lapse mu (psi x)).re+k^2*(invLapse mu (psi x)).re)*w x^2 := by
  rw [← integral_const_mul]
  exact integral_mono (hv.const_mul _) he
    (fun x => energy_density_bound mu h (psi x) k (c x) (v x) (w x) (hp x) (hp' x) (hc x))

theorem pole_free_denominator (beta eta j : ℝ) (hj : 0 < j) (h : |eta| < j) :
    0 < j^2+beta^2-eta^2 := by
  have ha := abs_lt.mp h
  have hs : eta^2<j^2 := by nlinarith [mul_pos (show 0 < j-eta by linarith [ha.2]) (show 0 < j+eta by linarith [ha.1])]
  nlinarith [sq_nonneg beta]

end M15.Semantic502Batch5.MaxwellPencil

/- Historical replay (pinned Lean 4.19 compatibility adaptations): AntipodalDirichletTraces20261201 -/

/- Historical replay: AntipodalDirichletTraces20261201.lean -/

/-! M15 855-equation edition, grav-antipodal-Zplus, Zminus, Zratio,
seven-eighths, sech. The actual absolutely convergent scalar Dirichlet
and exponential series with the prescribed angular multiplicities.
Identification with a geometric Hilbert-space trace and termwise
integration on the half-line are separate. -/
noncomputable section
namespace M15.Semantic502Batch5.AntipodalDirichletTraces20261201

def term (s : ℝ) (n : ℕ) : ℝ := 1/(n:ℝ)^s
def Z (s : ℝ) : ℝ := ∑' n : ℕ, term s n
def Zminus (s : ℝ) : ℝ := ∑' n : ℕ, term s (2*n)
def Zplus (s : ℝ) : ℝ := ∑' n : ℕ, term s (2*n+1)

theorem summable_term (s : ℝ) (hs : 1 < s) : Summable (term s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem summable_even (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => term s (2*n)) :=
  (summable_term s hs).comp_injective (by intro a b h; omega)

theorem summable_odd (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => term s (2*n+1)) :=
  (summable_term s hs).comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)

theorem even_scaling (s : ℝ) (n : ℕ) :
    term s (2*n) = (1/(2:ℝ)^s)*term s n := by
  unfold term
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg n)]
  rw [one_div, one_div, one_div, mul_inv_rev, mul_comm]

theorem even_trace (s : ℝ) : Zminus s = (1/(2:ℝ)^s)*Z s := by
  unfold Zminus Z
  simp_rw [even_scaling]
  rw [tsum_mul_left]

theorem odd_trace (s : ℝ) (hs : 1 < s) : Zplus s = (1-1/(2:ℝ)^s)*Z s := by
  have h : Zminus s + Zplus s = Z s :=
    tsum_even_add_odd (summable_even s hs) (summable_odd s hs)
  rw [even_trace] at h
  linarith [h]

theorem Z_pos (s : ℝ) (hs : 1 < s) : 0 < Z s := by
  have h := (summable_term s hs).le_tsum 1 (fun n _ => by unfold term; positivity)
  change term s 1 ≤ Z s at h
  have h1 : term s 1 = 1 := by simp [term]
  rw [h1] at h
  linarith

theorem trace_ratio (s : ℝ) (hs : 1 < s) :
    Zminus s/Zplus s = 1/((2:ℝ)^s-1) := by
  have hZ : Z s ≠ 0 := (Z_pos s hs).ne'
  have h2 : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2n : (2:ℝ)^s ≠ 0 := by positivity
  have hd : (2:ℝ)^s-1 ≠ 0 := by linarith
  have h3 : 1-1/(2:ℝ)^s = ((2:ℝ)^s-1)/(2:ℝ)^s := by
    field_simp [h2n] <;> ring
  rw [even_trace, odd_trace s hs, h3]
  field_simp [hZ,h2n,hd] <;> ring

theorem fifth_trace_fractions :
    Zminus 3 = Z 3/8 ∧ Zplus 3 = 7*Z 3/8 ∧ Zminus 3/Zplus 3=1/7 := by
  have h := even_trace 3
  have h' := odd_trace 3 (by norm_num)
  have h'' := trace_ratio 3 (by norm_num)
  have hp : (2:ℝ)^(3:ℝ)=8 := by
    rw [show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hp] at h h' h''
  norm_num at h h' h''
  constructor
  · linarith
  constructor
  · linarith
  · exact h''

theorem exponential_trace (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (n:ℝ)*(-Real.exp (-2*t))^n)
      (-Real.exp (-2*t)/(1+Real.exp (-2*t))^2) := by
  have he : Real.exp (-2*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : ‖-Real.exp (-2*t)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using he
  simpa only [sub_neg_eq_add] using hasSum_coe_mul_geometric_of_norm_lt_one hn

theorem sech_exponential (t : ℝ) :
    1/(Real.cosh t)^2 = 4*Real.exp (-2*t)/(1+Real.exp (-2*t))^2 := by
  have h : Real.exp (-2*t)=1/(Real.exp t)^2 := by
    rw [show -2*t=-(t+t) by ring, Real.exp_neg, Real.exp_add, pow_two, one_div]
  have hE := (Real.exp_pos t).ne'
  have hc := (Real.cosh_pos t).ne'
  have hden : 1+(Real.exp t)^2 ≠ 0 := by positivity
  rw [h, Real.cosh_eq, Real.exp_neg]
  field_simp [hE,hden] <;> ring

theorem signed_exponential_trace (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => -((n:ℝ)*(-Real.exp (-2*t))^n))
      (1/(4*(Real.cosh t)^2)) := by
  have h := (exponential_trace t ht).neg
  have he := sech_exponential t
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hden : 1+Real.exp (-2*t) ≠ 0 := by positivity
  convert h using 1
  field_simp [hc,hden] at he ⊢
  nlinarith

end M15.Semantic502Batch5.AntipodalDirichletTraces20261201


/- Historical replay (pinned Lean 4.19 compatibility adaptations): ReducedScalarCoercivity20261201 -/

/- Historical replay: ReducedScalarCoercivity20261201.lean -/

/-! M15 1 December 2026, labels grav-antipodal-K, V, R, gapplus,
gapminus, staticop. Regular coefficients and uniform parity-resolved
pointwise estimates. Operator realization remains separate. -/
noncomputable section
namespace M15.Semantic502Batch5.ReducedScalarCoercivity20261201

def K (m a z : ℝ) := (m-3)/(2*m*a^2*(m-3+9*z))
def V (m a z : ℝ) := (m-3)*(m-3-3*z)/(2*a^2*(m-3+9*z)^2)
def R (m z : ℝ) := m*(m-3-3*z)/(m-3+9*z)

theorem K_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a) (hz : 0 ≤ z) :
    0 < K m a z := by
  have h : 0 < m-3 := by linarith
  have hm' : 0 < m := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold K
  positivity

theorem V_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 < V m a z := by
  have h : 0 < m-3 := by linarith
  have h' : 0 < m-3-3*z := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold V
  positivity

theorem ratio (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) : V m a z = K m a z * R m z := by
  have h : m ≠ 0 := by linarith
  have hd : m-3+9*z ≠ 0 := by linarith
  unfold V K R
  field_simp [h, ha.ne', hd] <;> ring

theorem R_decreasing (m z w : ℝ) (hm : 8 ≤ m)
    (hz : 0 ≤ z) (hzw : z ≤ w) : R m w ≤ R m z := by
  have h1 : 0 < m-3+9*z := by linarith
  have h2 : 0 < m-3+9*w := by linarith
  unfold R
  apply (div_le_div_iff₀ h2 h1).2
  have h3 : 0 ≤ 12*m*(m-3)*(w-z) := by
    have : 0 ≤ m-3 := by linarith
    have : 0 ≤ m := by linarith
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hzw)
  nlinarith [h3]

theorem R_increasing (m n z : ℝ) (hm : 8 ≤ m) (hmn : m ≤ n)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : R m z ≤ R n z := by
  have h1 : 0 < m-3+9*z := by linarith
  have h2 : 0 < n-3+9*z := by linarith
  have h3 : 0 ≤ n-3-3*z := by linarith
  have h4 : 0 ≤ m := by linarith
  have h5 : 0 ≤ (n-m)*((n-3-3*z)*(m-3+9*z)+12*m*z) := mul_nonneg (sub_nonneg.mpr hmn) (add_nonneg (mul_nonneg h3 h1.le) (by positivity))
  unfold R
  apply (div_le_div_iff₀ h1 h2).2
  nlinarith [h5]

theorem R_uniform (m z : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : 8/7 ≤ R m z := by
  calc
    _ = R 8 1 := by norm_num [R]
    _ ≤ R m 1 := R_increasing 8 m 1 (by norm_num) hm (by norm_num) (by norm_num)
    _ ≤ R m z := R_decreasing m z 1 hm hz hz1

theorem even_gap (m z x : ℝ) (hm : 8 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hzx : z ≤ 1-x) :
    8*(2+3*x)/(14-9*x) ≤ R m z ∧ 8/7 < 8*(2+3*x)/(14-9*x) := by
  have hw : 0 ≤ 1-x := by linarith
  have hw1 : 1-x ≤ 1 := by linarith
  constructor
  · calc
      _ = R 8 (1-x) := by unfold R; congr 1 <;> ring
      _ ≤ R m (1-x) := R_increasing 8 m (1-x) (by norm_num) hm hw hw1
      _ ≤ R m z := R_decreasing m z (1-x) hm hz hzx
  · apply (lt_div_iff₀ (show 0 < 14-9*x by linarith)).2
    linarith

theorem odd_gap (m z x : ℝ) (hm : 15 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hzx : z ≤ 1-x) :
    15*(9+3*x)/(21-9*x) ≤ R m z ∧ 45/7 < 15*(9+3*x)/(21-9*x) := by
  have hw : 0 ≤ 1-x := by linarith
  have hw1 : 1-x ≤ 1 := by linarith
  constructor
  · calc
      _ = R 15 (1-x) := by unfold R; congr 1 <;> ring
      _ ≤ R m (1-x) := R_increasing 15 m (1-x) (by norm_num) hm hw hw1
      _ ≤ R m z := R_decreasing m z (1-x) (by linarith) hz hzx
  · apply (lt_div_iff₀ (show 0 < 21-9*x by linarith)).2
    linarith

theorem static_R (m : ℝ) (hm : 8 ≤ m) : R m (1/3) = m-4 := by
  have h : m-3+9*(1/3:ℝ) ≠ 0 := by linarith
  unfold R
  have hm0 : m ≠ 0 := by linarith
  rw [show m-3+9*(1/3:ℝ)=m by ring, show m-3-3*(1/3:ℝ)=m-4 by ring]
  field_simp [hm0]

theorem form_density_bound (m a z f fp : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (8/7)*K m a z*f^2 ≤ K m a z*fp^2+V m a z*f^2 := by
  have hK := (K_pos m a z hm ha hz).le
  have h := R_uniform m z hm hz hz1
  have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg hK (sq_nonneg f))
  rw [ratio m a z hm ha hz]
  nlinarith [mul_nonneg hK (sq_nonneg fp)]

end M15.Semantic502Batch5.ReducedScalarCoercivity20261201


/- Historical replay (pinned Lean 4.19 compatibility adaptations): PeriodicMonodromyChebyshev20261201 -/

/- Historical replay: PeriodicMonodromyChebyshev20261201.lean -/

/-! M15 2026-12-01, equation (820). Actual powers of a real two by
two monodromy matrix with determinant one. Chebyshev polynomials are
evaluated by their defining recurrence. The analytic identification of
the zeta determinant with the monodromy trace is a separate obligation. -/

noncomputable section
namespace M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def trace2 (A : Mat) : ℝ := A 0 0 + A 1 1

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1)-cheb x n

theorem trace_two (A : Mat) : Matrix.trace A = trace2 A := by
  simp [Matrix.trace, trace2, Fin.sum_univ_two]

theorem determinant_two (A : Mat) :
    A.det = A 0 0*A 1 1-A 0 1*A 1 0 := by
  exact Matrix.det_fin_two A

theorem cayley_hamilton_entry (A : Mat) (hd : A.det = 1)
    (i j : Fin 2) :
    (A*A) i j = trace2 A*A i j-(if i=j then 1 else 0) := by
  rw [determinant_two] at hd
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace2] <;> nlinarith

theorem power_entry_recurrence (A : Mat) (hd : A.det = 1)
    (n : ℕ) (i j : Fin 2) :
    (A^(n+2)) i j = trace2 A*(A^(n+1)) i j-(A^n) i j := by
  have hp : A^(n+2) = A^n*(A*A) := by rw [pow_add, pow_two]
  have hq : A^(n+1) = A^n*A := by rw [pow_succ]
  calc
    _ = (A^n) i 0*(A*A) 0 j+(A^n) i 1*(A*A) 1 j := by
      rw [hp, Matrix.mul_apply, Fin.sum_univ_two]
    _ = trace2 A*((A^n) i 0*A 0 j+(A^n) i 1*A 1 j)-(A^n) i j := by
      rw [cayley_hamilton_entry A hd 0 j, cayley_hamilton_entry A hd 1 j]
      fin_cases j <;> simp <;> ring
    _ = _ := by rw [hq, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_power_recurrence (A : Mat) (hd : A.det = 1) (n : ℕ) :
    trace2 (A^(n+2)) = trace2 A*trace2 (A^(n+1))-trace2 (A^n) := by
  change (A^(n+2)) 0 0+(A^(n+2)) 1 1 =
    trace2 A*((A^(n+1)) 0 0+(A^(n+1)) 1 1)-((A^n) 0 0+(A^n) 1 1)
  rw [power_entry_recurrence A hd n 0 0, power_entry_recurrence A hd n 1 1]
  ring

theorem trace_power_chebyshev (A : Mat) (hd : A.det = 1) (N : ℕ) :
    trace2 (A^N) = 2*cheb (trace2 A/2) N := by
  have hpair : ∀ n : ℕ,
      trace2 (A^n) = 2*cheb (trace2 A/2) n ∧
      trace2 (A^(n+1)) = 2*cheb (trace2 A/2) (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [trace2, cheb, Matrix.one_apply]
      · simp [cheb] <;> ring
    | succ n ih =>
      constructor
      · exact ih.2
      · change trace2 (A^(n+2)) = 2*cheb (trace2 A/2) (n+2)
        rw [trace_power_recurrence A hd n, ih.1, ih.2, cheb]
        ring
  exact (hpair N).1

theorem periodic_trace_factor (A : Mat) (hd : A.det = 1) (N : ℕ) :
    Matrix.trace (A^N)-2 = 2*cheb (Matrix.trace A/2) N-2 := by
  rw [trace_two, trace_two, trace_power_chebyshev A hd N]

end M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201


/- Historical replay (pinned Lean 4.19 compatibility adaptations): FeffermanNullModes20261123 -/

/- Historical replay: FeffermanNullModes20261123.lean -/

/-!
Manuscript 15, "REFERENCES_REPAIRED_FINAL", Section Hopf-basic spectral reduction,
Eq. (hopf-fefferman-mode-spectrum) and Corollary hopf-basic-nonresonance.
Second-stage arithmetic formalization: frequencies in ℤ, not only ℕ.
The spherical-harmonic and Lorentzian-operator eigenfunction hypotheses
remain separate geometric/spectral obligations.
-/
namespace M15.Semantic502Batch5.FeffermanNullModes20261123

theorem integer_between_squares_nonresonance (j : ℕ) (m : ℤ)
    (hj : 0 < j) :
    (j : ℤ) * ((j : ℤ) + 1) ≠ m ^ 2 := by
  intro heq
  have hJ : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
  have hlo : (j : ℤ) ^ 2 < (j : ℤ) * ((j : ℤ) + 1) := by nlinarith
  have hhi : (j : ℤ) * ((j : ℤ) + 1) < ((j : ℤ) + 1) ^ 2 := by nlinarith
  by_cases hmlo : m < -(j : ℤ)
  · have hbound : m ≤ -((j : ℤ) + 1) := by omega
    have hp : 0 ≤ (-(m + ((j : ℤ) + 1))) *
        (-(m - ((j : ℤ) + 1))) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · by_cases hmhi : (j : ℤ) < m
    · have hbound : (j : ℤ) + 1 ≤ m := by omega
      have hp : 0 ≤ (m - ((j : ℤ) + 1)) *
          (m + ((j : ℤ) + 1)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · have hp : 0 ≤ ((j : ℤ) - m) * ((j : ℤ) + m) :=
        mul_nonneg (by omega) (by omega)
      nlinarith

/-- Exact arithmetic kernel classification for integer frequency m.
This is not yet a formal theorem about every smooth null solution. -/
theorem periodic_null_eigenvalue_iff (j : ℕ) (m : ℤ) :
    4 * ((j : ℤ) * ((j : ℤ) + 1) - m ^ 2) = 0 ↔
      j = 0 ∧ m = 0 := by
  constructor
  · intro h
    have heq : (j : ℤ) * ((j : ℤ) + 1) = m ^ 2 := by nlinarith [h]
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero, zero_mul] at heq
      have hm : m = 0 := by nlinarith [sq_nonneg m]
      exact ⟨rfl, hm⟩
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
      exact False.elim (integer_between_squares_nonresonance j m hjpos heq)
  · rintro ⟨rfl, rfl⟩
    norm_num

end M15.Semantic502Batch5.FeffermanNullModes20261123

#print axioms M15.Semantic502Batch5.Optics.D_pos
#print axioms M15.Semantic502Batch5.Optics.lapse_pos
#print axioms M15.Semantic502Batch5.Optics.D_deriv
#print axioms M15.Semantic502Batch5.Optics.logLapse_deriv
#print axioms M15.Semantic502Batch5.Optics.log_lapse
#print axioms M15.Semantic502Batch5.Optics.agnesi_lapse
#print axioms M15.Semantic502Batch5.Optics.lapse_deriv
#print axioms M15.Semantic502Batch5.Optics.sqrtD_deriv
#print axioms M15.Semantic502Batch5.Optics.optical_deriv
#print axioms M15.Semantic502Batch5.Optics.optical_arclength_first
#print axioms M15.Semantic502Batch5.Optics.optical_arclength_first_deriv
#print axioms M15.Semantic502Batch5.Optics.optical_curvature
#print axioms M15.Semantic502Batch5.Optics.critical_radius
#print axioms M15.Semantic502Batch5.Optics.superpotential_deriv
#print axioms M15.Semantic502Batch5.Optics.scalar_potential
#print axioms M15.Semantic502Batch5.StationPhase.station_det
#print axioms M15.Semantic502Batch5.StationPhase.station_endpoint
#print axioms M15.Semantic502Batch5.StationPhase.station_exact_limit
#print axioms M15.Semantic502Batch5.StationPhase.station_entries_limit
#print axioms M15.Semantic502Batch5.StationPhase.station_parallel_limits
#print axioms M15.Semantic502Batch5.StationPhase.station_limit_factorization
#print axioms M15.Semantic502Batch5.StationPhase.phase_quantization
#print axioms M15.Semantic502Batch5.StationPhase.golden_inertia
#print axioms M15.Semantic502Batch5.StationPhase.golden_rational_inertia
#print axioms M15.Semantic502Batch5.StationPhase.charge_from_lagrangian
#print axioms M15.Semantic502Batch5.StationPhase.routh_reduction
#print axioms M15.Semantic502Batch5.EllisIntegral.radius_deriv
#print axioms M15.Semantic502Batch5.EllisIntegral.radius_second
#print axioms M15.Semantic502Batch5.EllisIntegral.curvature_potential
#print axioms M15.Semantic502Batch5.EllisIntegral.V_pos
#print axioms M15.Semantic502Batch5.EllisIntegral.null_energy
#print axioms M15.Semantic502Batch5.EllisIntegral.primitive_deriv
#print axioms M15.Semantic502Batch5.EllisIntegral.rational_term_limit
#print axioms M15.Semantic502Batch5.EllisIntegral.primitive_limit
#print axioms M15.Semantic502Batch5.EllisIntegral.half_integrable
#print axioms M15.Semantic502Batch5.EllisIntegral.half_integral
#print axioms M15.Semantic502Batch5.EllisIntegral.even_V
#print axioms M15.Semantic502Batch5.EllisIntegral.whole_integral
#print axioms M15.Semantic502Batch5.RobustMinimax.min_gain
#print axioms M15.Semantic502Batch5.RobustMinimax.upper
#print axioms M15.Semantic502Batch5.RobustMinimax.scalar_bound
#print axioms M15.Semantic502Batch5.RobustMinimax.scalar_observation_pair
#print axioms M15.Semantic502Batch5.RobustMinimax.lower
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.invariant_from_threshold_ratio
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.reconstruct_scaleSq
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.reconstruct_massSq
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.reconstruct_scale
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.reconstruct_mass
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.inverse_unique
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.gamma_first
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.first_three
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.scale_error
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.mass_error
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.scale_error_sharp
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.mass_error_sharp
#print axioms M15.Semantic502Batch5.EBInverseReconstruction.finite_ratio_error
#print axioms M15.Semantic502Batch5.EBTwoThreshold.logTerm_nonneg
#print axioms M15.Semantic502Batch5.EBTwoThreshold.logTerm_bound
#print axioms M15.Semantic502Batch5.EBTwoThreshold.logTerm_summable
#print axioms M15.Semantic502Batch5.EBTwoThreshold.spectralTail_exp
#print axioms M15.Semantic502Batch5.EBTwoThreshold.spectralTail_pos
#print axioms M15.Semantic502Batch5.EBTwoThreshold.logTerm_strict
#print axioms M15.Semantic502Batch5.EBTwoThreshold.spectralTail_strict
#print axioms M15.Semantic502Batch5.EBTwoThreshold.spectralTail_le_one
#print axioms M15.Semantic502Batch5.EBTwoThreshold.normalizedThreshold_strict
#print axioms M15.Semantic502Batch5.EBTwoThreshold.two_threshold_unique
#print axioms M15.Semantic502Batch5.EBTwoThreshold.recover_scale_mass
#print axioms M15.Semantic502Batch5.EBDilogarithm.coeff_summable
#print axioms M15.Semantic502Batch5.EBDilogarithm.coeff_sum
#print axioms M15.Semantic502Batch5.EBDilogarithm.tail_summable
#print axioms M15.Semantic502Batch5.EBDilogarithm.dilog_summable
#print axioms M15.Semantic502Batch5.EBDilogarithm.dilog_split
#print axioms M15.Semantic502Batch5.EBDilogarithm.dilog_quotient
#print axioms M15.Semantic502Batch5.EBDilogarithm.resolvent_split
#print axioms M15.Semantic502Batch5.EBDilogarithm.resolvent_dilog
#print axioms M15.Semantic502Batch5.EBDilogarithm.tail_at_zero
#print axioms M15.Semantic502Batch5.HankelVariational.quadratic_split
#print axioms M15.Semantic502Batch5.HankelVariational.endpoint_minimizer
#print axioms M15.Semantic502Batch5.HankelVariational.scale_bound
#print axioms M15.Semantic502Batch5.HankelVariational.weight_lower
#print axioms M15.Semantic502Batch5.HankelVariational.weight_upper
#print axioms M15.Semantic502Batch5.HankelVariational.weight_order
#print axioms M15.Semantic502Batch5.EBJacobiCubical.reduced_volume
#print axioms M15.Semantic502Batch5.EBJacobiCubical.reduced_positive
#print axioms M15.Semantic502Batch5.EBJacobiCubical.log_reduced
#print axioms M15.Semantic502Batch5.EBJacobiCubical.log_reduced_deriv
#print axioms M15.Semantic502Batch5.EBJacobiCubical.log_curvature
#print axioms M15.Semantic502Batch5.EBJacobiCubical.normalized_volume_count
#print axioms M15.Semantic502Batch5.EBJacobiCubical.volume_inverse_link
#print axioms M15.Semantic502Batch5.EBJacobiCubical.variance_inverse_link
#print axioms M15.Semantic502Batch5.EBJacobiCubical.jacobi_sum_zero
#print axioms M15.Semantic502Batch5.EBJacobiCubical.jacobi_sum_one
#print axioms M15.Semantic502Batch5.EBJacobiCubical.jacobi_weights
#print axioms M15.Semantic502Batch5.EBJacobiCubical.jacobi_bounds_order
#print axioms M15.Semantic502Batch5.EBJacobiCubical.jacobi_reciprocals
#print axioms M15.Semantic502Batch5.HausdorffDifferences.difference_zero
#print axioms M15.Semantic502Batch5.HausdorffDifferences.difference_succ
#print axioms M15.Semantic502Batch5.HausdorffDifferences.difference_integral
#print axioms M15.Semantic502Batch5.HausdorffDifferences.difference_nonnegative
#print axioms M15.Semantic502Batch5.HausdorffDifferences.difference_strict
#print axioms M15.Semantic502Batch5.HausdorffDifferences.atom_cancels
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.ridge_metric_determinant
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.ridge_metric_positive
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.ridge_normal_orthogonal_x
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.ridge_normal_orthogonal_theta
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.ridge_normal_squared
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.neck_curvature_zero_iff
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.self_dual_agnesi
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.tensor_det
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.tensor_quadratic_form
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.tensor_quadratic_positive
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.throat_characteristic
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.golden_throat_roots
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.node_factorization
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.quartic_difference
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.quartic_difference_nonnegative
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.quartic_area_primitive
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.quartic_central_height_squared
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.selectivity_error_bound
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.hydraulic_pi_bound
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.hydraulic_euler_base
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.hydraulic_deltoid_base
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.hydraulic_euler_velocity
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.hydraulic_deltoid_velocity
#print axioms M15.Semantic502Batch5.Sections9To12Geometry20261125.quartic_potential_bridge
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.throatV_zero
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.throatV_even
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.throatV_positive
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.throatV_scale
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.normalizedV_zero
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.normalizedV_scaled
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.normalizedV_second_scale
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.twoScaleProduct_formula
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.twoScaleProduct_even
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.quarticCore_even
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.quarticCore_positive
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.overlapRootSq_positive
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.overlapRootSq_square
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.product_eq_overlapRootSq_square
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.complement_nonnegative
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.complement_positive
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.selfDual_square
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.selfDual_complement
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.selfDual_ratio
#print axioms M15.Semantic502Batch5.EllisSection20Overlap.twoScale_scale_invariant
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.throatIntegral_positive
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_from_integral
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_closed
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_positive
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_scale_a
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_scale_eta
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_joint_scale
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_at_unit
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.detUpper_positive
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.detUpper_gt_one
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.oneMode_exp_bound
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.twoModeDet_nonnegative
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.twoModeDet_ge_one
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.twoModeDet_exp_bound
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.threeModeDet_exp_bound
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.twoModeDet_bounded_by_trace
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_product_form
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.same_product_same_trace
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.bsTrace_target
#print axioms M15.Semantic502Batch5.EllisSection20BirmanSchwinger.detUpper_at_target
#print axioms M15.Semantic502Batch5.MaxwellFullPacketMinimax.minimumGain_mul_norm_le
#print axioms M15.Semantic502Batch5.MaxwellFullPacketMinimax.inverse_packet_noise
#print axioms M15.Semantic502Batch5.MaxwellFullPacketMinimax.packet_minimax_lower
#print axioms M15.Semantic502Batch5.MaxwellFullPacketMinimax.packet_minimax_attained
#print axioms M15.Semantic502Batch5.MaxwellSharpBandExtrema.band_min_sandwich
#print axioms M15.Semantic502Batch5.MaxwellSharpBandExtrema.band_max_sandwich
#print axioms M15.Semantic502Batch5.MaxwellSharpBandExtrema.packet_normalized_defect
#print axioms M15.Semantic502Batch5.MaxwellPencil.lapse_inverse
#print axioms M15.Semantic502Batch5.MaxwellPencil.lapse_holomorphic
#print axioms M15.Semantic502Batch5.MaxwellPencil.inverse_lapse_holomorphic
#print axioms M15.Semantic502Batch5.MaxwellPencil.margin_positive
#print axioms M15.Semantic502Batch5.MaxwellPencil.cos_lower
#print axioms M15.Semantic502Batch5.MaxwellPencil.exp_cos_lower
#print axioms M15.Semantic502Batch5.MaxwellPencil.lapse_real_lower
#print axioms M15.Semantic502Batch5.MaxwellPencil.inv_lapse_real_lower
#print axioms M15.Semantic502Batch5.MaxwellPencil.energy_density_bound
#print axioms M15.Semantic502Batch5.MaxwellPencil.integrated_coercivity
#print axioms M15.Semantic502Batch5.MaxwellPencil.pole_free_denominator
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.summable_term
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.summable_even
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.summable_odd
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.even_scaling
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.even_trace
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.odd_trace
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.Z_pos
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.trace_ratio
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.fifth_trace_fractions
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.exponential_trace
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.sech_exponential
#print axioms M15.Semantic502Batch5.AntipodalDirichletTraces20261201.signed_exponential_trace
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.K_pos
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.V_pos
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.ratio
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.R_decreasing
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.R_increasing
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.R_uniform
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.even_gap
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.odd_gap
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.static_R
#print axioms M15.Semantic502Batch5.ReducedScalarCoercivity20261201.form_density_bound
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.trace_two
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.determinant_two
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.cayley_hamilton_entry
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.power_entry_recurrence
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.trace_power_recurrence
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.trace_power_chebyshev
#print axioms M15.Semantic502Batch5.PeriodicMonodromyChebyshev20261201.periodic_trace_factor
#print axioms M15.Semantic502Batch5.FeffermanNullModes20261123.integer_between_squares_nonresonance
#print axioms M15.Semantic502Batch5.FeffermanNullModes20261123.periodic_null_eigenvalue_iff
