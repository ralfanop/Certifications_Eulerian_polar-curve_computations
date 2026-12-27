import M15_V607K_JostFixedBasis
import M15_V607K_CoefficientIncrements

/-! Exact coordinates in the single fixed asymptotic parity basis.
The inverse basis is independent of the frequency, the matching position
and the logarithmic sheet. Cauchy bounds and the matching estimate
are transported through this inverse. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
open M15.CentralODE M15.Normalized.ComplexGeometry.LogGeometry

theorem frameDet_norm_bound (a b : State) : ‖frameDet a b‖≤2*‖a‖*‖b‖ := by
  unfold frameDet
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul (norm_fst_le a) (norm_snd_le b) (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (norm_snd_le a) (norm_fst_le b) (norm_nonneg _) (norm_nonneg _)
  linarith

def frameCoordinates (a b z : State) : State := (frameDet z b,frameDet a z)

theorem frameCoordinates_expand (a b z : State) (h : frameDet a b=1) :
    (frameCoordinates a b z).1 • a+(frameCoordinates a b z).2 • b=z := by
  apply Prod.ext
  · change (z.1*b.2-z.2*b.1)*a.1+(a.1*z.2-a.2*z.1)*b.1=z.1
    unfold frameDet at h
    linear_combination z.1*h
  · change (z.1*b.2-z.2*b.1)*a.2+(a.1*z.2-a.2*z.1)*b.2=z.2
    unfold frameDet at h
    linear_combination z.2*h

theorem frameCoordinates_left (a b : State) (h : frameDet a b=1) :
    frameCoordinates a b a=(1,0) := by
  unfold frameDet at h
  simp [frameCoordinates,frameDet,h,mul_comm] <;> linear_combination h

theorem frameCoordinates_right (a b : State) (h : frameDet a b=1) :
    frameCoordinates a b b=(0,1) := by
  unfold frameDet at h
  simp [frameCoordinates,frameDet,h,mul_comm] <;> linear_combination h

theorem frameCoordinates_sub (a b z y : State) :
    frameCoordinates a b (z-y)=frameCoordinates a b z-frameCoordinates a b y := by
  apply Prod.ext <;> simp [frameCoordinates,frameDet] <;> ring

theorem frameCoordinates_bound (a b z : State) :
    ‖frameCoordinates a b z‖≤2*(‖a‖+‖b‖)*‖z‖ := by
  change max ‖frameDet z b‖ ‖frameDet a z‖≤_
  apply max_le
  · refine (frameDet_norm_bound z b).trans ?_
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg z)]
  · refine (frameDet_norm_bound a z).trans ?_
    nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg z)]

theorem frameCoordinates_entire (a b : State) {F : ℂ→State} (h : Differentiable ℂ F) :
    Differentiable ℂ (fun w => frameCoordinates a b (F w)) := by
  unfold frameCoordinates frameDet
  exact ((h.fst.mul_const _).sub (h.snd.mul_const _)).prodMk
    (((differentiable_const a.1).mul h.snd).sub ((differentiable_const a.2).mul h.fst))

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def fixedCoordinates (z : State) : State :=
  frameCoordinates (g.asymptoticData c (1,0)) (g.asymptoticData c (0,1)) z

theorem fixedCoordinates_expand (z : State) :
    (g.fixedCoordinates c z).1 • g.asymptoticData c (1,0)+
      (g.fixedCoordinates c z).2 • g.asymptoticData c (0,1)=z :=
  frameCoordinates_expand _ _ _ (g.asymptoticDataDet_one c)

theorem fixedCoordinates_outgoing_zero :
    g.fixedCoordinates c (1,0)=(g.zeroA c,g.zeroB c) := by
  unfold fixedCoordinates frameCoordinates frameDet
  simp [g.asymptoticData_odd_slope c 0,g.asymptoticData_even_slope c 0]

def fixedInner (v : State) (w : ℂ) (t : ℝ) : State :=
  g.fixedCoordinates c (g.innerFrame c v w t)

theorem fixedInner_entire (v : State) (t : ℝ) :
    Differentiable ℂ (fun w => g.fixedInner c v w t) :=
  frameCoordinates_entire _ _ (g.innerFrame_entire c v t)

theorem fixedInner_even (v : State) (w : ℂ) (t : ℝ) :
    g.fixedInner c v (-w) t=g.fixedInner c v w t := by
  simp [fixedInner,g.innerFrame_even c v w t]

def fixedInnerCoefficient (v : State) (t : ℝ) (m : ℕ) : State :=
  fixedTaylor (fun w => g.fixedInner c v w t) m

theorem fixedInner_series (v : State) (t : ℝ) (w : ℂ) :
    HasSum (fun m => w^m • g.fixedInnerCoefficient c v t m) (g.fixedInner c v w t) :=
  fixedTaylor_hasSum (g.fixedInner_entire c v t) w

theorem fixedInnerCoefficient_odd (v : State) (t : ℝ) {m : ℕ} (hm : Odd m) :
    g.fixedInnerCoefficient c v t m=0 :=
  fixedTaylor_even_odd (g.fixedInner_entire c v t) (fun w => g.fixedInner_even c v w t) hm

theorem fixedInner_all_orders :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (t : ℝ), 0≤t →
      (∀ m : ℕ, ‖g.fixedInnerCoefficient c v t m‖≤C*‖v‖*(1+t)^m) ∧
      ∀ w : ℂ, ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
        ‖g.fixedInner c v w t-∑ m ∈ Finset.range N,w^m • g.fixedInnerCoefficient c v t m‖≤
          2*(C*‖v‖)*(‖w‖*(1+t))^N := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  let D := 2*(‖g.asymptoticData c (1,0)‖+‖g.asymptoticData c (0,1)‖)
  let C := D*Real.exp K
  refine ⟨C,by dsimp [C,D]; positivity,fun v t ht => ?_⟩
  let R := 1/(1+t)
  have hR : 0<R := by dsimp [R]; positivity
  have hRi : R⁻¹=1+t := by simp [R]
  have hb (w : ℂ) (hw : ‖w‖=R) : ‖g.fixedInner c v w t‖≤C*‖v‖ := by
    have hwt : ‖w‖*t≤1 := by
      rw [hw]; dsimp [R]; rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have H := frameCoordinates_bound (g.asymptoticData c (1,0)) (g.asymptoticData c (0,1))
      (g.innerFrame c v w t)
    exact H.trans ((mul_le_mul_of_nonneg_left ((h v w t ht hwt).1 t ⟨ht,le_rfl⟩)
      (by positivity)).trans_eq (by unfold C D; ring))
  refine ⟨fun m => ?_,fun w hw N => ?_⟩
  · have H := fixedTaylor_bound (g.fixedInner_entire c v t) hR hb m
    rwa [hRi] at H
  · have hh : ‖w‖/R≤1/2 := by rw [div_eq_mul_inv,hRi]; exact hw
    have H := fixedTaylor_remainder (g.fixedInner_entire c v t) hR (by dsimp [C,D]; positivity) hb hh N
    simpa only [fixedInnerCoefficient,div_eq_mul_inv,hRi] using H

theorem fixedInner_singular_matching :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (d : ℝ), 4≤d →
      ‖g.fixedInner c v ((1/d:ℝ):ℂ) d-g.fixedCoordinates c (g.asymptoticData c v)‖≤C*‖v‖/d := by
  obtain ⟨K,hK,h⟩ := g.actual_singular_frame_matching c
  let a := g.asymptoticData c (1,0)
  let b := g.asymptoticData c (0,1)
  let D := 2*(‖a‖+‖b‖)
  refine ⟨D*K,by dsimp [D]; positivity,fun v d hd => ?_⟩
  change ‖frameCoordinates a b (g.innerFrame c v ((1/d:ℝ):ℂ) d)-
    frameCoordinates a b (g.asymptoticData c v)‖≤_
  rw [← frameCoordinates_sub]
  exact (frameCoordinates_bound _ _ _).trans ((mul_le_mul_of_nonneg_left (h v d hd)
    (by positivity)).trans_eq (by unfold D; ring))

end M15.Normalized.ComplexGeometry.LogGeometry
