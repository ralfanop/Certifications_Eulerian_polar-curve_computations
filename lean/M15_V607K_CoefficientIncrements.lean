import M15_V607K_InnerCoefficients

/-! All odd coefficients of the inner frames vanish. Moreover, applying
Cauchy's estimate to the spatial increment itself gives an additional
integrable tail factor, not just the pointwise Taylor estimate. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fixedTaylor_sub {F G : ℂ→E} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (m : ℕ) :
    fixedTaylor (fun w => F w-G w) m=fixedTaylor F m-fixedTaylor G m := by
  have hp := (hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasFPowerSeriesAt
  have hq := (hG.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasFPowerSeriesAt
  have hr := ((hF.sub hG).hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasFPowerSeriesAt
  have he := hr.eq_formalMultilinearSeries (hp.sub hq)
  simp only [NNReal.coe_one] at he
  unfold fixedTaylor
  rw [he]
  rfl

theorem fixedTaylor_even_odd {F : ℂ→E} (hF : Differentiable ℂ F) (he : ∀ w, F (-w)=F w)
    {m : ℕ} (hm : Odd m) : fixedTaylor F m=0 := by
  let p := cauchyPowerSeries F 0 1
  let q : FormalMultilinearSeries ℂ ℂ E := fun j => (-1:ℂ)^j • p j
  have hp : HasFPowerSeriesOnBall F p 0 ⊤ := hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)
  have hrad : q.radius=p.radius := by
    have hn (j : ℕ) : ‖q j‖=‖p j‖ := by
      rcases neg_one_pow_eq_or ℂ j with hj|hj <;> simp [q,hj]
    unfold FormalMultilinearSeries.radius
    simp only [hn]
  have hq : HasFPowerSeriesOnBall F q 0 ⊤ := by
    refine ⟨hrad.symm ▸ hp.r_le,by simp,?_⟩
    intro z hz
    have h := hp.hasSum (y:=-z) (by simp)
    simp only [zero_add,he] at h ⊢
    apply h.congr_fun
    intro j
    change (-1:ℂ)^j • p j (fun _ => z)=p j (fun _ => -z)
    rw [series_diagonal p j z,series_diagonal p j (-z),smul_smul,← mul_pow,neg_one_mul]
  have h := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
  have hh := congrArg (fun s : FormalMultilinearSeries ℂ ℂ E => s m (fun _ => (1:ℂ))) h
  change fixedTaylor F m=(-1:ℂ)^m • fixedTaylor F m at hh
  rw [hm.neg_one_pow,neg_one_smul] at hh
  have hh' : (2:ℂ) • fixedTaylor F m=0 := by
    rw [two_smul]
    nth_rw 1 [hh]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp hh').resolve_left (by norm_num)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem innerCoefficient_odd_zero (v : State) (t : ℝ) {m : ℕ} (hm : Odd m) :
    g.innerCoefficient c v t m=0 :=
  fixedTaylor_even_odd (g.innerFrame_entire c v t) (fun w => g.innerFrame_even c v w t) hm

theorem innerCoefficient_increment_all_orders :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (a b : ℝ), 0≤a → a≤b →
      let A := K*(Real.exp K*‖v‖)*(1/(1+a)-1/(1+b))
      (∀ m : ℕ, ‖g.innerCoefficient c v b m-g.innerCoefficient c v a m‖≤A*(1+b)^m) ∧
      ∀ w : ℂ, ‖w‖*(1+b)≤1/2 → ∀ N : ℕ,
        ‖g.innerFrame c v w b-g.innerFrame c v w a-
          ∑ m ∈ Finset.range N,w^m • (g.innerCoefficient c v b m-g.innerCoefficient c v a m)‖≤
          2*A*(‖w‖*(1+b))^N := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  refine ⟨K,hK,fun v a b ha hab => ?_⟩
  let A := K*(Real.exp K*‖v‖)*(1/(1+a)-1/(1+b))
  have hb := ha.trans hab
  have hA : 0≤A := by
    unfold A
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  let ρ := 1/(1+b)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρi : ρ⁻¹=1+b := by simp [ρ]
  let F := fun w => g.innerFrame c v w b-g.innerFrame c v w a
  have hF : Differentiable ℂ F := (g.innerFrame_entire c v b).sub (g.innerFrame_entire c v a)
  have hval (w : ℂ) (hw : ‖w‖=ρ) : ‖F w‖≤A := by
    apply (h v w b hb ?_).2 a b ha hab le_rfl
    rw [hw]
    dsimp [ρ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have he (m : ℕ) : fixedTaylor F m=g.innerCoefficient c v b m-g.innerCoefficient c v a m :=
    fixedTaylor_sub (g.innerFrame_entire c v b) (g.innerFrame_entire c v a) m
  dsimp only
  refine ⟨fun m => ?_,fun w hw N => ?_⟩
  · have H := fixedTaylor_bound hF hρ hval m
    rwa [he,hρi] at H
  · have hh : ‖w‖/ρ≤1/2 := by rw [div_eq_mul_inv,hρi]; exact hw
    have H := fixedTaylor_remainder hF hρ hA hval hh N
    simpa only [he,F,div_eq_mul_inv,hρi] using H

end M15.Normalized.ComplexGeometry.LogGeometry
