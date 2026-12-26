import M15_V590R_SecondMoment

noncomputable section
set_option maxHeartbeats 400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

def thresholdI (base : Profile) (σ : ℝ) (c : ℂ) :=
  ∫ x in Ioi (0:ℝ), laplaceSol base σ c 0 x^2-1

theorem quotient_quadratic_of_cross (A B : ℝ → ℂ) (a₁ I₀ : ℂ)
    (hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (A 0))) (ha : A 0 ≠ 0)
    (hA₁ : Tendsto (fun r : ℝ => (A r-A 0)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (hX : Tendsto (fun r : ℝ => (A 0*B r-B 0*A r+(r:ℂ))/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-I₀))) :
    Tendsto (fun r : ℝ => (B r/A r-B 0/A 0+(r:ℂ)/(A 0)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-I₀/(A 0)^2+a₁/(A 0)^3)) := by
  have hden : Tendsto (fun r => A 0*A r) (𝓝[>] (0:ℝ)) (𝓝 (A 0*A 0)) := hA.const_mul _
  have hden' : Tendsto (fun r => (A 0)^2*A r) (𝓝[>] (0:ℝ)) (𝓝 ((A 0)^2*A 0)) := hA.const_mul _
  have h := (hX.div hden (mul_ne_zero ha ha)).add (hA₁.div hden' (mul_ne_zero (pow_ne_zero _ ha) ha))
  rw [← pow_two,← pow_succ] at h
  apply h.congr'
  filter_upwards [hA.eventually_ne ha,self_mem_nhdsWithin] with r hrA hr
  field_simp [ha,hrA,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

theorem reciprocal_quadratic_of_cross (A B : ℝ → ℂ) (b₁ I₀ : ℂ)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (B 0))) (hb : B 0 ≠ 0)
    (hB₁ : Tendsto (fun r : ℝ => (B r-B 0)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 b₁))
    (hX : Tendsto (fun r : ℝ => (A 0*B r-B 0*A r+(r:ℂ))/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-I₀))) :
    Tendsto (fun r : ℝ => (A r/B r-A 0/B 0-(r:ℂ)/(B 0)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (I₀/(B 0)^2-b₁/(B 0)^3)) := by
  have hden : Tendsto (fun r => B 0*B r) (𝓝[>] (0:ℝ)) (𝓝 (B 0*B 0)) := hB.const_mul _
  have hden' : Tendsto (fun r => (B 0)^2*B r) (𝓝[>] (0:ℝ)) (𝓝 ((B 0)^2*B 0)) := hB.const_mul _
  have h := (hX.neg.div hden (mul_ne_zero hb hb)).sub (hB₁.div hden' (mul_ne_zero (pow_ne_zero _ hb) hb))
  rw [neg_neg,← pow_two,← pow_succ] at h
  apply h.congr'
  filter_upwards [hB.eventually_ne hb,self_mem_nhdsWithin] with r hrB hr
  field_simp [hb,hrB,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

theorem quadratic_log_cancels (f : ℝ → ℂ) (l : ℂ)
    (hf : Tendsto (fun r : ℝ => f r/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 l)) :
    Tendsto (fun r : ℝ => f r/((r:ℂ)^2*(Real.log (1/r):ℂ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log (1/r)) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hInv : Tendsto (fun r : ℝ => ((Real.log (1/r):ℂ))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp (tendsto_inv_atTop_zero.comp hlog)
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using h
  have h := hf.mul hInv
  simpa [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using h

theorem B_derivative_of_cross (A B : ℝ → ℂ) (a₁ : ℂ)
    (ha : A 0 ≠ 0)
    (hA₁ : Tendsto (fun r : ℝ => (A r-A 0)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (hX : Tendsto (fun r : ℝ => (A 0*B r-B 0*A r)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-1))) :
    Tendsto (fun r : ℝ => (B r-B 0)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 ((-1+B 0*a₁)/A 0)) := by
  apply ((hX.add (hA₁.const_mul (B 0))).div_const (A 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  field_simp [ha,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

end M15.Threshold
