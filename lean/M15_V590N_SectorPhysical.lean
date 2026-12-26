import M15_V590N_SectorWeighted

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal Interval ContDiff
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem right_left_decay_domain
    (e : CentralData k n c a b B D) (hy0 : 0 ≤ e.y) (hyT : e.y < bridgeUpper k n)
    {q : ℂ} (hq : q ∈ D) (hqi : q ∈ upperHalf) (hqr : 0 ≤ q.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      (‖e.rightProper q x‖ ≤ A*Real.exp (-q.im*x) ∧
       ‖e.rightMom q x‖ ≤ A*Real.exp (-q.im*x)) ∧
      (‖e.leftProper q x‖ ≤ A*Real.exp (q.im*x) ∧
       ‖e.leftMom q x‖ ≤ A*Real.exp (q.im*x)) := by
  let w := openWave q hqi
  have hT := (bridge_bounds e.band.hk e.band.hn).1.trans (bridge_bounds e.band.hk e.band.hn).2
  have hphase (v : ℝ) (hv : v ∈ Icc 0 (bridgeUpper k n)) : 0 < (q*phase k n v).im := by
    have hh := bridge_phase_bounds e.band.hk e.band.hn hv
    exact phase_positive_quadrant hqi hqr hh.1 hh.2
  have he := e.rightProper_matches (w:=w) hq hy0 hT hyT hphase
  change e.rightProper q = rightJost w e.generator.scatteringProfile 1 c at he
  have hm (x : ℝ) : e.rightMom q x = deriv (rightJost w e.generator.scatteringProfile 1 c) x := by
    rw [← he,(e.rightProper_deriv hq x).deriv]
  obtain ⟨A,hA,hb⟩ := e.rightJost_decay_bounds w
  refine ⟨A,hA,fun x => ⟨?_,?_⟩⟩
  · rw [he,hm]
    exact hb x
  · rw [e.leftProper_reflect,e.leftMom_reflect,norm_neg,he,hm]
    simpa [mul_neg,neg_mul] using hb (-x)

end M15.Normalized.ComplexGeometry.CentralData
