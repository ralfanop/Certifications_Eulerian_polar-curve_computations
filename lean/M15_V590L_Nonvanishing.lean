import M15_V590L_GlobalWronskian

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.SpatialContinuation
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

theorem upperHalf_preconnected : IsPreconnected upperHalf := by
  apply Convex.isPreconnected
  intro x hx y hy r s hr hs hrs
  change 0 < x.im at hx
  change 0 < y.im at hy
  change 0 < (r • x+s • y).im
  simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rcases eq_or_lt_of_le hr with h|h
  · have h' : s=1 := by linarith
    rw [← h,h',zero_mul,one_mul,zero_add]; exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hs hy.le)

theorem frequencyDet_nonzero_somewhere (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    ∃ q ∈ upperHalf, frequencyDet ν U q ≠ 0 := by
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  let m := ν.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let t := 4*C*m+1
  have ht : 0 < t := by dsimp [t]; positivity
  let q := (t:ℂ)*I
  have hq : q ∈ upperHalf := by simpa [q,upperHalf,Complex.mul_im] using ht
  have hn : ‖q‖ = t := by simp [q,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  let B := C/t*m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : B ≤ 1/4 := by
    dsimp [B]
    rw [show C/t*m=C*m/t by ring]
    apply (div_le_iff₀ ht).mpr
    dsimp [t]; ring_nf; linarith
  have hUq (x : ℝ) : ‖U x/q‖ ≤ C/t := by
    rw [norm_div,hn]
    exact div_le_div_of_nonneg_right (hC x) ht.le
  have hterm (j : ℕ) : ‖frequencyTerm j ν U q‖ ≤ (1/4:ℝ)^(j+1) := by
    rw [frequencyTerm_eq j ν U hU C hC q hq,
      fullFredholm_eq_ordered (openWave q hq) j ν _ (hU.div_const _) (C/t) hUq]
    have hh := orderedTerm_bound (openWave q hq) j ν _ (C/t) hUq
    change _ ≤ (1/2:ℝ)*(B^(j+1)/((j+1).factorial:ℝ)) at hh
    have hfac : (1:ℝ) ≤ ((j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j+1)
    have hpow := pow_le_pow_left₀ hB hB' (j+1)
    have hd := div_le_self (show 0 ≤ B^(j+1) by positivity) hfac
    exact hh.trans ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans (hd.trans hpow))
  have hsum : Summable (fun j : ℕ => (1/4:ℝ)^(j+1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hs : Summable (fun j => ‖frequencyTerm j ν U q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  have hnorm : ‖∑' j, frequencyTerm j ν U q‖ ≤ 1/3 := by
    apply (norm_tsum_le_tsum_norm hs).trans
    apply (hs.tsum_le_tsum hterm hsum).trans
    simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)]
    norm_num
  refine ⟨q,hq,?_⟩
  intro h
  have he : (∑' j, frequencyTerm j ν U q) = -1 := by
    unfold frequencyDet at h
    linear_combination h
  rw [he,norm_neg,norm_one] at hnorm
  linarith

theorem frequencyW_no_zero_germ (base : Profile) (c : ℂ) {q : ℂ} (hq : q ∈ upperHalf) :
    ¬ ∀ᶠ w in 𝓝 q, frequencyWronskian base 1 c w = 0 := by
  intro h
  have ha : AnalyticOnNhd ℂ (frequencyWronskian base 1 c) upperHalf :=
    (Complex.analyticOnNhd_iff_differentiableOn upperHalf_open).mpr (frequencyWronskian_holomorphic base 1 c)
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℂ))
    analyticOnNhd_const upperHalf_preconnected hq h
  obtain ⟨w,hw,hn⟩ := frequencyDet_nonzero_somewhere base.measure _
    (couplingWeight_cont base 1 c) _ (couplingWeight_norm base 1 c)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (upperHalf_nonzero hw) |> fun h => mul_ne_zero h hn) (he hw)

namespace CentralData
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem right_state_ne {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    d.right q z ≠ 0 := by
  intro h
  let e := d.band.band q hq
  let r := e.bandRay d.y d.ya d.yb (e.R+1) (by linarith)
  have hzero (w : ℂ) (hw : w ∈ globalStrip B) : d.right q w = 0 :=
    M15.CentralODE.zero_initial (globalStrip_convex B) hz hw (d.system.A_continuous hq)
      (fun _ hw => d.right_deriv hq hw) h
  have he : ∀ᶠ x : ℝ in atTop, r.jost x = 0 := by
    filter_upwards [eventually_ge_atTop (e.R+1)] with x hx
    have hx' : e.R < x := by linarith
    have hs : shifted d.y x ∈ globalStrip B := by simpa [shifted,globalStrip] using d.yB
    have hd : shifted d.y x ∈ d.band.spatial := e.shifted_domain hx' d.ya d.yb
    have hh := congrArg Prod.fst (hzero (shifted d.y x) hs)
    rw [d.right_match hq ⟨hs,hd⟩,d.band.wave_exact hq,e.wave_ray_agrees d.y d.ya d.yb r hx' hx] at hh
    exact hh
  have ht := r.jost_normalized
  have he' : (fun x : ℝ => Complex.exp (-(I*q*r.coordinate x))*r.jost x) =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [he] with x hx
    rw [hx,mul_zero]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (ht.congr' he'))

theorem rightProper_ne {q : ℂ} (hq : q ∈ D) : d.rightProper q ≠ 0 := by
  intro h
  have h0 : d.rightProper q 0 = 0 := by rw [h]; rfl
  have h1 : d.rightMom q 0 = 0 := by rw [← (d.rightProper_deriv hq 0).deriv,h,Pi.zero_def,deriv_const]
  apply d.right_state_ne hq (globalStrip_real d.Bpos (d.generator.U 0))
  exact Prod.ext h0 h1

theorem leftProper_ne {q : ℂ} (hq : q ∈ D) : d.leftProper q ≠ 0 := by
  intro h
  apply d.rightProper_ne hq
  funext x
  have he := congrFun h (-x)
  simpa only [d.leftProper_reflect,neg_neg,Pi.zero_apply] using he

theorem W_mode_iff {q : ℂ} (hq : q ∈ D) :
    d.W q = 0 ↔ commonOutgoingMode (d.leftProper q) (d.rightProper q) := by
  rw [← d.W_proper hq 0]
  exact wronskian_zero_iff_common_mode (d.coeff_cont q) (d.leftProper_solves hq)
    (d.rightProper_solves hq) (d.leftProper_ne hq) (d.rightProper_ne hq) 0

theorem W_no_zero_germ (hD : IsPreconnected D) {p : ℂ} (hp : p ∈ D) (hpU : p ∈ upperHalf)
    (hmatch : ∀ᶠ q in 𝓝 p, d.W q = frequencyWronskian d.generator.scatteringProfile 1 c q)
    {q : ℂ} (hq : q ∈ D) : ¬ ∀ᶠ w in 𝓝 q, d.W w=0 := by
  intro h
  have he := d.W_analytic.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℂ))
    analyticOnNhd_const hD hq h
  have h0 : ∀ᶠ w in 𝓝 p, d.W w=0 := by
    filter_upwards [d.band.openD.mem_nhds hp] with w hw
    exact he hw
  apply frequencyW_no_zero_germ d.generator.scatteringProfile c hpU
  filter_upwards [h0,hmatch] with w hw hm
  exact hm.symm.trans hw

end CentralData
end M15.Normalized.ComplexGeometry
