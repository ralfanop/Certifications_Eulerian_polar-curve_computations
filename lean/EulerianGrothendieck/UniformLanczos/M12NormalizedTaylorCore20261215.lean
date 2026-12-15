import EulerianGrothendieck.KreinBilateralJacobi20261127
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Use the pinned Mathlib's analytic Taylor identification and its
absolutely convergent Cauchy product, rather than porting a later
iteratedDeriv_mul API or reproving the classical Leibniz theorem. -/

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Finset
open scoped Topology ENNReal NNReal
open M12BilateralJacobi
namespace M12NormalizedCauchy

def taylor (f : ℂ → Op) (n : ℕ) : Op :=
  ((n.factorial:ℂ)⁻¹) • iteratedDeriv n f (0:ℂ)

def seriesOf (c : ℕ → Op) : FormalMultilinearSeries ℂ ℂ Op :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)

def coefficient (p : FormalMultilinearSeries ℂ ℂ Op) (n : ℕ) : Op :=
  p n (fun _ => 1)

theorem series_eval (c : ℕ → Op) (n : ℕ) (w : ℂ) :
    seriesOf c n (fun _ => w) = w^n • c n := by
  simp [seriesOf]

theorem series_norm (c : ℕ → Op) (n : ℕ) : ‖seriesOf c n‖ = ‖c n‖ := by
  simp [seriesOf]

theorem series_coeff (c : ℕ → Op) (n : ℕ) : coefficient (seriesOf c) n = c n := by
  change seriesOf c n (fun _ => (1:ℂ)) = c n
  rw [series_eval,one_pow,one_smul]

theorem series_reconstruct (p : FormalMultilinearSeries ℂ ℂ Op) :
    seriesOf (coefficient p) = p := by
  funext n
  exact ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n)

theorem taylor_from_series (f : ℂ → Op) (p : FormalMultilinearSeries ℂ ℂ Op)
    (r : ℝ≥0∞) (h : HasFPowerSeriesOnBall f p 0 r) (n : ℕ) :
    taylor f n = coefficient p n := by
  have he : iteratedDeriv n f (0:ℂ) = (n.factorial:ℂ) • coefficient p n := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      h.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => (1:ℂ))]
    simp only [coefficient,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  unfold taylor
  rw [he,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),one_smul]

theorem taylor_zero (f : ℂ → Op) : taylor f 0 = f 0 := by
  simp [taylor,iteratedDeriv_zero]

theorem taylor_const (A : Op) (n : ℕ) : taylor (fun _ : ℂ => A) n = if n=0 then A else 0 := by
  by_cases h : n=0
  · subst n; simp [taylor_zero]
  · rw [if_neg h,taylor,iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_of_ne h]
    simp

theorem taylor_congr (f g : ℂ → Op) (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    taylor f n = taylor g n := by
  unfold taylor
  rw [h.iteratedDeriv_eq n]

def convolution (p q : FormalMultilinearSeries ℂ ℂ Op) (n : ℕ) : Op :=
  ∑ k∈range (n+1), coefficient p k * coefficient q (n-k)

theorem convolution_eval (p q : FormalMultilinearSeries ℂ ℂ Op) (n : ℕ) (w : ℂ) :
    seriesOf (convolution p q) n (fun _ => w) =
      ∑ k∈range (n+1), p k (fun _ => w) * q (n-k) (fun _ => w) := by
  rw [series_eval,convolution,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
  have hp : p k (fun _ => w) = w^k • coefficient p k := by
    calc
      p k (fun _ => w) = seriesOf (coefficient p) k (fun _ => w) := by rw [series_reconstruct]
      _ = _ := series_eval _ _ _
  have hq : q (n-k) (fun _ => w) = w^(n-k) • coefficient q (n-k) := by
    calc
      q (n-k) (fun _ => w) = seriesOf (coefficient q) (n-k) (fun _ => w) := by rw [series_reconstruct]
      _ = _ := series_eval _ _ _
  rw [hp,hq,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,Nat.add_sub_of_le hkn]

theorem convolution_series (f g : ℂ → Op) (p q : FormalMultilinearSeries ℂ ℂ Op)
    (rf rg : ℝ≥0∞) (hf : HasFPowerSeriesOnBall f p 0 rf)
    (hg : HasFPowerSeriesOnBall g q 0 rg) :
    HasFPowerSeriesAt (fun w => f w*g w) (seriesOf (convolution p q)) 0 := by
  obtain ⟨ρ,hρ,hρlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min hf.r_pos hg.r_pos)
  have hrf : (ρ:ℝ≥0∞)<rf := hρlt.trans_le (min_le_left _ _)
  have hrg : (ρ:ℝ≥0∞)<rg := hρlt.trans_le (min_le_right _ _)
  let w : ℂ := ((ρ:ℝ):ℂ)
  have hwn : ‖w‖ = (ρ:ℝ) := by simp [w,Complex.norm_real,Real.norm_of_nonneg ρ.coe_nonneg]
  have hwf : w∈EMetric.ball (0:ℂ) p.radius := by
    rw [mem_emetric_ball_zero_iff]
    have he : ‖w‖₊ = ρ := NNReal.eq (by exact hwn)
    change (↑‖w‖₊ : ℝ≥0∞) < p.radius
    rw [he]
    exact hrf.trans_le hf.r_le
  have hwg : w∈EMetric.ball (0:ℂ) q.radius := by
    rw [mem_emetric_ball_zero_iff]
    have he : ‖w‖₊ = ρ := NNReal.eq (by exact hwn)
    change (↑‖w‖₊ : ℝ≥0∞) < q.radius
    rw [he]
    exact hrg.trans_le hg.r_le
  have hs := summable_norm_sum_mul_range_of_summable_norm
    (p.summable_norm_apply hwf) (q.summable_norm_apply hwg)
  have hs' : Summable (fun n => ‖seriesOf (convolution p q) n‖ * (ρ:ℝ)^n) := by
    apply hs.congr
    intro n
    rw [← convolution_eval p q n w,series_eval,norm_smul,norm_pow,hwn,series_norm,mul_comm]
  refine ⟨(ρ:ℝ≥0∞),⟨(seriesOf (convolution p q)).le_radius_of_summable hs',hρ,?_⟩⟩
  intro v hv
  have hvf : v∈EMetric.ball (0:ℂ) rf := EMetric.ball_subset_ball hrf.le hv
  have hvg : v∈EMetric.ball (0:ℂ) rg := EMetric.ball_subset_ball hrg.le hv
  have hnp := p.summable_norm_apply (EMetric.ball_subset_ball hf.r_le hvf)
  have hnq := q.summable_norm_apply (EMetric.ball_subset_ball hg.r_le hvg)
  have h := hasSum_sum_range_mul_of_summable_norm hnp hnq
  rw [(hf.hasSum hvf).tsum_eq,(hg.hasSum hvg).tsum_eq] at h
  have he : (fun n : ℕ => seriesOf (convolution p q) n (fun _ => v)) =
      (fun n : ℕ => ∑ k∈range (n+1), p k (fun _ => v) * q (n-k) (fun _ => v)) :=
    funext (fun n => convolution_eval p q n v)
  rw [he,zero_add]
  simpa only [zero_add] using h

theorem taylor_product (f g : ℂ → Op) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (fun w => f w*g w) n =
      ∑ k∈range (n+1), taylor f k*taylor g (n-k) := by
  obtain ⟨p,rf,hp⟩ := hf
  obtain ⟨q,rg,hq⟩ := hg
  obtain ⟨r,h⟩ := convolution_series f g p q rf rg hp hq
  rw [taylor_from_series _ _ r h,series_coeff,convolution]
  simp_rw [taylor_from_series f p rf hp,taylor_from_series g q rg hq]

/-- Taylor coefficients of any genuinely finite operator polynomial,
via the existing analytic Taylor formula, including degree zero. -/
theorem finite_polynomial_taylor (c : ℕ → Op) (Q n : ℕ)
    (hc : ∀ k>Q,c k=0) :
    taylor (fun w : ℂ => ∑ k∈range (Q+1), w^k • c k) n = c n := by
  have hrad : (seriesOf c).radius = ∞ := by
    apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
    filter_upwards [eventually_ge_atTop (Q+1)] with k hk
    rw [seriesOf,hc k (by omega),ContinuousMultilinearMap.mkPiRing_zero]
  have h : HasFPowerSeriesOnBall
      (fun w : ℂ => ∑ k∈range (Q+1), w^k • c k) (seriesOf c) 0 1 := by
    refine ⟨by rw [hrad]; exact le_top,by norm_num,?_⟩
    intro w hw
    simp only [zero_add]
    simp_rw [series_eval]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [hc k (by have hkn : ¬ k < Q+1 := fun h => hk (Finset.mem_range.mpr h); omega),smul_zero]
  rw [taylor_from_series _ _ 1 h,series_coeff]

end M12NormalizedCauchy
#print axioms M12NormalizedCauchy.taylor_from_series
#print axioms M12NormalizedCauchy.taylor_product
#print axioms M12NormalizedCauchy.finite_polynomial_taylor
