import SpecialImaginaryPoint.Section67ScalarCertificate
import Manuscript15.KrapivskyLuckSineIntegralBridge
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Tactic

/-! M14.125 (169)–(172). The factorial identification is proved by
a discrete recurrence and the vanishing of both remainders. Existing
spectral Fubini, Möbius cancellation and sine-integral results are reused.
No Binet formula is assumed. -/
noncomputable section
namespace Manuscript14Binet
open MeasureTheory Set Filter Real ArithmeticFunction
open scoped Topology
open Manuscript14Section67
open Manuscripts14And15.KrapivskyLuck

def factorialRemainder (n : ℕ) : ℝ :=
  Real.log ((n.factorial : ℝ)*Real.exp n /
    ((n:ℝ)^n*Real.sqrt (2*Real.pi*n)))

def binetDensity (x t : ℝ) : ℝ :=
  Real.exp (-x*t) * (TD (t/2)/2)

def binetRemainder (x : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), binetDensity x t

def expDifference (x t : ℝ) : ℝ :=
  (Real.exp (-x*t)-Real.exp (-(x+1)*t))/t

theorem td_nonnegative (x : ℝ) : 0 ≤ TD x :=
  tsum_nonneg (fun n => by unfold tdTerm; positivity)

theorem td_upper (x : ℝ) : TD x ≤ TD 0 := by
  unfold TD
  apply (summable_tdTerm x).tsum_le_tsum _ (summable_tdTerm 0)
  intro n
  unfold tdTerm
  exact (inv_le_inv₀ (pos_TD x n) (pos_TD 0 n)).2 (by nlinarith [sq_nonneg x])

theorem density_langevin (x t : ℝ) (ht : 0 < t) :
    binetDensity x t = Real.exp (-x*t)*Lval (t/2)/(2*t) := by
  unfold binetDensity
  rw [trace_master (t/2) (by positivity)]
  field_simp [ht.ne'] <;> ring

theorem density_measurable (x : ℝ) : Measurable (binetDensity x) := by
  unfold binetDensity TD
  apply Measurable.mul (by fun_prop)
  apply Measurable.div _ measurable_const
  apply Measurable.tsum
  intro n
  unfold tdTerm
  fun_prop

theorem exp_decay_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t)) 0 hx).2
    (by simpa using integrableOn_exp_neg_Ioi 0)
  simpa [neg_mul] using h

theorem exp_decay_integral (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ in Ioi 0, Real.exp (-x*t)) = 1/x := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t)) 0 hx
  simpa only [neg_mul, mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one, one_div] using h

theorem density_nonnegative (x t : ℝ) : 0 ≤ binetDensity x t := by
  unfold binetDensity
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (td_nonnegative _) (by norm_num))

theorem density_upper (x t : ℝ) :
    binetDensity x t ≤ (TD 0/2)*Real.exp (-x*t) := by
  unfold binetDensity
  rw [mul_comm (TD 0/2)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (td_upper _) (by norm_num))
    (Real.exp_pos _).le

theorem density_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (binetDensity x) (Ioi 0) := by
  apply ((exp_decay_integrable x hx).const_mul (TD 0/2)).mono_nonneg
    (density_measurable x).aestronglyMeasurable
    (Filter.Eventually.of_forall (density_nonnegative x))
    (Filter.Eventually.of_forall (density_upper x))

theorem binet_bounds (x : ℝ) (hx : 0 < x) :
    0 ≤ binetRemainder x ∧ binetRemainder x ≤ (TD 0/2)/x := by
  constructor
  · exact integral_nonneg (density_nonnegative x)
  · have h := integral_mono (density_integrable x hx)
      ((exp_decay_integrable x hx).const_mul (TD 0/2)) (density_upper x)
    rw [integral_const_mul,exp_decay_integral x hx] at h
    simpa [div_eq_mul_inv,binetRemainder] using h

theorem binet_tendsto :
    Tendsto binetRemainder atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (TD 0/2)/x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul (TD 0/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (binet_bounds x hx).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (binet_bounds x hx).2

theorem expDifference_bounds (x t : ℝ) (ht : 0 < t) :
    0 ≤ expDifference x t ∧ expDifference x t ≤ Real.exp (-x*t) := by
  have he : Real.exp (-(x+1)*t)=Real.exp (-x*t)*Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.add_one_le_exp (-t)
  have h3 : 1-Real.exp (-t) ≤ t := by linarith
  unfold expDifference
  rw [he,show Real.exp (-x*t)-Real.exp (-x*t)*Real.exp (-t) =
    Real.exp (-x*t)*(1-Real.exp (-t)) by ring]
  constructor
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) ht.le
  · apply (div_le_iff₀ ht).2
    calc
      Real.exp (-x*t)*(1-Real.exp (-t)) ≤ Real.exp (-x*t)*t :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by ring

theorem expDifference_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (expDifference x) (Ioi 0) := by
  refine (exp_decay_integrable x hx).mono_nonneg (by
    unfold expDifference
    exact (Measurable.div (Measurable.sub (by fun_prop) (by fun_prop)) measurable_id).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (expDifference_bounds x t ht).1
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (expDifference_bounds x t ht).2

theorem expDifference_zero_limit (x : ℝ) :
    Tendsto (expDifference x) (𝓝[>] 0) (𝓝 1) := by
  have h (c : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-c*t)) (-c) 0 := by
    convert ((hasDerivAt_id' (x := (0:ℝ))).const_mul (-c)).exp using 1 <;> simp
  have hh := (h x).sub (h (x+1))
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-x*t)-Real.exp (-(x+1)*t)) 1 0 := by
    convert hh using 1 <;> ring
  have he : (fun t : ℝ => t⁻¹ * (Real.exp (-x*t)-Real.exp (t*(-1 + -x)))) = expDifference x := by
    funext t
    rw [show t*(-1 + -x) = -(x+1)*t by ring]
    unfold expDifference
    ring
  have hlim := hd.tendsto_slope_zero_right
  convert hlim using 1
  funext t
  simp [expDifference, slope, smul_eq_mul, div_eq_mul_inv]
  <;> ring

theorem expDifference_infty_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (expDifference x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-x*t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => x*t) atTop atTop :=
      tendsto_id.const_mul_atTop hx
    simpa [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (expDifference_bounds x t ht).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (expDifference_bounds x t ht).2

theorem expDifference_frullani (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), expDifference x t) = Real.log ((x+1)/x) := by
  have hf : LocallyIntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).locallyIntegrableOn
  have hL : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun t : ℝ => Real.exp (-t)) 0 := by fun_prop
    have h' : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 (Real.exp (-(0:ℝ)))) := h.continuousWithinAt
    simpa only [neg_zero, Real.exp_zero] using h'
  have he : (fun t : ℝ => t⁻¹ • (Real.exp (-(x*t))-Real.exp (-((x+1)*t)))) =
      expDifference x := by
    funext t
    unfold expDifference
    rw [smul_eq_mul, div_eq_mul_inv, show -(x*t) = -x*t by ring, show -((x+1)*t) = -(x+1)*t by ring]
    ring
  have h := Frullani.integral_Ioi_eq hf hx (by linarith : 0 < x+1) hL
    Real.tendsto_exp_neg_atTop_nhds_zero (by rw [he]; exact expDifference_integrable x hx)
  rw [he] at h
  simpa using h

theorem binet_density_difference (x t : ℝ) (ht : 0 < t) :
    binetDensity x t-binetDensity (x+1) t =
      (x+1/2)*expDifference x t +
      ((-x)*Real.exp (-x*t)+(x+1)*Real.exp (-(x+1)*t))/t -
      (Real.exp (-x*t)-Real.exp (-(x+1)*t))/t^2 := by
  have he : Real.exp (-(x+1)*t)=Real.exp (-x*t)*Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : Real.sinh (t/2) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  have hhalf : Real.exp (t/2) ≠ 0 := (Real.exp_pos _).ne'
  have hneg : Real.exp (-(t/2)) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (-t)*Real.exp (t/2)=Real.exp (-(t/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htrig : (1-Real.exp (-t))*Real.cosh (t/2) =
      (1+Real.exp (-t))*Real.sinh (t/2) := by
    rw [Real.cosh_eq,Real.sinh_eq]
    linear_combination -hmul
  rw [density_langevin x t ht,density_langevin (x+1) t ht]
  unfold Lval expDifference
  rw [he]
  field_simp [hs,ht.ne'] <;> ring_nf at htrig ⊢
  all_goals linear_combination t*Real.exp (-x*t)*htrig

def expDifferenceDerivative (x t : ℝ) : ℝ :=
  ((-x)*Real.exp (-x*t)+(x+1)*Real.exp (-(x+1)*t))/t -
      (Real.exp (-x*t)-Real.exp (-(x+1)*t))/t^2

theorem expDifference_hasDerivAt (x t : ℝ) (ht : 0 < t) :
    HasDerivAt (expDifference x) (expDifferenceDerivative x t) t := by
  have h (c : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-c*t))
      (-c*Real.exp (-c*t)) t := by
    convert ((hasDerivAt_id' (x := t)).const_mul (-c)).exp using 1 <;> ring
  have hd := ((h x).sub (h (x+1))).div (hasDerivAt_id' (x := t)) ht.ne'
  convert hd using 1
  · rfl
  · unfold expDifferenceDerivative
    simp only [Pi.sub_apply]
    field_simp [ht.ne'] <;> ring

theorem expDifferenceDerivative_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (expDifferenceDerivative x) (Ioi 0) := by
  have h := ((density_integrable x hx).sub (density_integrable (x+1) (by linarith))).sub
    ((expDifference_integrable x hx).const_mul (x+1/2))
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have he := binet_density_difference x t ht
  change binetDensity x t-binetDensity (x+1) t-(x+1/2)*expDifference x t =
    expDifferenceDerivative x t
  unfold expDifferenceDerivative
  linarith

theorem expDifferenceDerivative_integral (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), expDifferenceDerivative x t) = -1 := by
  let f : ℝ → ℝ := Function.update (expDifference x) 0 1
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    apply (expDifference_zero_limit x).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Function.update_of_ne (ne_of_gt (show 0 < t from ht)) _ _).symm
  have hf0 : f 0 = 1 := by simp [f]
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have he : insert (0:ℝ) (Ioi 0) = Ici 0 := by
      ext t
      simp only [mem_insert_iff, mem_Ioi, mem_Ici]
      constructor
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.le
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
    rw [← he]
    apply continuousWithinAt_insert_self.mpr
    change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [hf0]
    exact hlim
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt f (expDifferenceDerivative x t) t := by
    intro t ht
    apply (expDifference_hasDerivAt x t ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with y hy
    exact (Function.update_of_ne (ne_of_gt (show 0 < y from hy)) _ _).symm
  have hinfty : Tendsto f atTop (𝓝 0) := by
    apply (expDifference_infty_limit x hx).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (Function.update_of_ne ht.ne' _ _).symm
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd
    (expDifferenceDerivative_integrable x hx) hinfty
  simpa [hf0] using h

theorem binet_recurrence (x : ℝ) (hx : 0 < x) :
    binetRemainder x-binetRemainder (x+1) = (x+1/2)*Real.log ((x+1)/x)-1 := by
  unfold binetRemainder
  rw [← integral_sub (density_integrable x hx) (density_integrable (x+1) (by linarith))]
  have he : (∫ t in Ioi (0:ℝ), binetDensity x t-binetDensity (x+1) t) =
      ∫ t in Ioi (0:ℝ), (x+1/2)*expDifference x t+expDifferenceDerivative x t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    unfold expDifferenceDerivative
    linarith only [binet_density_difference x t ht]
  rw [he,integral_add ((expDifference_integrable x hx).const_mul _) (expDifferenceDerivative_integrable x hx),
    integral_const_mul,expDifference_frullani x hx,expDifferenceDerivative_integral x hx]
  ring

theorem factorialRemainder_log (n : ℕ) (hn : n ≠ 0) :
    factorialRemainder n = Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : 0 < Real.sqrt Real.pi := by positivity
  have hf : 0 < (n.factorial:ℝ) := by positivity
  unfold factorialRemainder
  rw [Stirling.log_stirlingSeq_formula]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_sqrt (by positivity),Real.log_sqrt Real.pi_pos.le,
    Real.log_div hn'.ne' (Real.exp_pos 1).ne',Real.log_exp]
  have he : 2*Real.pi*(n:ℝ) = (2*(n:ℝ))*Real.pi := by ring
  rw [he,Real.log_mul (by positivity) Real.pi_ne_zero]
  ring

theorem factorialRemainder_tendsto :
    Tendsto (fun n : ℕ => factorialRemainder (n+1)) atTop (𝓝 0) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have hl := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp hs
  have h := hl.sub_const (Real.log (Real.sqrt Real.pi))
  simpa [Function.comp_def, factorialRemainder_log] using h

theorem factorialRemainder_recurrence (n : ℕ) (hn : n ≠ 0) :
    factorialRemainder n-factorialRemainder (n+1) =
      ((n:ℝ)+1/2)*Real.log (((n:ℝ)+1)/n)-1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [factorialRemainder_log n hn,factorialRemainder_log (n+1) (by omega)]
  simp (disch := positivity) only [Stirling.log_stirlingSeq_formula,Real.log_div,
    Real.log_mul,Real.log_exp,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

/-- Equality of the actual factorial remainder and Binet's resolvent
integral, via a discrete uniqueness argument. -/
theorem factorialRemainder_eq_binet (n : ℕ) (hn : n ≠ 0) :
    factorialRemainder n = binetRemainder n := by
  let d : ℕ → ℝ := fun k => factorialRemainder (k+1)-binetRemainder ((k:ℝ)+1)
  have hd : ∀ k : ℕ, d (k+1)=d k := by
    intro k
    have h1 := factorialRemainder_recurrence (k+1) (by omega)
    have h2 := binet_recurrence ((k:ℝ)+1) (by positivity)
    push_cast at h1
    dsimp [d]
    push_cast
    linarith
  have hc : ∀ k : ℕ, d k = d 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hd,ih]
  have hb : Tendsto (fun k : ℕ => binetRemainder ((k:ℝ)+1)) atTop (𝓝 0) :=
    binet_tendsto.comp (by
      have h : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_succ] using h)
  have h := factorialRemainder_tendsto.sub hb
  have h' : Tendsto d atTop (𝓝 0) := by simpa [d] using h
  have h0 : d 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hc k).symm)) h'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hk := hc k
  rw [h0] at hk
  exact sub_eq_zero.mp (by simpa [d,Nat.cast_succ] using hk)

theorem spectral_density_eq (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (∑' k : ℕ, spectralIntegrand n k t) = binetDensity n t/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h0 : spectralIntegrand n 0 t = 0 := by simp [spectralIntegrand]
  have hs : Summable (fun k : ℕ => spectralIntegrand n k t) := by
    apply Summable.of_nonneg_of_le (fun k => spectralIntegrand_nonneg n k t) _ 
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left
        ((2/(n:ℝ))*Real.exp (-(n:ℝ)*t)/(4*Real.pi^2)))
    intro k
    by_cases hk : k=0
    · subst k; simp [spectralIntegrand]
    · rw [spectralIntegrand_formula n k hn hk t]
      have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      calc
        _ ≤ (2/(n:ℝ))*Real.exp (-(n:ℝ)*t)/(4*Real.pi^2*(k:ℝ)^2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg t])
        _ = _ := by field_simp [Real.pi_ne_zero,hk'.ne'] <;> ring
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,h0,zero_add]
  unfold binetDensity TD
  rw [← tsum_div_const, ← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro k
  rw [spectralIntegrand_formula n (k+1) hn (by omega) t]
  unfold tdTerm
  push_cast
  have hd := pos_TD (t/2) k
  field_simp [hn'.ne',hd.ne',show t^2+4*Real.pi^2*((k:ℝ)+1)^2 ≠ 0 by positivity] <;> ring

theorem normalizedSpectralRemainder_factorial (n : ℕ) (hn : n ≠ 0) :
    normalizedSpectralRemainder n = factorialRemainder n/n := by
  rw [factorialRemainder_eq_binet n hn]
  unfold normalizedSpectralRemainder binetRemainder
  simp_rw [spectral_density_eq n hn]
  rw [integral_div]

theorem factorial_mobius_sine_identity :
    (∑' n : ℕ, (↑(moebius n) : ℝ)*factorialRemainder n/n) =
      1/2-EulerianCert.FourierModes.Si (2*Real.pi)/Real.pi := by
  rw [← sine_integral_mobius_spectral_identity]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · subst n
    simp [normalizedSpectralRemainder,spectralIntegrand]
  · rw [normalizedSpectralRemainder_factorial n hn]
    ring

end Manuscript14Binet

#print axioms Manuscript14Binet.td_nonnegative
#print axioms Manuscript14Binet.td_upper
#print axioms Manuscript14Binet.density_langevin
#print axioms Manuscript14Binet.density_measurable
#print axioms Manuscript14Binet.exp_decay_integrable
#print axioms Manuscript14Binet.exp_decay_integral
#print axioms Manuscript14Binet.density_nonnegative
#print axioms Manuscript14Binet.density_upper
#print axioms Manuscript14Binet.density_integrable
#print axioms Manuscript14Binet.binet_bounds
#print axioms Manuscript14Binet.binet_tendsto
#print axioms Manuscript14Binet.expDifference_bounds
#print axioms Manuscript14Binet.expDifference_integrable
#print axioms Manuscript14Binet.expDifference_zero_limit
#print axioms Manuscript14Binet.expDifference_infty_limit
#print axioms Manuscript14Binet.expDifference_frullani
#print axioms Manuscript14Binet.binet_density_difference
#print axioms Manuscript14Binet.expDifference_hasDerivAt
#print axioms Manuscript14Binet.expDifferenceDerivative_integrable
#print axioms Manuscript14Binet.expDifferenceDerivative_integral
#print axioms Manuscript14Binet.binet_recurrence
#print axioms Manuscript14Binet.factorialRemainder_log
#print axioms Manuscript14Binet.factorialRemainder_tendsto
#print axioms Manuscript14Binet.factorialRemainder_recurrence
#print axioms Manuscript14Binet.factorialRemainder_eq_binet
#print axioms Manuscript14Binet.spectral_density_eq
#print axioms Manuscript14Binet.normalizedSpectralRemainder_factorial
#print axioms Manuscript14Binet.factorial_mobius_sine_identity

