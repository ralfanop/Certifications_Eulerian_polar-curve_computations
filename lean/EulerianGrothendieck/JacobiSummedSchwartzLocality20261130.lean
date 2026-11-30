import EulerianGrothendieck.JacobiArbitraryBilateralFrechet20261130
import EulerianGrothendieck.JacobiFourierLocality20261127
import EulerianGrothendieck.JacobiSmoothCompressions20261127
import Mathlib.Analysis.PSeries

noncomputable section
open MeasureTheory Filter Set NormedSpace
open scoped SchwartzMap ENNReal Topology
namespace M12SummedSchwartzLocality
open M12BilateralJacobi M12JacobiFrechet M12JacobiPropagation
open M12FourierLocality M12SchwartzFourier

def bondEntry (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) : ℂ :=
  ∫ t : ℝ, M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
    entry (bondDuhamel u t m) k l

def momentConstant (g : 𝓢(ℝ,ℂ)) (N : ℕ) : ℝ :=
  2*2^N*K N*(∫ t : ℝ, ‖M12SchwartzFourier.weight g t‖*|t|*(1+|t|)^N)

theorem momentConstant_nonneg (g : 𝓢(ℝ,ℂ)) (N : ℕ) : 0 ≤ momentConstant g N := by
  unfold momentConstant
  exact mul_nonneg (mul_nonneg (by positivity) (propagation_constant_nonneg N))
    (integral_nonneg (fun t => by positivity))

theorem bondDuhamel_continuous (u : Bonds) (m : ℤ) :
    Continuous (fun t => bondDuhamel u t m) := by
  change Continuous (fun t => M12SmoothCompressions.D u t m)
  unfold M12SmoothCompressions.D
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact M12SmoothCompressions.density_joint_cont u m

theorem bondEntry_integrable (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) :
    Integrable (fun t : ℝ => M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
      entry (bondDuhamel u t m) k l) := by
  have hc : Continuous (fun t : ℝ => M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
      entry (bondDuhamel u t m) k l) :=
    ((weight_continuous g).mul (Complex.continuous_ofReal.mul continuous_const)).mul
      ((entryMap k l).continuous.comp (bondDuhamel_continuous u m))
  have hi : Integrable (fun t : ℝ => 2*(‖M12SchwartzFourier.weight g t‖*|t|)) := by
    have h : Integrable (fun t : ℝ => ‖M12SchwartzFourier.weight g t‖*|t|) := by
      simpa using weight_moment g 0
    exact h.const_mul 2
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  have hd : ‖entry (bondDuhamel u t m) k l‖ ≤ 2 :=
    (entry_norm_le _ _ _).trans (M12SmoothCompressions.integrated_density_norm u t m)
  calc
    _ ≤ (‖M12SchwartzFourier.weight g t‖*|t|)*2 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem actual_bond_decay (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) (N : ℕ) :
    ‖bondEntry u g m k l‖ ≤
      momentConstant g N/(1+|(k:ℝ)-m|+|(m:ℝ)-l|)^N :=
  fourier_bond_decay u (M12SchwartzFourier.weight g) m k l N
    (weight_moment g N) (bondEntry_integrable u g m k l)

/-- Summable majorant on the entire integer lattice, including the
origin. Translation does not change its sum. -/
theorem lattice_majorant_summable (k : ℤ) (N : ℕ) (hN : 1 < N) :
    Summable (fun m : ℤ => 1/(1+|(k:ℝ)-m|)^N) := by
  have hn : Summable (fun n : ℕ => 1/((n:ℝ)+1)^N) := by
    have h := Real.summable_one_div_nat_pow.mpr hN
    have hs := (summable_nat_add_iff 1).2 h
    simpa only [Nat.cast_add,Nat.cast_one] using hs
  have hZ : Summable (fun m : ℤ => 1/(1+|(m:ℝ)|)^N) := by
    apply Summable.of_nat_of_neg
    · simpa [abs_of_nonneg,add_comm] using hn
    · simpa [Int.cast_neg,abs_neg,abs_of_nonneg,add_comm] using hn
  have h := ((translation (-k)).summable_iff).2 hZ
  convert h using 1
  funext m
  have he : ((translation (-k) m : ℤ):ℝ) = (m:ℝ)-k := by
    change ((m + -k : ℤ):ℝ) = _
    push_cast
    ring
  rw [he,abs_sub_comm]

/-- Arbitrary bounded bilateral differences, not just finite support. -/
theorem bond_difference_bound (v w : Bonds) (m : ℤ) :
    ‖((v.1 m-w.1 m : ℝ):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(v.2 m).1,(v.2 m).2,(w.2 m).1,(w.2 m).2]

def term (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l m : ℤ) : ℂ :=
  ((v.1 m-w.1 m : ℝ):ℂ)*bondEntry u g m k l

theorem term_decay (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l m : ℤ) (N : ℕ) :
    ‖term u v w g k l m‖ ≤ momentConstant g N/(1+|(k:ℝ)-m|)^N := by
  unfold term
  rw [norm_mul]
  calc
    _ ≤ 1*‖bondEntry u g m k l‖ :=
      mul_le_mul_of_nonneg_right (bond_difference_bound v w m) (norm_nonneg _)
    _ ≤ momentConstant g N/(1+|(k:ℝ)-m|+|(m:ℝ)-l|)^N := by
      simpa using actual_bond_decay u g m k l N
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (momentConstant_nonneg g N) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg ((m:ℝ)-l)]) N

theorem actual_summable_norm (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) : Summable (fun m => ‖term u v w g k l m‖) := by
  have hs := (lattice_majorant_summable k N hN).mul_left (momentConstant g N)
  have hs' : Summable (fun m : ℤ => momentConstant g N/(1+|(k:ℝ)-m|)^N) := by
    simpa only [mul_one_div] using hs
  exact hs'.of_norm_bounded (fun m => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact term_decay u v w g k l m N)

theorem actual_summable (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) :
    Summable (term u v w g k l) :=
  (actual_summable_norm u v w g k l 2 (by norm_num)).of_norm

theorem summed_locality_bound (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) :
    ‖∑' m : ℤ, term u v w g k l m‖ ≤
      momentConstant g N * ∑' m : ℤ, 1/(1+|(k:ℝ)-m|)^N := by
  have hs := (lattice_majorant_summable k N hN).mul_left (momentConstant g N)
  calc
    _ ≤ ∑' m : ℤ, ‖term u v w g k l m‖ :=
      norm_tsum_le_tsum_norm (actual_summable_norm u v w g k l N hN)
    _ ≤ ∑' m : ℤ, momentConstant g N*(1/(1+|(k:ℝ)-m|)^N) :=
      (actual_summable_norm u v w g k l N hN).tsum_le_tsum
        (fun m => by simpa only [mul_one_div] using term_decay u v w g k l m N) hs
    _ = _ := tsum_mul_left

end M12SummedSchwartzLocality
#print axioms M12SummedSchwartzLocality.momentConstant_nonneg
#print axioms M12SummedSchwartzLocality.bondDuhamel_continuous
#print axioms M12SummedSchwartzLocality.bondEntry_integrable
#print axioms M12SummedSchwartzLocality.actual_bond_decay
#print axioms M12SummedSchwartzLocality.lattice_majorant_summable
#print axioms M12SummedSchwartzLocality.bond_difference_bound
#print axioms M12SummedSchwartzLocality.term_decay
#print axioms M12SummedSchwartzLocality.actual_summable_norm
#print axioms M12SummedSchwartzLocality.actual_summable
#print axioms M12SummedSchwartzLocality.summed_locality_bound
