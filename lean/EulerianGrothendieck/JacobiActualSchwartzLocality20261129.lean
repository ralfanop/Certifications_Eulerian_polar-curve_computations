import EulerianGrothendieck.JacobiDKActualGram20261127

noncomputable section
open MeasureTheory NormedSpace
open scoped SchwartzMap
namespace M12ActualSchwartzLocality
open M12BilateralJacobi M12JacobiPropagation M12SchwartzFourier
open M12FourierLocality M12DKActualGram M12DKFourierBridge

theorem density_identification (u : Bonds) (t : ℝ) (m : ℤ) :
    bondDuhamel u t m = M12SmoothCompressions.D u t m := rfl

theorem actual_entry_integrable (g : 𝓢(ℝ,ℂ)) (u : Bonds) (m k l : ℤ) :
    Integrable (fun t : ℝ => weight g t*((t:ℂ)*Complex.I)*
      entry (bondDuhamel u t m) k l) := by
  have hc : Continuous (fun t : ℝ => M12SmoothCompressions.D u t m) := by
    unfold M12SmoothCompressions.D
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact M12SmoothCompressions.density_joint_cont u m
  have hm : Integrable (fun t : ℝ => ‖weight g t‖*|t|) := by
    simpa using weight_moment g 0
  simp_rw [density_identification]
  apply (hm.const_mul 2).mono'
  · exact (((weight_continuous g).mul
      (Complex.continuous_ofReal.mul continuous_const)).mul
      ((entryMap k l).continuous.comp hc)).aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    have h := (entry_norm_le (M12SmoothCompressions.D u t m) k l).trans
      (M12SmoothCompressions.integrated_density_norm u t m)
    calc
      _ ≤ (‖weight g t‖*|t|)*2 :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      _ = _ := by ring

/-- The actual Schwartz kernel has arbitrary-order spatial decay,
without a separate measurability or absolute-moment premise. -/
theorem actual_complex_decay (g : 𝓢(ℝ,ℂ)) (u : Bonds) (k m : ℤ) (N : ℕ) :
    ‖complexEntry g u k m‖ ≤
      (2*2^N*K N*(∫ t : ℝ, ‖weight g t‖ * |t| * (1 + |t|)^N))/
        (1+|(k:ℝ)-m|+|(m:ℝ)-(k-1:ℤ)|)^N := by
  unfold complexEntry
  simpa only [density_identification] using
    fourier_bond_decay u (weight g) m k (k-1) N
      (weight_moment g N) (actual_entry_integrable g u m k (k-1))

theorem actual_real_decay (g : 𝓢(ℝ,ℂ)) (u : Bonds) (k m : ℤ) (N : ℕ) :
    |actualKernel g u k m| ≤
      (2*2^N*K N*(∫ t : ℝ, ‖weight g t‖ * |t| * (1 + |t|)^N))/
        (1+|(k:ℝ)-m|+|(m:ℝ)-(k-1:ℤ)|)^N := by
  rw [actual_complex_entry]
  exact (Complex.abs_re_le_norm _).trans (actual_complex_decay g u k m N)

end M12ActualSchwartzLocality
#print axioms M12ActualSchwartzLocality.density_identification
#print axioms M12ActualSchwartzLocality.actual_entry_integrable
#print axioms M12ActualSchwartzLocality.actual_complex_decay
#print axioms M12ActualSchwartzLocality.actual_real_decay
