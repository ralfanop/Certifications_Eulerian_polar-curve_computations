import M15_V590R_PositiveJost

noncomputable section
set_option maxHeartbeats 650000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold

theorem midpoint_slope_lower (A : ℝ → ℝ) (a₁ : ℝ)
    (hder : Tendsto (fun r : ℝ => (A r-A 0)/r) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (hconv : ∀ r : ℝ, 0 < r → 0 ≤ A 0-2*A r+A (2*r)) {r : ℝ} (hr : 0 < r) :
    0 ≤ A r-A 0-a₁*r := by
  let t (j : ℕ) := r*(1/2:ℝ)^j
  have hp (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun j => hp j⟩
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul r
  have hstep (j : ℕ) : (A (t (j+1))-A 0)/t (j+1) ≤ (A (t j)-A 0)/t j := by
    have he : t j = 2*t (j+1) := by unfold t; rw [pow_succ]; ring
    have h := hconv (t (j+1)) (hp (j+1))
    rw [he]
    apply (div_le_div_iff₀ (hp _) (by positivity)).mpr
    nlinarith [mul_nonneg h (hp (j+1)).le]
  have hn (j : ℕ) : (A (t j)-A 0)/t j ≤ (A r-A 0)/r := by
    induction j with
    | zero => simp [t]
    | succ j ih => exact (hstep j).trans ih
  have h := le_of_tendsto (hder.comp ht) (Eventually.of_forall hn)
  have hh := (le_div_iff₀ hr).mp h
  linarith

theorem cubic_remainder_identity (A A₀ a₁ I I₀ r : ℝ) (hA : A ≠ 0) (h0 : A₀ ≠ 0) (hr : r ≠ 0) :
    ((-r-r^2*I)/(A₀*A)+r/A₀^2-(-I₀/A₀^2+a₁/A₀^3)*r^2)/r^3 =
    (A-A₀-a₁*r)/(r^2*A₀^2*A) + (I₀-I)/(r*A₀*A) +
      ((I₀/A₀^2-a₁/A₀^3)*((A-A₀)/r))/A := by
  field_simp
  ring

/-- A cubic bound for the quotient is incompatible with the concrete
positive-tail second-difference obstruction. This is a radial statement,
not an assertion about periods on an unproved finite covering. -/
theorem cubic_bound_forces_second_bound (A I : ℝ → ℝ) (a₁ I₀ : ℝ)
    (hA : ∀ r ≥ 0, 1 ≤ A r)
    (hAupper : ∀ r ≥ 0, A r ≤ A 0)
    (hI : ∀ r > 0, I r ≤ I₀)
    (hder : Tendsto (fun r : ℝ => (A r-A 0)/r) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (hconv : ∀ r > 0, 0 ≤ A 0-2*A r+A (2*r))
    (hbound : ∃ M δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ →
      ((-r-r^2*I r)/(A 0*A r)+r/(A 0)^2-(-I₀/(A 0)^2+a₁/(A 0)^3)*r^2)/r^3 ≤ M) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ → A 0-2*A r+A (2*r) ≤ K*r^2 := by
  obtain ⟨M,δ,hδ,hb⟩ := hbound
  let P := I₀/(A 0)^2-a₁/(A 0)^3
  let L := |a₁|+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hn : ∀ᶠ r in 𝓝[>] (0:ℝ), |(A r-A 0)/r| < L := by
    have ht := hder.abs
    exact ht.eventually_lt_const (by dsimp [L]; linarith)
  obtain ⟨ε,hε,hclose⟩ := (eventually_nhdsWithin_iff.mp hn).exists_mem
  -- Use a right-neighborhood interval to make the derivative bound uniform.
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hε
  have hsmall (r : ℝ) (hr : 0 < r) (hrη : r < η) : |(A r-A 0)/r| ≤ L := by
    apply le_of_lt
    apply hclose
    · apply hη'
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using hrη
    · exact hr
  let d := min δ η/2
  have hd : 0 < d := by dsimp [d]; positivity
  let K := (max M 0+|P| *L)*(A 0)^3
  have hK : 0 ≤ K := by dsimp [K]; have := hA 0 le_rfl; positivity
  have hR (r : ℝ) (hr : 0 < r) (hrd : r < min δ η) :
      A r-A 0-a₁*r ≤ K*r^2 := by
    have ha := hA r hr.le
    have ha0 := hA 0 le_rfl
    have har : 0 < A r := by linarith
    have h0 : 0 < A 0 := by linarith
    have h := hb r hr (hrd.trans_le (min_le_left _ _))
    rw [cubic_remainder_identity _ _ _ _ _ _ har.ne' h0.ne' hr.ne'] at h
    have hi : 0 ≤ (I₀-I r)/(r*A 0*A r) := div_nonneg (sub_nonneg.mpr (hI r hr)) (by positivity)
    have hE : -(|P| *L) ≤ P*((A r-A 0)/r)/A r := by
      apply (le_div_iff₀ har).mpr
      have hnorm := (mul_le_mul_of_nonneg_left (hsmall r hr (hrd.trans_le (min_le_right _ _))) (abs_nonneg P))
      have hab := neg_abs_le (P*((A r-A 0)/r))
      rw [abs_mul] at hab
      have hneg : -(|P| *L) ≤ P*((A r-A 0)/r) := by linarith
      exact (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr (mul_nonneg (abs_nonneg P) hL))).trans_eq (mul_one _) |>.trans hneg
    change (A r-A 0-a₁*r)/(r^2*A 0^2*A r)+(I₀-I r)/(r*A 0*A r)+P*((A r-A 0)/r)/A r ≤ M at h
    have hmain : (A r-A 0-a₁*r)/(r^2*A 0^2*A r) ≤ max M 0+|P| *L := by linarith [le_max_left M 0]
    have h' := (div_le_iff₀ (by positivity : 0 < r^2*A 0^2*A r)).mp hmain
    apply h'.trans
    have hp : r^2*A 0^2*A r ≤ r^2*(A 0)^3 := by
      calc
        _ ≤ r^2*A 0^2*A 0 := mul_le_mul_of_nonneg_left (hAupper r hr.le) (by positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ max M 0+|P| *L)).trans_eq (by dsimp [K]; ring)
  refine ⟨4*K,d,hd,fun r hr hrd => ?_⟩
  have h2 : 2*r < min δ η := by dsimp [d] at hrd; linarith
  have hR2 := hR (2*r) (by positivity) h2
  have hR1 := midpoint_slope_lower A a₁ hder hconv hr
  nlinarith

end M15.Threshold
