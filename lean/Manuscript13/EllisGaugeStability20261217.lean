import Manuscript13.EulerianMagneticApplications20261216
/-! Quantitative stability of the concrete L² magnetic gauge and
covariance under the superposition of exact potentials. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisGaugeStability20261217
noncomputable section
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.EulerianMagneticApplications20261216
open Manuscript13.MellinPlancherelMultiplier20261124 (H)

theorem phase_sum_potential (χ ψ : ℝ → ℝ) (q x : ℝ) :
    phase (fun t => χ t+ψ t) q x=phase χ q x*phase ψ q x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_const_potential (c q x : ℝ) :
    phase (fun _ => c) q x=Complex.exp (Complex.I*((q*c:ℝ):ℂ)) := rfl

theorem phase_neg_potential (χ : ℝ → ℝ) (q x : ℝ) :
    phase (fun t => -χ t) q x=phase χ (-q) x := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_scale_potential (χ : ℝ → ℝ) (p q x : ℝ) :
    phase (fun t => p*χ t) q x=phase χ (p*q) x := by
  unfold phase
  congr 1
  push_cast
  ring

theorem gauge_sum_potential (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ) (q : ℝ) (f : H volume) :
    gauge (fun t => χ t+ψ t) (hχ.add hψ) q f=gauge χ hχ q (gauge ψ hψ q f) := by
  apply Lp.ext
  filter_upwards [gauge_ae (fun t => χ t+ψ t) (hχ.add hψ) q f,gauge_ae χ hχ q (gauge ψ hψ q f),gauge_ae ψ hψ q f] with x h1 h2 h3
  rw [h1,h2,h3,phase_sum_potential,mul_assoc]

theorem gauge_neg_potential (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    gauge (fun t => -χ t) hχ.neg q f=gauge χ hχ (-q) f := by
  apply Lp.ext
  filter_upwards [gauge_ae (fun t => -χ t) hχ.neg q f,gauge_ae χ hχ (-q) f] with x h1 h2
  rw [h1,h2,phase_neg_potential]

theorem gauge_scale_potential (χ : ℝ → ℝ) (hχ : Continuous χ) (p q : ℝ) (f : H volume) :
    gauge (fun t => p*χ t) (continuous_const.mul hχ) q f=gauge χ hχ (p*q) f := by
  apply Lp.ext
  filter_upwards [gauge_ae (fun t => p*χ t) (continuous_const.mul hχ) q f,gauge_ae χ hχ (p*q) f] with x h1 h2
  rw [h1,h2,phase_scale_potential]

theorem gauge_const_apply (c q : ℝ) (f : H volume) :
    gauge (fun _ => c) continuous_const q f=Complex.exp (Complex.I*((q*c:ℝ):ℂ)) • f := by
  apply Lp.ext
  filter_upwards [gauge_ae (fun _ => c) continuous_const q f,Lp.coeFn_smul (Complex.exp (Complex.I*((q*c:ℝ):ℂ))) f] with x h1 h2
  rw [h1,h2,phase_const_potential]
  rfl

theorem gauge_commute (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ) (p q : ℝ) (f : H volume) :
    gauge χ hχ p (gauge ψ hψ q f)=gauge ψ hψ q (gauge χ hχ p f) := by
  apply Lp.ext
  filter_upwards [gauge_ae χ hχ p (gauge ψ hψ q f),gauge_ae ψ hψ q f,
    gauge_ae ψ hψ q (gauge χ hχ p f),gauge_ae χ hχ p f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem phase_increment_bound (χ : ℝ → ℝ) (q x : ℝ) :
    ‖phase χ q x-1‖≤2*|q*χ x| := by
  have hn : ‖Complex.I*((q*χ x:ℝ):ℂ)‖=|q*χ x| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : |q*χ x|≤1
  · have hh := Complex.norm_exp_sub_one_le (show ‖Complex.I*((q*χ x:ℝ):ℂ)‖≤1 by rwa [hn])
    rw [hn] at hh
    exact hh
  · calc
      _ ≤ ‖phase χ q x‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [phase_norm,norm_one]; norm_num
      _ ≤ _ := by linarith [lt_of_not_ge h]

theorem phase_charge_difference (χ : ℝ → ℝ) (p q x : ℝ) :
    phase χ p x-phase χ q x=(phase χ (p-q) x-1)*phase χ q x := by
  rw [show phase χ p x=phase χ (p-q) x*phase χ q x from by rw [← phase_comp,sub_add_cancel]]
  ring

theorem phase_charge_bound (χ : ℝ → ℝ) (p q x : ℝ) :
    ‖phase χ p x-phase χ q x‖≤2*|p-q| *|χ x| := by
  rw [phase_charge_difference,norm_mul,phase_norm,mul_one]
  simpa only [abs_mul,mul_assoc] using phase_increment_bound χ (p-q) x

theorem phase_potential_difference (χ ψ : ℝ → ℝ) (q x : ℝ) :
    phase χ q x-phase ψ q x=(phase (fun t=>χ t-ψ t) q x-1)*phase ψ q x := by
  have h : phase χ q x=phase (fun t=>χ t-ψ t) q x*phase ψ q x := by
    rw [← phase_sum_potential]
    congr 1
    funext t
    ring
  rw [h]
  ring

theorem phase_potential_bound (χ ψ : ℝ → ℝ) (q x : ℝ) :
    ‖phase χ q x-phase ψ q x‖≤2*|q| *|χ x-ψ x| := by
  rw [phase_potential_difference,norm_mul,phase_norm,mul_one]
  simpa only [abs_mul,mul_assoc] using phase_increment_bound (fun t=>χ t-ψ t) q x

theorem gauge_charge_bound (χ : ℝ → ℝ) (hχ : Continuous χ) (B p q : ℝ) (hB : 0≤B)
    (hb : ∀ x, |χ x|≤B) (f : H volume) :
    ‖gauge χ hχ p f-gauge χ hχ q f‖≤(2*|p-q| *B)*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gauge_ae χ hχ p f,gauge_ae χ hχ q f,
    Lp.coeFn_sub (gauge χ hχ p f) (gauge χ hχ q f)] with x hp hq hs
  rw [hs]
  change ‖gauge χ hχ p f x-gauge χ hχ q f x‖≤_
  rw [hp,hq,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((phase_charge_bound χ p q x).trans (mul_le_mul_of_nonneg_left (hb x) (by positivity))) (norm_nonneg _)

theorem gauge_potential_bound (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ) (B q : ℝ)
    (hB : 0≤B) (hb : ∀ x, |χ x-ψ x|≤B) (f : H volume) :
    ‖gauge χ hχ q f-gauge ψ hψ q f‖≤(2*|q| *B)*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gauge_ae χ hχ q f,gauge_ae ψ hψ q f,
    Lp.coeFn_sub (gauge χ hχ q f) (gauge ψ hψ q f)] with x hp hq hs
  rw [hs]
  change ‖gauge χ hχ q f x-gauge ψ hψ q f x‖≤_
  rw [hp,hq,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((phase_potential_bound χ ψ q x).trans (mul_le_mul_of_nonneg_left (hb x) (by positivity))) (norm_nonneg _)

theorem gauge_charge_opNorm (χ : ℝ → ℝ) (hχ : Continuous χ) (B p q : ℝ)
    (hB : 0≤B) (hb : ∀ x, |χ x|≤B) :
    ‖gauge χ hχ p-gauge χ hχ q‖≤2*|p-q| *B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact gauge_charge_bound χ hχ B p q hB hb f

theorem gauge_potential_opNorm (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ) (B q : ℝ)
    (hB : 0≤B) (hb : ∀ x, |χ x-ψ x|≤B) :
    ‖gauge χ hχ q-gauge ψ hψ q‖≤2*|q| *B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact gauge_potential_bound χ ψ hχ hψ B q hB hb f

def angularGauge (a : ℝ) (ha : 0<a) (q : ℝ) : H volume →L[ℂ] H volume :=
  gauge (fun x => Real.arctan (x/a)) (by fun_prop) q

theorem angularGauge_bound (a : ℝ) (ha : 0<a) (p q : ℝ) :
    ‖angularGauge a ha p-angularGauge a ha q‖≤Real.pi*|p-q| := by
  unfold angularGauge
  have h := gauge_charge_opNorm (fun x=>Real.arctan (x/a)) (by fun_prop) (Real.pi/2) p q
    (by positivity) (fun x=>abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x/a)).le,(Real.arctan_lt_pi_div_two (x/a)).le⟩)
  convert h using 1 <;> ring

theorem angularGauge_zero (a : ℝ) (ha : 0<a) (f : H volume) : angularGauge a ha 0 f=f :=
  gauge_zero _ _ f

theorem angularGauge_increment (a : ℝ) (ha : 0<a) (q : ℝ) (f : H volume) :
    ‖angularGauge a ha q f-f‖≤Real.pi*|q| *‖f‖ := by
  have h := angularGauge_bound a ha q 0
  rw [sub_zero] at h
  have h' := ContinuousLinearMap.le_opNorm (angularGauge a ha q-angularGauge a ha 0) f
  change ‖angularGauge a ha q f-angularGauge a ha 0 f‖≤_ at h'
  rw [angularGauge_zero a ha f] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem coordinateHolonomy_add_potential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ ψ : E → ℝ) (γ : ℝ → E) (q : ℝ)
    (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) :
    coordinateHolonomy (fun x=>χ x+ψ x) q γ=coordinateHolonomy χ q γ*coordinateHolonomy ψ q γ := by
  unfold coordinateHolonomy
  rw [coordinate_exact _ γ (hχ.add hψ) hγ,coordinate_exact χ γ hχ hγ,coordinate_exact ψ γ hψ hγ,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coordinateHolonomy_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c q : ℝ) (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) :
    coordinateHolonomy (fun _=>c) q γ=1 := by
  unfold coordinateHolonomy
  rw [coordinate_exact _ γ contDiff_const hγ]
  simp

theorem coordinateHolonomy_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (γ : ℝ → E) (p q : ℝ) (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) :
    coordinateHolonomy (fun x=>p*χ x) q γ=coordinateHolonomy χ (p*q) γ := by
  unfold coordinateHolonomy
  rw [coordinate_exact _ γ (contDiff_const.mul hχ) hγ,coordinate_exact χ γ hχ hγ]
  congr 1
  push_cast
  ring
end
end Manuscript13.EllisGaugeStability20261217
#print axioms Manuscript13.EllisGaugeStability20261217.phase_sum_potential
#print axioms Manuscript13.EllisGaugeStability20261217.phase_const_potential
#print axioms Manuscript13.EllisGaugeStability20261217.phase_neg_potential
#print axioms Manuscript13.EllisGaugeStability20261217.phase_scale_potential
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_sum_potential
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_neg_potential
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_scale_potential
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_const_apply
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_commute
#print axioms Manuscript13.EllisGaugeStability20261217.phase_increment_bound
#print axioms Manuscript13.EllisGaugeStability20261217.phase_charge_difference
#print axioms Manuscript13.EllisGaugeStability20261217.phase_charge_bound
#print axioms Manuscript13.EllisGaugeStability20261217.phase_potential_difference
#print axioms Manuscript13.EllisGaugeStability20261217.phase_potential_bound
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_charge_bound
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_potential_bound
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_charge_opNorm
#print axioms Manuscript13.EllisGaugeStability20261217.gauge_potential_opNorm
#print axioms Manuscript13.EllisGaugeStability20261217.angularGauge
#print axioms Manuscript13.EllisGaugeStability20261217.angularGauge_bound
#print axioms Manuscript13.EllisGaugeStability20261217.angularGauge_zero
#print axioms Manuscript13.EllisGaugeStability20261217.angularGauge_increment
#print axioms Manuscript13.EllisGaugeStability20261217.coordinateHolonomy_add_potential
#print axioms Manuscript13.EllisGaugeStability20261217.coordinateHolonomy_constant
#print axioms Manuscript13.EllisGaugeStability20261217.coordinateHolonomy_scale
