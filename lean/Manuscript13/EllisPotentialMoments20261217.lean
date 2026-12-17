import Manuscript13.EllisFourierClosure20261129
/-! Finite-window mass and moments of the actual Ellis potential. -/
open MeasureTheory Set
open scoped Topology
namespace Manuscript13.EllisPotentialMoments20261217
noncomputable section
open Manuscript13.EllisFourier20261124

def massPrimitive (a u : ℝ) : ℝ :=
  u/(2*(u^2+a^2))+Real.arctan (u/a)/(2*a)

def firstPrimitive (a u : ℝ) : ℝ := -a^2/(2*(u^2+a^2))

def secondPrimitive (a u : ℝ) : ℝ :=
  a*Real.arctan (u/a)-a^2*massPrimitive a u

theorem massPrimitive_deriv (a u : ℝ) (ha : 0<a) :
    HasDerivAt (massPrimitive a) (potential a u) u := by
  have hd : HasDerivAt (fun x : ℝ => 2*(x^2+a^2)) (2*(2*u)) u := by
    convert (((hasDerivAt_id u).pow 2).add_const (a^2)).const_mul 2 using 1 <;> simp [id_eq]
  have h := (hasDerivAt_id u).div hd (by positivity : 2*(u^2+a^2) ≠ 0)
  have ht := ((Real.hasDerivAt_arctan (u/a)).comp u ((hasDerivAt_id u).div_const a)).div_const (2*a)
  convert h.add ht using 1
  · rfl
  · unfold potential
    simp only [id_eq]
    field_simp [ha.ne',show u^2+a^2 ≠ 0 by positivity,show 1+(u/a)^2 ≠ 0 by positivity] <;> ring

theorem firstPrimitive_deriv (a u : ℝ) (ha : 0<a) :
    HasDerivAt (firstPrimitive a) (u*potential a u) u := by
  have hd : HasDerivAt (fun x : ℝ => 2*(x^2+a^2)) (2*(2*u)) u := by
    convert (((hasDerivAt_id u).pow 2).add_const (a^2)).const_mul 2 using 1 <;> simp [id_eq]
  convert (hasDerivAt_const u (-a^2)).div hd (by positivity : 2*(u^2+a^2) ≠ 0) using 1
  · rfl
  · unfold potential
    field_simp [show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem moment_identity (a u : ℝ) (ha : 0<a) :
    u^2*potential a u=a^2*cauchy a u-a^2*potential a u := by
  unfold cauchy potential
  field_simp [show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem secondPrimitive_deriv (a u : ℝ) (ha : 0<a) :
    HasDerivAt (secondPrimitive a) (u^2*potential a u) u := by
  have ht := ((Real.hasDerivAt_arctan (u/a)).comp u ((hasDerivAt_id u).div_const a)).const_mul a
  convert ht.sub ((massPrimitive_deriv a u ha).const_mul (a^2)) using 1
  · rfl
  · rw [moment_identity a u ha]
    unfold cauchy
    field_simp [ha.ne',show u^2+a^2 ≠ 0 by positivity,show 1+(u/a)^2 ≠ 0 by positivity] <;> ring

theorem potential_continuous (a : ℝ) (ha : 0<a) : Continuous (potential a) := by
  unfold potential
  exact continuous_const.div (by fun_prop) (fun u => by positivity)

theorem window_mass (a l u : ℝ) (ha : 0<a) :
    (∫ x in l..u, potential a x)=massPrimitive a u-massPrimitive a l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => massPrimitive_deriv a x ha)
    ((potential_continuous a ha).intervalIntegrable _ _)

theorem window_first (a l u : ℝ) (ha : 0<a) :
    (∫ x in l..u, x*potential a x)=firstPrimitive a u-firstPrimitive a l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => firstPrimitive_deriv a x ha)
    ((continuous_id.mul (potential_continuous a ha)).intervalIntegrable _ _)

theorem window_second (a l u : ℝ) (ha : 0<a) :
    (∫ x in l..u, x^2*potential a x)=secondPrimitive a u-secondPrimitive a l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => secondPrimitive_deriv a x ha)
    (((continuous_id.pow 2).mul (potential_continuous a ha)).intervalIntegrable _ _)

theorem symmetric_mass (a u : ℝ) (ha : 0<a) :
    (∫ x in -u..u, potential a x)=u/(u^2+a^2)+Real.arctan (u/a)/a := by
  rw [window_mass a (-u) u ha]
  simp only [massPrimitive,neg_pow_two,neg_div,Real.arctan_neg]
  field_simp [ha.ne',show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem symmetric_first (a u : ℝ) (ha : 0<a) :
    (∫ x in -u..u, x*potential a x)=0 := by
  rw [window_first a (-u) u ha]
  simp [firstPrimitive]

theorem symmetric_second (a u : ℝ) (ha : 0<a) :
    (∫ x in -u..u, x^2*potential a x)=
      a*Real.arctan (u/a)-a^2*u/(u^2+a^2) := by
  rw [window_second a (-u) u ha]
  simp only [secondPrimitive,massPrimitive,neg_div,neg_pow_two,Real.arctan_neg]
  field_simp [ha.ne',show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem half_scale_mass (a : ℝ) (ha : 0<a) :
    (∫ x in -a..a, potential a x)=(Real.pi+2)/(4*a) := by
  rw [symmetric_mass a a ha,div_self ha.ne',Real.arctan_one]
  field_simp [ha.ne'] <;> ring

theorem half_scale_second (a : ℝ) (ha : 0<a) :
    (∫ x in -a..a, x^2*potential a x)=a*(Real.pi-2)/4 := by
  rw [symmetric_second a a ha,div_self ha.ne',Real.arctan_one]
  field_simp [ha.ne'] <;> ring

theorem positive_window_first (a u : ℝ) (ha : 0<a) :
    (∫ x in (0:ℝ)..u, x*potential a x)=u^2/(2*(u^2+a^2)) := by
  rw [window_first a 0 u ha]
  unfold firstPrimitive
  field_simp [ha.ne',show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem positive_window_first_upper (a u : ℝ) (ha : 0<a) :
    (∫ x in (0:ℝ)..u, x*potential a x) ≤ 1/2 := by
  rw [positive_window_first a u ha]
  apply (div_le_iff₀ (by positivity : 0<2*(u^2+a^2))).2
  nlinarith

theorem second_integrable (a : ℝ) (ha : 0<a) :
    Integrable (fun u : ℝ => u^2*potential a u) := by
  have hp : Integrable (potential a) := Manuscript13.EllisFourierClosure20261129.potential_integrable a ha
  have h := ((cauchy_integrable a ha).const_mul (a^2)).sub (hp.const_mul (a^2))
  apply h.congr
  filter_upwards [] with x
  exact (moment_identity a x ha).symm

theorem full_second (a : ℝ) (ha : 0<a) :
    (∫ x : ℝ, x^2*potential a x)=Real.pi*a/2 := by
  have hp : Integrable (potential a) := Manuscript13.EllisFourierClosure20261129.potential_integrable a ha
  simp_rw [moment_identity a _ ha]
  rw [integral_sub ((cauchy_integrable a ha).const_mul (a^2)) (hp.const_mul (a^2)),
    integral_const_mul,integral_const_mul,cauchy_mass a ha,actual_potential_mass a ha]
  field_simp [ha.ne'] <;> ring

theorem variance_normalized (a : ℝ) (ha : 0<a) :
    (∫ x : ℝ, x^2*potential a x)/(∫ x : ℝ, potential a x)=a^2 := by
  rw [full_second a ha,actual_potential_mass a ha]
  field_simp [ha.ne',Real.pi_ne_zero] <;> ring

theorem window_mass_fraction (a : ℝ) (ha : 0<a) :
    (∫ x in -a..a, potential a x)/(∫ x : ℝ, potential a x)=1/2+1/Real.pi := by
  rw [half_scale_mass a ha,actual_potential_mass a ha]
  field_simp [ha.ne',Real.pi_ne_zero] <;> ring

theorem window_second_fraction (a : ℝ) (ha : 0<a) :
    (∫ x in -a..a, x^2*potential a x)/(∫ x : ℝ, x^2*potential a x)=1/2-1/Real.pi := by
  rw [half_scale_second a ha,full_second a ha]
  field_simp [ha.ne',Real.pi_ne_zero] <;> ring

theorem second_tail_majorant (a R u : ℝ) (ha : 0<a) (hR : 0<R) (hu : R≤|u|) :
    potential a u ≤ (u^2*potential a u)/R^2 := by
  have h : R^2≤u^2 := by nlinarith [sq_abs u,mul_nonneg (sub_nonneg.mpr hu) (show 0≤|u|+R by positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  have hp : 0≤potential a u := by unfold potential; positivity
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]

theorem massPrimitive_strict (a : ℝ) (ha : 0<a) : StrictMono (massPrimitive a) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(massPrimitive_deriv a u ha).deriv]
  unfold potential
  positivity

end
end Manuscript13.EllisPotentialMoments20261217
#print axioms Manuscript13.EllisPotentialMoments20261217.massPrimitive
#print axioms Manuscript13.EllisPotentialMoments20261217.firstPrimitive
#print axioms Manuscript13.EllisPotentialMoments20261217.secondPrimitive
#print axioms Manuscript13.EllisPotentialMoments20261217.massPrimitive_deriv
#print axioms Manuscript13.EllisPotentialMoments20261217.firstPrimitive_deriv
#print axioms Manuscript13.EllisPotentialMoments20261217.moment_identity
#print axioms Manuscript13.EllisPotentialMoments20261217.secondPrimitive_deriv
#print axioms Manuscript13.EllisPotentialMoments20261217.potential_continuous
#print axioms Manuscript13.EllisPotentialMoments20261217.window_mass
#print axioms Manuscript13.EllisPotentialMoments20261217.window_first
#print axioms Manuscript13.EllisPotentialMoments20261217.window_second
#print axioms Manuscript13.EllisPotentialMoments20261217.symmetric_mass
#print axioms Manuscript13.EllisPotentialMoments20261217.symmetric_first
#print axioms Manuscript13.EllisPotentialMoments20261217.symmetric_second
#print axioms Manuscript13.EllisPotentialMoments20261217.half_scale_mass
#print axioms Manuscript13.EllisPotentialMoments20261217.half_scale_second
#print axioms Manuscript13.EllisPotentialMoments20261217.positive_window_first
#print axioms Manuscript13.EllisPotentialMoments20261217.positive_window_first_upper
#print axioms Manuscript13.EllisPotentialMoments20261217.second_integrable
#print axioms Manuscript13.EllisPotentialMoments20261217.full_second
#print axioms Manuscript13.EllisPotentialMoments20261217.variance_normalized
#print axioms Manuscript13.EllisPotentialMoments20261217.window_mass_fraction
#print axioms Manuscript13.EllisPotentialMoments20261217.window_second_fraction
#print axioms Manuscript13.EllisPotentialMoments20261217.second_tail_majorant
#print axioms Manuscript13.EllisPotentialMoments20261217.massPrimitive_strict
