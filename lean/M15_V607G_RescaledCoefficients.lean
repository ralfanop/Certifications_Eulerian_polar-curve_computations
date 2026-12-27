import M15_V607G_RescaledRay

/-! Equality of the actual radial coefficients with the fixed,
frequency-independent Volterra recursion. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem scaledCoordinate_ge_one (g : Generator) {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) :
    1 ≤ scaledCoordinate g x t :=
  (scaledCoordinate_eq_one g hx).ge.trans ((scaledCoordinate_strictMono g hx).monotone ht)

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {x : ℝ} {hk : 0 < k}
variable (d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))

theorem rescaledPotential_meas (hd : d.R ≤ x) : StronglyMeasurable (d.rescaledPotential (hk:=hk)) := by
  exact (d.normalizedPotential_meas hd).comp_measurable
    (((scaledGenerator k hk.le n).U_cont.comp (continuous_const.mul continuous_id)).measurable)

theorem rescaledPotential_coordinate (hx : 0 < x) (u : ℝ) :
    (d.rescaledPotential (hk:=hk)) (scaledCoordinate (scaledGenerator k hk.le n) x u) =
      d.normalizedPotential x u := by
  unfold rescaledPotential
  rw [scaledPoint_coordinate _ hx]

theorem rescaledSource_eq (hx : 0 < x) (hd : d.R ≤ x) {t : ℝ} (ht : x ≤ t) :
    d.riccatiBase x (rayScale (scaledGenerator k hk.le n) x) t =
    fixedSource (d.rescaledPotential (hk:=hk)) (scaledCoordinate (scaledGenerator k hk.le n) x t) := by
  let g := scaledGenerator k hk.le n
  rw [← d.properSource_actual hx hd t]
  unfold properSource fixedSource applyKernel
  dsimp only
  rw [← integral_const_mul,← integral_const_mul,scaledIntegral_change g hx]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hu' : x ≤ u := (show x < u from hu).le
  rw [(d.rescaledPhase_eq (hk:=hk)) hx hd ht hu',(d.rescaledPotential_coordinate (hk:=hk)) hx,
    rayScale_eq _ ht,fixedScale_eq (scaledCoordinate_ge_one g hx ht),Complex.real_smul]
  unfold properDensity fixedDensity
  dsimp only
  rw [rayScale_eq _ hu',fixedScale_eq (scaledCoordinate_ge_one g hx hu')]
  let phase := fixedPhase (scaledCoordinate g x t) (scaledCoordinate g x u)
  change (g.distance t:ℂ)^3*(phase*(((g.D u:ℂ)/(g.distance u:ℂ)^4)*d.normalizedPotential x u)) =
    ((g.D u/g.distance x:ℝ):ℂ)*(((g.distance t/g.distance x:ℝ):ℂ)^3*
      (phase*((1/((g.distance u/g.distance x:ℝ):ℂ)^4)*d.normalizedPotential x u)))
  push_cast
  have hxne : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast (hx.trans_le (g.distance_ge hx.le)).ne'
  have hune : (g.distance u:ℂ) ≠ 0 := by exact_mod_cast ((hx.trans_le hu').trans_le (g.distance_ge (hx.le.trans hu'))).ne'
  field_simp [hxne,hune] <;> first | exact hk | ring

theorem rescaledRadialCoefficient_eq (hx : 0 < x) (hd : d.R ≤ x) (j : ℕ) :
    ∀ t ≥ x, d.radialProfileCoefficient x j t =
      fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j (scaledCoordinate (scaledGenerator k hk.le n) x t) := by
  let g := scaledGenerator k hk.le n
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro t ht
    cases j with
    | zero =>
      rw [d.radialProfileCoefficient_zero]
      unfold fixedRadialCoefficient
      rw [radialCoefficient_zero]
      exact (d.rescaledSource_eq (hk:=hk)) hx hd ht
    | succ j =>
      rw [d.radialProfileCoefficient_succ]
      unfold fixedRadialCoefficient
      rw [radialCoefficient_succ]
      unfold applyKernel
      rw [scaledIntegral_change g hx]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      have hu' : x ≤ u := (show x < u from hu).le
      rw [(d.rescaledKernel_eq (hk:=hk)) hx hd ht hu',(d.rescaledWeight_eq (hk:=hk)) hx hd hu',Complex.real_smul,Complex.real_smul]
      have he : (∑ ij ∈ Finset.antidiagonal j,
        d.radialProfileCoefficient x ij.1 u*d.radialProfileCoefficient x ij.2 u) =
        ∑ ij ∈ Finset.antidiagonal j, fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) ij.1 (scaledCoordinate g x u)*
          fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) ij.2 (scaledCoordinate g x u) := by
        apply Finset.sum_congr rfl
        intro ij hij
        have h := Finset.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega) u hu',ih ij.2 (by omega) u hu']
      rw [he]
      let Q := ∑ ij ∈ Finset.antidiagonal j, fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) ij.1 (scaledCoordinate g x u)*
        fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) ij.2 (scaledCoordinate g x u)
      let K := fixedKernel (scaledCoordinate g x t) (scaledCoordinate g x u)
      let w := fixedWeight (scaledCoordinate g x u)
      let a : ℂ := ((g.D u/g.distance x:ℝ):ℂ)
      change K*((a*w)*Q) = a*(K*(w*Q))
      ring

theorem rescaledRadialCoefficient_center (hx : 0 < x) (hd : d.R ≤ x) (j : ℕ) :
    d.radialProfileCoefficient x j x = fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j 1 := by
  rw [(d.rescaledRadialCoefficient_eq (hk:=hk)) hx hd j x le_rfl,scaledCoordinate_eq_one _ hx]

end RayData

end M15.Normalized.ComplexGeometry
