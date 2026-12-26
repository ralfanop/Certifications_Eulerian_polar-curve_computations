import M15_V590J_RayNormalization

/-! The reflected negative end has its own outgoing Jost wave with the
opposite proper-distance momentum. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

def leftCoordinate (x : ℝ) : ℂ := -d.coordinate (-x)
def leftWave (x : ℝ) : ℂ := d.jost (-x)
def leftMomentum (x : ℝ) : ℂ := -d.spatialMomentum (-x)

theorem reflected_shift (x : ℝ) : shifted (-y) x = -shifted y (-x) := by
  unfold shifted
  push_cast
  ring

theorem reflected_jac (x : ℝ) : Jminus k n (shifted (-y) x) = Jplus k n (shifted y (-x)) := by
  rw [reflected_shift,Jminus,Jplus_odd,neg_neg]

theorem reflected_potential (x : ℝ) : P k n c (shifted (-y) x) = P k n c (shifted y (-x)) := by
  rw [reflected_shift,P_even]

theorem leftCoordinate_deriv {x : ℝ} (hx : x < -d.R) :
    HasDerivAt d.leftCoordinate (Jminus k n (shifted (-y) x)) x := by
  rw [reflected_jac]
  have h := ((d.coordinate_deriv (show d.R < -x by linarith)).scomp x (hasDerivAt_neg x)).neg
  convert h using 1
  simp

theorem leftWave_deriv {x : ℝ} (hx : x < -d.R) :
    HasDerivAt d.leftWave (Jminus k n (shifted (-y) x)*d.leftMomentum x) x := by
  rw [reflected_jac]
  have h := (d.jost_deriv (show d.R < -x by linarith)).scomp x (hasDerivAt_neg x)
  convert h using 1
  unfold leftMomentum
  simp

theorem leftMomentum_deriv {x : ℝ} (hx : x < -d.R) :
    HasDerivAt d.leftMomentum (Jminus k n (shifted (-y) x)*(P k n c (shifted (-y) x)-q^2)*d.leftWave x) x := by
  rw [reflected_jac,reflected_potential]
  have h := ((d.momentum_deriv (show d.R < -x by linarith)).scomp x (hasDerivAt_neg x)).neg
  convert h using 1
  simp [leftWave]

theorem leftWave_normalized :
    Tendsto (fun x => Complex.exp (I*q*d.leftCoordinate x)*d.leftWave x) atBot (𝓝 1) := by
  have h := d.jost_normalized.comp tendsto_neg_atBot_atTop
  apply h.congr'
  filter_upwards [] with x
  simp only [Function.comp_apply,leftCoordinate,leftWave]
  congr 2
  ring

theorem leftMomentum_normalized :
    Tendsto (fun x => Complex.exp (I*q*d.leftCoordinate x)*d.leftMomentum x) atBot (𝓝 (-(I*q))) := by
  have h := (d.momentum_normalized.comp tendsto_neg_atBot_atTop).neg
  apply h.congr'
  filter_upwards [] with x
  simp only [Pi.neg_apply,Function.comp_apply,leftCoordinate,leftMomentum]
  rw [mul_neg]
  congr 3
  ring

theorem leftWave_ne_zero : d.leftWave ≠ 0 := by
  intro he
  apply d.jost_ne_zero
  funext x
  have h := congrFun he (-x)
  simpa [leftWave] using h

end M15.Normalized.ComplexGeometry.RayData
