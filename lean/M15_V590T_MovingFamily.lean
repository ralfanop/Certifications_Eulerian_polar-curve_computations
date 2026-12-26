import M15_V590T_ConnectorODE

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Threshold

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} (d : RayData k n c y I)

def inverseImag (s : ℝ) (hs : 0 < s) : RayData k n c y (I/(s:ℂ)) where
  hk := d.hk
  hn := d.hn
  R := d.R
  Rpos := d.Rpos
  C := d.C
  Cnonneg := d.Cnonneg
  nonzero := div_ne_zero I_ne_zero (by exact_mod_cast hs.ne')
  reg := d.reg
  mass := d.mass
  proj := fun x hx => by
    have he : I/(s:ℂ)*Jplus k n (shifted y x) =
      ((1/s:ℝ):ℂ)*(I*Jplus k n (shifted y x)) := by push_cast; ring
    rw [he,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonneg (by positivity) (d.proj x hx)

end RayData

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

def movingR (x : ℝ) : ℂ := 1/(g.generator.distance x:ℂ)
def movingQ (x : ℝ) : ℂ := I/(g.generator.distance x:ℂ)
def movingZ (x : ℝ) : ℂ := thresholdChart (1/g.generator.distance x)
def movingScale (x : ℝ) : ℂ := (g.generator.distance x:ℂ)^3

theorem movingD_pos {x : ℝ} (hx : 0 < x) : 0 < g.generator.distance x :=
  hx.trans_le (g.generator.distance_ge hx.le)

theorem movingR_ne {x : ℝ} (hx : 0 < x) : g.movingR x ≠ 0 :=
  div_ne_zero one_ne_zero (by exact_mod_cast (g.movingD_pos hx).ne')

theorem movingQ_exp {x : ℝ} (hx : 0 < x) (j : ℤ) :
    Complex.exp (deck j (g.movingZ x)) = g.movingQ x := by
  rw [deck_exp,movingZ,thresholdChart_exp (one_div_pos.mpr (g.movingD_pos hx))]
  unfold movingQ
  push_cast
  ring

theorem movingQ_sq (x : ℝ) : (g.movingQ x)^2 = -(g.movingR x)^2 := by
  unfold movingQ movingR
  rw [div_pow,div_pow,I_sq,one_pow,neg_div]

theorem movingShift {x : ℝ} (hx : 0 < x) (j : ℤ) :
    logShift k n (deck j (g.movingZ x)) = turnShift k n j :=
  turnShift_eq_logShift j (one_div_pos.mpr (g.movingD_pos hx))

end LogGeometry

/-- A fixed valid end and an actual unit-frequency ray, reused at
all small positive imaginary frequencies. -/
structure MovingFamily {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)
    (c : ℂ) (j : ℤ) where
  R : ℝ
  T : ℝ
  endGeom : EndGeometry k n R T
  baseRay : RayData k n c (turnShift k n j) I
  inside : |turnShift k n j| < T

theorem movingFamily_exists {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)
    (c : ℂ) (j : ℤ) : Nonempty (MovingFamily g c j) := by
  let T := |turnShift k n j|+1
  obtain ⟨R,⟨e⟩⟩ := endGeometry_exists g.hk g.hn T (by dsimp [T]; positivity) c
  obtain ⟨d⟩ := imaginary_ray_exists g.hk g.hn c (phase_turnShift g.hk g.hn j)
  exact ⟨⟨R,T,e,d,by dsimp [T]; linarith⟩⟩

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def cutoff : ℝ := max m.R m.baseRay.R

theorem cutoff_pos : 0 < m.cutoff := m.endGeom.Rpos.trans_le (le_max_left _ _)

theorem pos_of_cutoff {x : ℝ} (hx : m.cutoff < x) : 0 < x := m.cutoff_pos.trans hx

theorem end_lt {x : ℝ} (hx : m.cutoff < x) : m.R < x := (le_max_left _ _).trans_lt hx

theorem ray_lt {x : ℝ} (hx : m.cutoff < x) : m.baseRay.R < x := (le_max_right _ _).trans_lt hx

def ray {x : ℝ} (hx : m.cutoff < x) :
    RayData k n c (turnShift k n j) (g.movingQ x) :=
  m.baseRay.inverseImag (g.generator.distance x) (g.movingD_pos (m.pos_of_cutoff hx))

theorem ray_R {x : ℝ} (hx : m.cutoff < x) : (m.ray hx).R = m.baseRay.R := rfl

theorem ray_R_lt {x : ℝ} (hx : m.cutoff < x) : (m.ray hx).R < x :=
  m.ray_lt hx

def extState (x : ℝ) (z : ℂ) : State :=
  if h : m.cutoff < x then m.endGeom.rayExtension (m.ray h) (m.end_lt h) m.inside z else 0

theorem extState_eq {x : ℝ} (hx : m.cutoff < x) (z : ℂ) :
    m.extState x z = m.endGeom.rayExtension (m.ray hx) (m.end_lt hx) m.inside z := by
  simp [extState,hx]

theorem extState_endpoint {x : ℝ} (hx : m.cutoff < x) :
    m.extState x (shifted (turnShift k n j) x) = ((m.ray hx).jost x,(m.ray hx).spatialMomentum x) := by
  rw [m.extState_eq hx,m.endGeom.rayExtension_initial]
  rfl

theorem extState_global {x : ℝ} (hx : m.cutoff < x) :
    m.extState x x = g.state c (LogGeometry.deck j (g.movingZ x)) x := by
  rw [m.extState_eq hx]
  exact m.endGeom.rayExtension_global (m.ray hx) g
    (g.movingQ_exp (m.pos_of_cutoff hx) j) (g.movingShift (m.pos_of_cutoff hx) j)
    (m.end_lt hx) (m.ray_R_lt hx) m.inside

def posState (x y : ℝ) : ℂ := (m.extState x (shifted y x)).1
def momState (x y : ℝ) : ℂ := (m.extState x (shifted y x)).2
def distState (_m : MovingFamily g c j) (x y : ℝ) : ℂ := continuedDistance k g.hk.le n x y

def S (x y : ℝ) : ℂ := modulation (g.movingR x) (m.distState x y) (m.posState x y)
def U (x y : ℝ) : ℂ := modMomentum (g.movingR x) (m.distState x y) (m.posState x y) (m.momState x y)
def J (_m : MovingFamily g c j) (x y : ℝ) : ℂ := I*Jplus k n (shifted y x)
def V (_m : MovingFamily g c j) (x y : ℝ) : ℂ := P k n c (shifted y x)

theorem distState_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (m.distState x) (m.J x v) v :=
  m.endGeom.vertical_distance_deriv (m.end_lt hx) hv

theorem state_vertical_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (fun u : ℝ => m.extState x (shifted u x))
      (I • farA k n c (g.movingQ x) (shifted v x) (m.extState x (shifted v x))) v := by
  simp only [m.extState_eq hx]
  exact m.endGeom.vertical_state_deriv (m.ray hx) (m.end_lt hx) m.inside hv

theorem pos_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (m.posState x) (m.J x v*m.momState x v) v := by
  have h := (m.state_vertical_deriv hx hv).fst
  simpa [posState,momState,J,farA_apply,smul_eq_mul,mul_assoc] using h

theorem mom_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (m.momState x) (m.J x v*(m.V x v+(g.movingR x)^2)*m.posState x v) v := by
  have h := (m.state_vertical_deriv hx hv).snd
  simpa [posState,momState,J,V,farA_apply,smul_eq_mul,mul_assoc,g.movingQ_sq] using h

theorem S_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (m.S x) ((g.movingR x*m.J x v)*m.U x v) v :=
  modulation_deriv (m.distState_deriv hx hv) (m.pos_deriv hx hv) (g.movingR_ne (m.pos_of_cutoff hx))

theorem U_deriv {x v : ℝ} (hx : m.cutoff < x) (hv : |v| < m.T) :
    HasDerivAt (m.U x) (2*(g.movingR x*m.J x v)*m.U x v+
        (m.J x v*m.V x v/g.movingR x)*m.S x v) v :=
  modMomentum_deriv (m.distState_deriv hx hv) (m.pos_deriv hx hv) (m.mom_deriv hx hv)
    (g.movingR_ne (m.pos_of_cutoff hx))

theorem ray_seed_exact {x : ℝ} (hx : m.cutoff < x) :
    (m.S x (turnShift k n j)-1,m.U x (turnShift k n j)) =
      (modulation (g.movingR x) ((m.ray hx).coordinate x) ((m.ray hx).jost x)-1,
       modMomentum (g.movingR x) ((m.ray hx).coordinate x) ((m.ray hx).jost x) ((m.ray hx).spatialMomentum x)) := by
  unfold S U posState momState distState
  rw [m.extState_endpoint hx,(m.ray hx).coordinate_exact (m.ray_R_lt hx).le]

end MovingFamily
end M15.Normalized.ComplexGeometry
