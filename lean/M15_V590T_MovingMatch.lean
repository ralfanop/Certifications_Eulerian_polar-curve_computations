import M15_V590T_EndSystem

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Threshold

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} (d : RayData k n c y I)

/-- The projected positivity condition for an integer-turn ray is
unchanged under positive rescaling of the imaginary frequency. -/
def rescaleImag (r : ℝ) (hr : 0 < r) : RayData k n c y ((r:ℂ)*I) where
  hk := d.hk
  hn := d.hn
  R := d.R
  Rpos := d.Rpos
  C := d.C
  Cnonneg := d.Cnonneg
  nonzero := mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero
  reg := d.reg
  mass := d.mass
  proj := fun x hx => by
    rw [mul_assoc,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonneg hr.le (d.proj x hx)

end RayData

theorem imaginary_ray_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) : Nonempty (RayData k n c y I) :=
  rayData_exists hk hn c y I (by simp [hy])

namespace EndGeometry
variable {k : ℝ} {n : ℕ} {R T : ℝ} (e : EndGeometry k n R T)
variable {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

def rayState (x : ℝ) : State := (d.jost x,d.spatialMomentum x)

def raySystem {x : ℝ} (hx : R < x) (hy : |y| < T) : System :=
  e.system c (e.shifted_mem hx hy) (rayState d x)

def rayExtension {x : ℝ} (hx : R < x) (hy : |y| < T) (z : ℂ) : State :=
  (e.raySystem d hx hy).solution q z

theorem rayExtension_deriv {x : ℝ} (hx : R < x) (hy : |y| < T)
    {z : ℂ} (hz : z ∈ e.domain) :
    HasDerivAt (e.rayExtension d hx hy) (farA k n c q z (e.rayExtension d hx hy z)) z :=
  e.system_deriv c q (e.shifted_mem hx hy) hz (rayState d x)

theorem rayExtension_initial {x : ℝ} (hx : R < x) (hy : |y| < T) :
    e.rayExtension d hx hy (shifted y x) = rayState d x :=
  e.system_initial c q (e.shifted_mem hx hy) (rayState d x)

theorem rayExtension_matches {x X : ℝ} (hx : R < x) (hd : d.R < x)
    (hy : |y| < T) (hX : x ≤ X) :
    e.rayExtension d hx hy (shifted y X) = rayState d X := by
  let A := fun t : ℝ => farA k n c q (shifted y t)
  have hs : Continuous (shifted y) := shifted_cont y
  have hmaps : MapsTo (shifted y) (Icc x X) e.domain :=
    fun t ht => e.shifted_mem (hx.trans_le ht.1) hy
  have ha : ContinuousOn A (Icc x X) :=
    (e.raySystem d hx hy).A_continuous (mem_univ q) |>.comp hs.continuousOn hmaps
  apply real_system_initial_unique hX A
    (fun t => e.rayExtension d hx hy (shifted y t)) (rayState d) ha
  · intro t ht
    simpa [A,Function.comp_def,smul_eq_mul] using
      (e.rayExtension_deriv d hx hy (hmaps ht)).scomp t (shifted_deriv y t)
  · intro t ht
    rw [show A t (rayState d t) = (Jplus k n (shifted y t)*d.spatialMomentum t,
        Jplus k n (shifted y t)*(P k n c (shifted y t)-q^2)*d.jost t) by simp [A,rayState,farA_apply]]
    exact (d.jost_deriv (hd.trans_le ht.1)).prodMk (d.momentum_deriv (hd.trans_le ht.1))
  · exact e.rayExtension_initial d hx hy

/-- The extended ray and the chart defining the global spectral
continuation coincide at the real moving point. Comparison takes
place at a far common point, but no bound on the chart cutoff is
required. -/
theorem rayExtension_global {B : ℝ} (g : LogGeometry k n B) {ζ : ℂ}
    (hq : Complex.exp ζ=q) (hyζ : logShift k n ζ=y)
    {x : ℝ} (hx : R < x) (hd : d.R < x) (hy : |y| < T) :
    e.rayExtension d hx hy x = g.state c ζ x := by
  let p := g.chart c ζ
  have hqD : q ∈ Metric.ball (Complex.exp ζ) p.r := hq ▸ Metric.mem_ball_self p.rpos
  have hyD : p.data.a < y ∧ y < p.data.b := by
    rw [← hyζ,← p.shift_eq]
    exact ⟨p.data.ya,p.data.yb⟩
  let X := max x p.data.band.R+1
  have hxX : x < X := by dsimp [X]; linarith [le_max_left x p.data.band.R]
  have hpX : p.data.band.R < X := by dsimp [X]; linarith [le_max_right x p.data.band.R]
  let z := shifted y X
  have hz : z ∈ e.domain := e.shifted_mem (hx.trans hxX) hy
  have hzD : z ∈ p.data.band.spatial := shifted_mem_halfStrip hpX hyD.1 hyD.2
  have hmatch : e.rayExtension d hx hy z = p.data.farState q z := by
    rw [e.rayExtension_matches d hx hd hy hxX.le,p.data.farState_match hqD hzD,
      p.data.band.wave_exact hqD,p.data.band.momentum_exact hzD hqD]
    exact Prod.ext
      ((p.data.band.band q hqD).wave_ray_agrees y hyD.1 hyD.2 d hpX (hd.trans hxX).le).symm
      ((p.data.band.band q hqD).momentum_ray_agrees y hyD.1 hyD.2 d hpX (hd.trans hxX)).symm
  have hXend := e.real_mem (hx.trans hxX)
  have hXfar := p.data.band.far_real hpX
  have hXmatch : e.rayExtension d hx hy X = p.data.farState q X :=
    initial_unique ((halfStrip_convex R (-T) T).inter p.data.band.far_convex)
      ⟨hz,p.data.band.spatial_in_far hzD⟩ ⟨hXend,hXfar⟩
      (((e.raySystem d hx hy).A_continuous (mem_univ q)).mono inter_subset_left)
      (fun w hw => e.rayExtension_deriv d hx hy hw.1)
      (fun w hw => p.data.farState_deriv hqD hw.2) hmatch
  have hcentral : (X:ℂ) ∈ globalStrip B := globalStrip_real g.Bpos X
  have hXstate : e.rayExtension d hx hy X = g.state c ζ X := by
    change e.rayExtension d hx hy X = p.data.rightState (Complex.exp ζ) X
    exact hXmatch.trans ((p.data.rightState_far hqD ⟨hcentral,hXfar⟩).symm.trans
      (congrArg (fun v => p.data.rightState v X) hq.symm))
  apply initial_unique ((halfStrip_convex R (-T) T).inter (globalStrip_convex B))
    ⟨hXend,hcentral⟩ ⟨e.real_mem hx,globalStrip_real g.Bpos x⟩
    (((e.raySystem d hx hy).A_continuous (mem_univ q)).mono inter_subset_left)
    (fun w hw => e.rayExtension_deriv d hx hy hw.1) ?_ hXstate
  intro w hw
  change HasDerivAt (g.state c ζ) (farA k n c q w (g.state c ζ w)) w
  rw [e.coeff_central c q g.Bpos g.reg hw.1 hw.2,← hq]
  exact g.state_spatial_deriv c ζ hw.2

end EndGeometry
end M15.Normalized.ComplexGeometry
