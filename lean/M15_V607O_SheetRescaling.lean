import M15_V607O_EntireResummation

/-! Exact fixed-domain Volterra recursion for every translated ray.
Unlike the principal recursion, the phase and the Jacobian are retained
as part of the actual coefficient functions. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def sheetScaledPoint (g : Generator) (x s : ℝ) : ℝ := rayScaledPoint g x (fixedScale s)

def sheetScaledCoordinate {k : ℝ} (hk : 0<k) (n : ℕ) (y x s : ℝ) : ℂ :=
  let g := scaledGenerator k hk.le n
  continuedDistance k hk.le n (sheetScaledPoint g x s) y/(g.distance x:ℂ)

def sheetScaledJacobian {k : ℝ} (hk : 0<k) (n : ℕ) (y x s : ℝ) : ℂ :=
  let g := scaledGenerator k hk.le n
  let t := sheetScaledPoint g x s
  Jplus k n (shifted y t)/(g.D t:ℂ)

def sheetScaledPotential {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y x s : ℝ) : ℂ :=
  let g := scaledGenerator k hk.le n
  let t := sheetScaledPoint g x s
  (g.distance t:ℂ)^4*(P k n c (shifted y t)*sheetScaledJacobian hk n y x s)

def sheetScaledPhase {k : ℝ} (hk : 0<k) (n : ℕ) (y x s v : ℝ) : ℂ :=
  if s<v then Complex.exp (-2*(sheetScaledCoordinate hk n y x v-sheetScaledCoordinate hk n y x s)) else 0

def sheetScaledKernel {k : ℝ} (hk : 0<k) (n : ℕ) (y x s v : ℝ) : ℂ :=
  sheetScaledPhase hk n y x s v*((fixedScale s:ℂ)/(fixedScale v:ℂ))^3

def sheetScaledWeight {k : ℝ} (hk : 0<k) (n : ℕ) (y x v : ℝ) : ℂ :=
  fixedWeight v*sheetScaledJacobian hk n y x v

def sheetScaledSource {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y x s : ℝ) : ℂ :=
  (fixedScale s:ℂ)^3*applyKernel (volume.restrict (Ioi (1:ℝ)))
    (sheetScaledPhase hk n y x) fixedDensity (sheetScaledPotential hk n c y x) s

def sheetRadialCoefficient {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y x : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  radialCoefficient (volume.restrict (Ioi (1:ℝ))) (sheetScaledKernel hk n y x)
    (sheetScaledWeight hk n y x) (sheetScaledSource hk n c y x) j s

theorem sheetScaledPoint_ge (g : Generator) {x : ℝ} (hx : 0≤x) (s : ℝ) :
    x≤sheetScaledPoint g x s := rayScaledPoint_ge g hx (le_max_left _ _)

theorem sheetScaledPoint_atTop (g : Generator) (s : ℝ) :
    Tendsto (fun x => sheetScaledPoint g x s) atTop atTop :=
  rayScaledPoint_atTop g (le_max_left _ _)

theorem sheetScaledPoint_coordinate (g : Generator) {x t : ℝ} (hx : 0<x) (ht : x≤t) :
    sheetScaledPoint g x (scaledCoordinate g x t)=t := by
  unfold sheetScaledPoint
  rw [fixedScale_eq (scaledCoordinate_ge_one g hx ht),scaledPoint_coordinate g hx]

theorem sheetScaledPoint_distance (g : Generator) (x s : ℝ) :
    g.distance (sheetScaledPoint g x s)=g.distance x*fixedScale s :=
  g.distance_U _

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
variable (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))

theorem sheetRescaledPhase_eq (hx : 0<x) (hd : d.R≤x) {t u : ℝ} (ht : x≤t) (hu : x≤u) :
    d.causalPhase t u=sheetScaledPhase hk n y x
      (scaledCoordinate (scaledGenerator k hk.le n) x t) (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have he := (scaledCoordinate_strictMono g hx).lt_iff_lt (a:=t) (b:=u)
  by_cases h : t<u
  · rw [causalPhase,if_pos h,sheetScaledPhase,if_pos (he.mpr h),riccatiPhase,
      d.coordinate_exact (hd.trans ht),d.coordinate_exact (hd.trans hu)]
    congr 1
    unfold sheetScaledCoordinate
    dsimp only
    rw [sheetScaledPoint_coordinate g hx ht,sheetScaledPoint_coordinate g hx hu]
    rw [mul_assoc (2:ℂ) I,← mul_div_assoc I I,I_mul_I]
    ring
  · rw [causalPhase,if_neg h,sheetScaledPhase,if_neg (fun hh => h (he.mp hh))]

theorem sheetRescaledKernel_eq (hx : 0<x) (hd : d.R≤x) {t u : ℝ} (ht : x≤t) (hu : x≤u) :
    d.riccatiKernel (rayScale (scaledGenerator k hk.le n) x) t u =
      sheetScaledKernel hk n y x (scaledCoordinate (scaledGenerator k hk.le n) x t)
        (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have hp : 0<g.distance x := hx.trans_le (g.distance_ge hx.le)
  rw [riccatiKernel,sheetScaledKernel,d.sheetRescaledPhase_eq hx hd ht hu,rayScale_eq _ ht,rayScale_eq _ hu,
    fixedScale_eq (scaledCoordinate_ge_one g hx ht),fixedScale_eq (scaledCoordinate_ge_one g hx hu)]
  congr 1
  apply congrArg (fun z : ℂ => z^3)
  unfold scaledCoordinate
  push_cast
  have hxne : (g.distance x:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hune : (g.distance u:ℂ)≠0 := by exact_mod_cast (hp.trans_le (g.distance_strictMono.monotone hu)).ne'
  change (g.distance t:ℂ)/(g.distance u:ℂ)=((g.distance t:ℂ)/(g.distance x:ℂ))/((g.distance u:ℂ)/(g.distance x:ℂ))
  field_simp [hxne,hune]

theorem sheetRescaledWeight_eq (hx : 0<x) (hd : d.R≤x) {u : ℝ} (hu : x≤u) :
    d.radialWeight x u = ((scaledGenerator k hk.le n).D u/(scaledGenerator k hk.le n).distance x:ℝ) •
      sheetScaledWeight hk n y x (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have hp : 0<g.distance x := hx.trans_le (g.distance_ge hx.le)
  unfold radialWeight riccatiWeight sheetScaledWeight sheetScaledJacobian
  dsimp only
  rw [sheetScaledPoint_coordinate g hx hu,rayScale_eq _ hu,fixedWeight,
    fixedScale_eq (scaledCoordinate_ge_one g hx hu),Complex.real_smul]
  unfold jac rayJac
  rw [max_eq_right (hd.trans hu)]
  unfold scaledCoordinate
  push_cast
  have hxne : (g.distance x:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hune : (g.distance u:ℂ)≠0 := by exact_mod_cast (hp.trans_le (g.distance_strictMono.monotone hu)).ne'
  have hD : (g.D u:ℂ)≠0 := by exact_mod_cast (g.D_pos u).ne'
  change (g.distance x:ℂ)^2*(-Jplus k n (shifted y u)/(g.distance u:ℂ)^3)=
    ((g.D u:ℂ)/(g.distance x:ℂ))*(-1/((g.distance u:ℂ)/(g.distance x:ℂ))^3*
      (Jplus k n (shifted y u)/(g.D u:ℂ)))
  field_simp [hxne,hune,hD] <;> first | exact hk | ring

theorem sheetRescaledSource_eq (hx : 0<x) (hd : d.R≤x) {t : ℝ} (ht : x≤t) :
    d.riccatiBase x (rayScale (scaledGenerator k hk.le n) x) t =
      sheetScaledSource hk n c y x (scaledCoordinate (scaledGenerator k hk.le n) x t) := by
  let g := scaledGenerator k hk.le n
  unfold riccatiBase sheetScaledSource applyKernel
  dsimp only
  rw [← integral_const_mul,← integral_const_mul,scaledIntegral_change g hx]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hu' : x≤u := (show x<u from hu).le
  rw [d.sheetRescaledPhase_eq hx hd ht hu',d.weight_exact (hd.trans hu'),mul_one,rayScale_eq _ ht,
    fixedScale_eq (scaledCoordinate_ge_one g hx ht),Complex.real_smul]
  unfold fixedDensity sheetScaledPotential sheetScaledJacobian
  dsimp only
  rw [fixedScale_eq (scaledCoordinate_ge_one g hx hu'),sheetScaledPoint_coordinate g hx hu']
  let phase := sheetScaledPhase hk n y x (scaledCoordinate g x t) (scaledCoordinate g x u)
  change (g.distance t:ℂ)^3*(phase*(P k n c (shifted y u)*Jplus k n (shifted y u))) =
    ((g.D u/g.distance x:ℝ):ℂ)*(((g.distance t/g.distance x:ℝ):ℂ)^3*
      (phase*((1/((g.distance u/g.distance x:ℝ):ℂ)^4)*((g.distance u:ℂ)^4*
      (P k n c (shifted y u)*(Jplus k n (shifted y u)/(g.D u:ℂ)))))))
  push_cast
  have hxne : (g.distance x:ℂ)≠0 := by exact_mod_cast (hx.trans_le (g.distance_ge hx.le)).ne'
  have hune : (g.distance u:ℂ)≠0 := by exact_mod_cast ((hx.trans_le hu').trans_le (g.distance_ge (hx.le.trans hu'))).ne'
  have hD : (g.D u:ℂ)≠0 := by exact_mod_cast (g.D_pos u).ne'
  field_simp [hxne,hune,hD] <;> first | exact hk | ring

theorem sheetRescaledRadial_eq (hx : 0<x) (hd : d.R≤x) (j : ℕ) :
    ∀ t≥x, d.radialProfileCoefficient x j t =
      sheetRadialCoefficient hk n c y x j (scaledCoordinate (scaledGenerator k hk.le n) x t) := by
  let g := scaledGenerator k hk.le n
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro t ht
    cases j with
    | zero =>
      rw [d.radialProfileCoefficient_zero,sheetRadialCoefficient,radialCoefficient_zero]
      exact d.sheetRescaledSource_eq hx hd ht
    | succ j =>
      rw [d.radialProfileCoefficient_succ,sheetRadialCoefficient,radialCoefficient_succ]
      unfold applyKernel
      rw [scaledIntegral_change g hx]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      have hu' : x≤u := (show x<u from hu).le
      rw [d.sheetRescaledKernel_eq hx hd ht hu',d.sheetRescaledWeight_eq hx hd hu',Complex.real_smul,Complex.real_smul]
      have he : (∑ ij ∈ Finset.antidiagonal j,
        d.radialProfileCoefficient x ij.1 u*d.radialProfileCoefficient x ij.2 u)=
        ∑ ij ∈ Finset.antidiagonal j,sheetRadialCoefficient hk n c y x ij.1 (scaledCoordinate g x u)*
          sheetRadialCoefficient hk n c y x ij.2 (scaledCoordinate g x u) := by
        apply Finset.sum_congr rfl
        intro ij hij
        have h := Finset.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega) u hu',ih ij.2 (by omega) u hu']
      rw [he]
      let Q := ∑ ij ∈ Finset.antidiagonal j,sheetRadialCoefficient hk n c y x ij.1 (scaledCoordinate g x u)*
        sheetRadialCoefficient hk n c y x ij.2 (scaledCoordinate g x u)
      let K := sheetScaledKernel hk n y x (scaledCoordinate g x t) (scaledCoordinate g x u)
      let w := sheetScaledWeight hk n y x (scaledCoordinate g x u)
      let a : ℂ := ((g.D u/g.distance x:ℝ):ℂ)
      change K*((a*w)*Q)=a*(K*(w*Q))
      ring

theorem sheetRescaledRadial_center (hx : 0<x) (hd : d.R≤x) (j : ℕ) :
    d.radialProfileCoefficient x j x=sheetRadialCoefficient hk n c y x j 1 := by
  rw [d.sheetRescaledRadial_eq hx hd j x le_rfl,scaledCoordinate_eq_one _ hx]

end RayData
end M15.Normalized.ComplexGeometry
