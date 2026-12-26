import M15_V590L_GreenKernel

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology MeasureTheory intervalIntegral
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.CentralODE M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def lowerInt (q : ℂ) (l : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in l..x, d.leftProper q t*f t

def upperInt (q : ℂ) (u : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in x..u, d.rightProper q t*f t

def response (q : ℂ) (l u : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(d.rightProper q x*d.lowerInt q l f x+d.leftProper q x*d.upperInt q u f x)/d.W q

def responseMom (q : ℂ) (l u : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(d.rightMom q x*d.lowerInt q l f x+d.leftMom q x*d.upperInt q u f x)/d.W q

theorem lowerInt_deriv {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f) (l x : ℝ) :
    HasDerivAt (d.lowerInt q l f) (d.leftProper q x*f x) x := by
  have hc := (d.leftProper_solves hq).1.continuous.mul hf
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem upperInt_deriv {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f) (u x : ℝ) :
    HasDerivAt (d.upperInt q u f) (-(d.rightProper q x*f x)) x := by
  have hc := (d.rightProper_solves hq).1.continuous.mul hf
  exact integral_hasDerivAt_left (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem leftMom_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.leftMom q) (d.coeff q x*d.leftProper q x) x := by
  have he : deriv (d.leftProper q) = d.leftMom q := funext fun t => (d.leftProper_deriv hq t).deriv
  have h := (d.leftProper_solves hq).2 x
  rwa [he] at h

theorem response_deriv {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f) (l u x : ℝ) :
    HasDerivAt (d.response q l u f) (d.responseMom q l u f x) x := by
  have hr := (d.rightProper_deriv hq x).mul (d.lowerInt_deriv hq hf l x)
  have hl := (d.leftProper_deriv hq x).mul (d.upperInt_deriv hq hf u x)
  convert ((hr.add hl).neg.div_const (d.W q)) using 1
  unfold responseMom
  ring

theorem responseMom_deriv {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (l u x : ℝ) :
    HasDerivAt (d.responseMom q l u f) (d.coeff q x*d.response q l u f x-f x) x := by
  have hr := (d.rightMom_deriv hq x).mul (d.lowerInt_deriv hq hf l x)
  have hl := (d.leftMom_deriv hq x).mul (d.upperInt_deriv hq hf u x)
  convert ((hr.add hl).neg.div_const (d.W q)) using 1
  have hW := d.W_proper hq x
  rw [realWronskian,(d.rightProper_deriv hq x).deriv,(d.leftProper_deriv hq x).deriv] at hW
  unfold response
  field_simp [hn]
  linear_combination f x*hW

theorem response_inhomogeneous {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (l u x : ℝ) :
    -deriv (deriv (d.response q l u f)) x+d.coeff q x*d.response q l u f x = f x := by
  have he : deriv (d.response q l u f) = d.responseMom q l u f :=
    funext fun x => (d.response_deriv hq hf l u x).deriv
  rw [he,(d.responseMom_deriv hq hn hf l u x).deriv]
  ring

theorem response_kernel_integral {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    d.response q l u f x = ∫ t in l..u, d.green x t q*f t := by
  have hcontL : Continuous (fun t => d.leftProper q t*f t) := (d.leftProper_solves hq).1.continuous.mul hf
  have hcontR : Continuous (fun t => d.rightProper q t*f t) := (d.rightProper_solves hq).1.continuous.mul hf
  have hc : Continuous (fun t => d.green x t q*f t) := by
    have hh : (fun t => d.green x t q) = fun t => d.green t x q := funext fun t => d.green_symm x t q
    rw [show (fun t => d.green x t q*f t) = (fun t => d.green x t q)*f from rfl,hh]
    exact (d.green_continuous hq x).mul hf
  have h1 : (∫ t in l..x, d.green x t q*f t) =
      (-d.rightProper q x/d.W q)*d.lowerInt q l f x := by
    rw [lowerInt,← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t ht
    have htx : t ≤ x := by rw [uIcc_of_le hl] at ht; exact ht.2
    dsimp only
    rw [d.green_right htx]
    ring
  have h2 : (∫ t in x..u, d.green x t q*f t) =
      (-d.leftProper q x/d.W q)*d.upperInt q u f x := by
    rw [upperInt,← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t ht
    have hxt : x ≤ t := by rw [uIcc_of_le hu] at ht; exact ht.1
    dsimp only
    rw [d.green_left hxt]
    ring
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable l x) (hc.intervalIntegrable x u),h1,h2,response]
  ring

end M15.Normalized.ComplexGeometry.CentralData
