import Manuscript13.EllisSpectralError20261216
import Manuscript13.EllisFredholmLogBounds20261217
/-! Coupling-uniform finite determinant enclosures with the actual Ellis trace mass. -/
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Manuscript13.EllisCoupledTailBounds20261217
noncomputable section
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisCoupledFredholm20261216
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisFredholmLogBounds20261217
open Manuscript13.EllisSpectralError20261216
open Manuscript13.EllisBirman20261124 (spectralDet)

def eigenMass (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : ℝ :=
  sectionMass (ellisData a k ha hk).eig n
def residualMass (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : ℝ :=
  ellisMass a k-eigenMass a k ha hk n
def finiteLog (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : ℝ :=
  sectionLog (fun i => c*(ellisData a k ha hk).eig i) n
def finiteDet (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : ℝ :=
  Real.exp (finiteLog a k c ha hk n)
def logResidual (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : ℝ :=
  ellisLog a k c ha hk-finiteLog a k c ha hk n

theorem eigenMass_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) : eigenMass a k ha hk 0=0 := by
  simp [eigenMass,sectionMass]
theorem residualMass_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    residualMass a k ha hk 0=ellisMass a k := by simp [residualMass,eigenMass_zero]
theorem residualMass_identity (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    residualMass a k ha hk n=massTail (ellisData a k ha hk).eig n := by
  unfold residualMass eigenMass massTail ellisMass
  rw [ellisData_mass a k ha hk]
theorem residualMass_nonneg (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    0≤residualMass a k ha hk n := by
  rw [residualMass_identity,massTail_eq _ (ellisData a k ha hk).nonneg (ellisData a k ha hk).summable]
  exact tsum_nonneg (fun i => by split <;> simp [(ellisData a k ha hk).nonneg])
theorem eigenMass_succ (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    eigenMass a k ha hk (n+1)=eigenMass a k ha hk n+(ellisData a k ha hk).eig n :=
  sectionMass_succ _ n
theorem residualMass_succ (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    residualMass a k ha hk (n+1)=residualMass a k ha hk n-(ellisData a k ha hk).eig n := by
  unfold residualMass
  rw [eigenMass_succ]
  ring
theorem residualMass_antitone (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Antitone (residualMass a k ha hk) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [residualMass_succ]
  linarith [(ellisData a k ha hk).nonneg n]
theorem finiteLog_succ (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    finiteLog a k c ha hk (n+1)=finiteLog a k c ha hk n+
      Real.log (1+c*(ellisData a k ha hk).eig n) := sectionLog_succ _ n
theorem finiteDet_product (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    finiteDet a k c ha hk n=∏ i ∈ Finset.range n, (1+c*(ellisData a k ha hk).eig i) :=
  section_product _ (fun i => mul_nonneg hc ((ellisData a k ha hk).nonneg i)) n
theorem finiteDet_succ (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    finiteDet a k c ha hk (n+1)=finiteDet a k c ha hk n*(1+c*(ellisData a k ha hk).eig n) := by
  rw [finiteDet_product a k c ha hk hc,finiteDet_product a k c ha hk hc,Finset.prod_range_succ]
theorem finiteDet_pos (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    0<finiteDet a k c ha hk n := Real.exp_pos _
theorem finiteDet_mono (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Monotone (finiteDet a k c ha hk) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [finiteDet_succ a k c ha hk hc]
  have h := mul_nonneg (finiteDet_pos a k c ha hk n).le (mul_nonneg hc ((ellisData a k ha hk).nonneg n))
  nlinarith only [h]
theorem scaled_massTail (a k c : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    massTail (fun i=>c*(ellisData a k ha hk).eig i) n=c*residualMass a k ha hk n := by
  unfold massTail residualMass eigenMass ellisMass sectionMass
  rw [tsum_mul_left,ellisData_mass a k ha hk,← Finset.mul_sum]
  ring
theorem logResidual_bounds (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    0≤logResidual a k c ha hk n ∧ logResidual a k c ha hk n≤c*residualMass a k ha hk n := by
  have h := logTail_bounds (fun i=>c*(ellisData a k ha hk).eig i)
    (fun i=>mul_nonneg hc ((ellisData a k ha hk).nonneg i)) (scaled_eigen_summable a k c ha hk) n
  rw [scaled_massTail a k c ha hk n] at h
  exact h
theorem logResidual_uniform (a k c C : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (hC : c≤C) (n : ℕ) :
    logResidual a k c ha hk n≤C*residualMass a k ha hk n :=
  (logResidual_bounds a k c ha hk hc n).2.trans
    (mul_le_mul_of_nonneg_right hC (residualMass_nonneg a k ha hk n))
theorem determinant_factor (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    (D (coupledEllis a k c ha hk hc)).re=finiteDet a k c ha hk n*Real.exp (logResidual a k c ha hk n) := by
  rw [det_exp_log D hD a k c ha hk hc,Complex.ofReal_re]
  unfold finiteDet logResidual
  rw [← Real.exp_add,show finiteLog a k c ha hk n+(ellisLog a k c ha hk-finiteLog a k c ha hk n)=ellisLog a k c ha hk by ring]
theorem determinant_enclosure (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    finiteDet a k c ha hk n≤(D (coupledEllis a k c ha hk hc)).re ∧
    (D (coupledEllis a k c ha hk hc)).re≤finiteDet a k c ha hk n*Real.exp (c*residualMass a k ha hk n) := by
  rw [determinant_factor D hD a k c ha hk hc n]
  have h := logResidual_bounds a k c ha hk hc n
  constructor
  · have he := Real.exp_le_exp.mpr h.1
    rw [Real.exp_zero] at he
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (finiteDet_pos a k c ha hk n).le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.2) (finiteDet_pos a k c ha hk n).le
theorem determinant_relative_enclosure (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    1≤(D (coupledEllis a k c ha hk hc)).re/finiteDet a k c ha hk n ∧
      (D (coupledEllis a k c ha hk hc)).re/finiteDet a k c ha hk n≤Real.exp (c*residualMass a k ha hk n) := by
  have h := determinant_enclosure D hD a k c ha hk hc n
  have hp := finiteDet_pos a k c ha hk n
  exact ⟨(le_div_iff₀ hp).2 (by simpa using h.1),(div_le_iff₀ hp).2 (by simpa only [mul_comm] using h.2)⟩
theorem determinant_absolute_enclosure (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    (D (coupledEllis a k c ha hk hc)).re-finiteDet a k c ha hk n≤
      finiteDet a k c ha hk n*(Real.exp (c*residualMass a k ha hk n)-1) := by
  have h := (determinant_enclosure D hD a k c ha hk hc n).2
  linarith only [h]
theorem finiteDet_zero_coupling (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    finiteDet a k 0 ha hk n=1 := by
  rw [finiteDet_product a k 0 ha hk le_rfl]
  simp
end
end Manuscript13.EllisCoupledTailBounds20261217
#print axioms Manuscript13.EllisCoupledTailBounds20261217.eigenMass
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteLog
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet
#print axioms Manuscript13.EllisCoupledTailBounds20261217.logResidual
#print axioms Manuscript13.EllisCoupledTailBounds20261217.eigenMass_zero
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass_zero
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass_identity
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass_nonneg
#print axioms Manuscript13.EllisCoupledTailBounds20261217.eigenMass_succ
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass_succ
#print axioms Manuscript13.EllisCoupledTailBounds20261217.residualMass_antitone
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteLog_succ
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet_product
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet_succ
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet_pos
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet_mono
#print axioms Manuscript13.EllisCoupledTailBounds20261217.scaled_massTail
#print axioms Manuscript13.EllisCoupledTailBounds20261217.logResidual_bounds
#print axioms Manuscript13.EllisCoupledTailBounds20261217.logResidual_uniform
#print axioms Manuscript13.EllisCoupledTailBounds20261217.determinant_factor
#print axioms Manuscript13.EllisCoupledTailBounds20261217.determinant_enclosure
#print axioms Manuscript13.EllisCoupledTailBounds20261217.determinant_relative_enclosure
#print axioms Manuscript13.EllisCoupledTailBounds20261217.determinant_absolute_enclosure
#print axioms Manuscript13.EllisCoupledTailBounds20261217.finiteDet_zero_coupling
