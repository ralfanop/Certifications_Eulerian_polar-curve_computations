import Manuscript13.EllisFredholmApplication20261204

/-! Quantitative a posteriori spectral-section error for the actual
positive Ellis trace-class determinant, using the certified spectral
trace and ordinary logarithm inequalities. No abstract Fredholm
continuity theorem is reproved. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Manuscript13.EllisSpectralError20261216
noncomputable section
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129 (Op tail_mass spectralSection tailData)
open Manuscript13.EllisCFCTrace20261129
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisBirman20261124 (spectralDet)
open Manuscript13.EllisFredholmProduct20261127 (log_summable finite_product_eq)

def sectionLog (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (1+e i)

def sectionMass (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, e i

def logTail (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' i, Real.log (1+e i))-sectionLog e n

def massTail (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' i, e i)-sectionMass e n

theorem sectionLog_nonneg (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (n : ℕ) :
    0 ≤ sectionLog e n := by
  unfold sectionLog
  exact Finset.sum_nonneg (fun i _ => Real.log_nonneg (by linarith [hn i]))

theorem sectionMass_nonneg (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (n : ℕ) :
    0 ≤ sectionMass e n := by
  unfold sectionMass
  exact Finset.sum_nonneg (fun i _ => hn i)

theorem sectionLog_le_mass (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (n : ℕ) :
    sectionLog e n ≤ sectionMass e n := by
  unfold sectionLog sectionMass
  apply Finset.sum_le_sum
  intro i hi
  have h := Real.log_le_sub_one_of_pos (show 0<1+e i by linarith [hn i])
  linarith

theorem sectionLog_succ (e : ℕ → ℝ) (n : ℕ) :
    sectionLog e (n+1) = sectionLog e n+Real.log (1+e n) := by
  simp [sectionLog,Finset.sum_range_succ]

theorem sectionMass_succ (e : ℕ → ℝ) (n : ℕ) :
    sectionMass e (n+1) = sectionMass e n+e n := by
  simp [sectionMass,Finset.sum_range_succ]

theorem sectionLog_mono (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) :
    Monotone (sectionLog e) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sectionLog_succ]
  linarith [Real.log_nonneg (show 1≤1+e n by linarith [hn n])]

theorem massTail_eq (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    massTail e n = ∑' i, if i<n then 0 else e i := by
  unfold massTail sectionMass
  let f : ℕ → ℝ := fun i => if i<n then e i else 0
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro i; by_cases h : i<n <;> simp [f,h,hn]
    · intro i; by_cases h : i<n <;> simp [f,h,hn]
  have he : (fun i => if i<n then 0 else e i) = fun i => e i-f i := by
    funext i
    by_cases h : i<n <;> simp [f,h]
  have hsum : (∑' i, f i) = ∑ i ∈ Finset.range n, e i := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [f,Finset.mem_range.mp hi]
    · intro i hi
      simp [f,show ¬i<n from fun h => hi (Finset.mem_range.mpr h)]
  rw [he,hs.tsum_sub hf,hsum]

theorem logTail_eq (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    logTail e n = ∑' i, if i<n then 0 else Real.log (1+e i) :=
  massTail_eq (fun i => Real.log (1+e i)) (fun i => Real.log_nonneg (by linarith [hn i]))
    (log_summable e hn hs) n

theorem logTail_bounds (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    0 ≤ logTail e n ∧ logTail e n ≤ massTail e n := by
  rw [logTail_eq e hn hs n,massTail_eq e hn hs n]
  have hm : Summable (fun i => if i<n then 0 else e i) := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro i; by_cases h : i<n <;> simp [h,hn]
    · intro i; by_cases h : i<n <;> simp [h,hn]
  have hp (i : ℕ) : 0 ≤ (if i<n then 0 else Real.log (1+e i)) := by
    split
    · exact le_rfl
    · exact Real.log_nonneg (by linarith [hn i])
  have hb (i : ℕ) : (if i<n then 0 else Real.log (1+e i)) ≤ (if i<n then 0 else e i) := by
    by_cases h : i<n
    · simp [h]
    · simp only [h,if_false]
      linarith [Real.log_le_sub_one_of_pos (show 0<1+e i by linarith [hn i])]
  exact ⟨tsum_nonneg hp,(Summable.of_nonneg_of_le hp hb hm).tsum_le_tsum hb hm⟩

theorem spectralDet_factor (e : ℕ → ℝ) (n : ℕ) :
    spectralDet e = Real.exp (sectionLog e n)*Real.exp (logTail e n) := by
  unfold spectralDet logTail
  rw [← Real.exp_add]
  congr 1
  ring

theorem section_product (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (n : ℕ) :
    Real.exp (sectionLog e n) = ∏ i ∈ Finset.range n, (1+e i) :=
  finite_product_eq e hn (Finset.range n)

theorem determinant_tail_ratio (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    1 ≤ spectralDet e/Real.exp (sectionLog e n) ∧
      spectralDet e/Real.exp (sectionLog e n) ≤ Real.exp (massTail e n) := by
  rw [spectralDet_factor e n]
  have he : Real.exp (sectionLog e n)*Real.exp (logTail e n)/Real.exp (sectionLog e n) =
      Real.exp (logTail e n) := by field_simp [(Real.exp_pos _).ne'] <;> ring
  rw [he]
  obtain ⟨h0,h1⟩ := logTail_bounds e hn hs n
  exact ⟨by simpa using Real.exp_le_exp.mpr h0,Real.exp_le_exp.mpr h1⟩

theorem determinant_lower_section (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    Real.exp (sectionLog e n) ≤ spectralDet e := by
  have h := (determinant_tail_ratio e hn hs n).1
  simpa using (le_div_iff₀ (Real.exp_pos (sectionLog e n))).1 h

theorem determinant_upper_section (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    spectralDet e ≤ Real.exp (sectionLog e n)*Real.exp (massTail e n) := by
  have h := (determinant_tail_ratio e hn hs n).2
  simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos (sectionLog e n))).1 h

theorem determinant_error_bound (e : ℕ → ℝ) (hn : ∀ i, 0 ≤ e i) (hs : Summable e) (n : ℕ) :
    0 ≤ spectralDet e-Real.exp (sectionLog e n) ∧
      spectralDet e-Real.exp (sectionLog e n) ≤ Real.exp (sectionLog e n)*(Real.exp (massTail e n)-1) := by
  constructor
  · exact sub_nonneg.mpr (determinant_lower_section e hn hs n)
  · have h := determinant_upper_section e hn hs n
    linarith only [h,show Real.exp (sectionLog e n)*(Real.exp (massTail e n)-1) =
      Real.exp (sectionLog e n)*Real.exp (massTail e n)-Real.exp (sectionLog e n) by ring]

theorem spectral_mass (T : TC) (d : PositiveSpectralData T.1) :
    ‖T‖ = ∑' i, d.eig i := by
  change ProbabilisticTheory.traceNorm T.1 T.2 = _
  exact cfc_traceNorm_diagonal T.1 d T.2

theorem concrete_tail_mass (T : TC) (d : PositiveSpectralData T.1) (n : ℕ) :
    massTail d.eig n = ProbabilisticTheory.traceNorm (T.1-spectralSection T.1 d n)
      (diagonal_isTraceClass _ (tailData T.1 d n)) := by
  rw [cfc_traceNorm_diagonal _ (tailData T.1 d n)]
  exact (tail_mass T.1 d n).symm

theorem concrete_det_error (D : TC → ℂ) (hD : ClassicalFredholm D) (T : TC)
    (d : PositiveSpectralData T.1) (n : ℕ) :
    0 ≤ (D T).re-Real.exp (sectionLog d.eig n) ∧
      (D T).re-Real.exp (sectionLog d.eig n) ≤ Real.exp (sectionLog d.eig n)*
      (Real.exp (massTail d.eig n)-1) := by
  rw [hD.spectral T d,Complex.ofReal_re,positiveFredholmDet_eq T.1 ⟨d⟩ d]
  exact determinant_error_bound d.eig d.nonneg d.summable n

theorem ellis_mass_tail (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (d : PositiveSpectralData (birmanSchwinger a k ha hk)) (n : ℕ) :
    massTail d.eig n = Real.pi/(4*a*k)-sectionMass d.eig n := by
  unfold massTail
  have h := weighted_cfc_traceNorm a k ha hk
  rw [cfc_traceNorm_diagonal _ d] at h
  rw [h]

theorem ellis_certified_bracket (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (d : PositiveSpectralData (birmanSchwinger a k ha hk)) (n : ℕ) :
    Real.exp (sectionLog d.eig n) ≤ positiveFredholmDet _ (weighted_spectral_data a k ha hk) ∧
      positiveFredholmDet _ (weighted_spectral_data a k ha hk) ≤
        Real.exp (sectionLog d.eig n)*Real.exp (Real.pi/(4*a*k)-sectionMass d.eig n) := by
  rw [positiveFredholmDet_eq _ _ d,← ellis_mass_tail a k ha hk d n]
  exact ⟨determinant_lower_section d.eig d.nonneg d.summable n,
    determinant_upper_section d.eig d.nonneg d.summable n⟩

theorem ellis_section_mass_le (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (d : PositiveSpectralData (birmanSchwinger a k ha hk)) (n : ℕ) :
    sectionMass d.eig n ≤ Real.pi/(4*a*k) := by
  have h : 0 ≤ massTail d.eig n := (logTail_bounds d.eig d.nonneg d.summable n).1.trans
    (logTail_bounds d.eig d.nonneg d.summable n).2
  rw [ellis_mass_tail a k ha hk d n] at h
  linarith

end
end Manuscript13.EllisSpectralError20261216
#print axioms Manuscript13.EllisSpectralError20261216.sectionLog
#print axioms Manuscript13.EllisSpectralError20261216.sectionMass
#print axioms Manuscript13.EllisSpectralError20261216.logTail
#print axioms Manuscript13.EllisSpectralError20261216.massTail
#print axioms Manuscript13.EllisSpectralError20261216.sectionLog_nonneg
#print axioms Manuscript13.EllisSpectralError20261216.sectionMass_nonneg
#print axioms Manuscript13.EllisSpectralError20261216.sectionLog_le_mass
#print axioms Manuscript13.EllisSpectralError20261216.sectionLog_succ
#print axioms Manuscript13.EllisSpectralError20261216.sectionMass_succ
#print axioms Manuscript13.EllisSpectralError20261216.sectionLog_mono
#print axioms Manuscript13.EllisSpectralError20261216.massTail_eq
#print axioms Manuscript13.EllisSpectralError20261216.logTail_eq
#print axioms Manuscript13.EllisSpectralError20261216.logTail_bounds
#print axioms Manuscript13.EllisSpectralError20261216.spectralDet_factor
#print axioms Manuscript13.EllisSpectralError20261216.section_product
#print axioms Manuscript13.EllisSpectralError20261216.determinant_tail_ratio
#print axioms Manuscript13.EllisSpectralError20261216.determinant_lower_section
#print axioms Manuscript13.EllisSpectralError20261216.determinant_upper_section
#print axioms Manuscript13.EllisSpectralError20261216.determinant_error_bound
#print axioms Manuscript13.EllisSpectralError20261216.spectral_mass
#print axioms Manuscript13.EllisSpectralError20261216.concrete_tail_mass
#print axioms Manuscript13.EllisSpectralError20261216.concrete_det_error
#print axioms Manuscript13.EllisSpectralError20261216.ellis_mass_tail
#print axioms Manuscript13.EllisSpectralError20261216.ellis_certified_bracket
#print axioms Manuscript13.EllisSpectralError20261216.ellis_section_mass_le
