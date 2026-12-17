import Manuscript13.CrossThroatAGM20261129
import Manuscript13.CrossThroatElliptic20261125

/-! Certified a posteriori AGM brackets for the actual cross-throat
overlap. The convergence, ordering and strict inequalities of the
classical AGM sequences are imported directly from Mathlib. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace Manuscript13.EulerianAGMEnclosures20261216
noncomputable section
open Manuscript13.CrossThroatAGM20261129
open Manuscript13.CrossThroatElliptic20261125

def throatMass (c : ℝ≥0) : ℝ := (c : ℝ)*period 1 c

def lowerMass (c : ℝ≥0) (n : ℕ) : ℝ :=
  (c : ℝ)*Real.pi/(2*((NNReal.agmSequences 1 c n).2 : ℝ))

def upperMass (c : ℝ≥0) (n : ℕ) : ℝ :=
  (c : ℝ)*Real.pi/(2*((NNReal.agmSequences 1 c n).1 : ℝ))

theorem throatMass_actual (a : ℝ) (c : ℝ≥0) (ha : 0 < a) (hc : 0 < c) :
    (1/a)*(∫ u in Ioi (0:ℝ), weight a c u) = throatMass c := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  rw [overlap_scale a c ha hc']
  unfold throatMass period
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  rw [scaledWeight_formula c x hc']
  unfold periodIntegrand
  ring

theorem throatMass_AGM (c : ℝ≥0) (hc : 0 < c) :
    throatMass c = (c : ℝ)*Real.pi/(2*(NNReal.agm 1 c : ℝ)) := by
  unfold throatMass
  rw [show period 1 (c:ℝ)=Real.pi/(2*(NNReal.agm 1 c:ℝ)) from
    period_agm_exact (1:ℝ≥0) c (by norm_num) hc]
  ring

theorem lowerMass_positive (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    0 < lowerMass c n := by
  unfold lowerMass
  have h := (agm_iter_positive 1 c (by norm_num) hc n).2
  have h' : 0 < ((NNReal.agmSequences 1 c n).2:ℝ) := by exact_mod_cast h
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  positivity

theorem upperMass_positive (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    0 < upperMass c n := by
  unfold upperMass
  have h := (agm_iter_positive 1 c (by norm_num) hc n).1
  have h' : 0 < ((NNReal.agmSequences 1 c n).1:ℝ) := by exact_mod_cast h
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  positivity

theorem lowerMass_le (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    lowerMass c n ≤ throatMass c := by
  rw [throatMass_AGM c hc]
  unfold lowerMass
  apply div_le_div_of_nonneg_left (by positivity)
  · have h := NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
    have h' : 0 < (NNReal.agm 1 c:ℝ) := by exact_mod_cast h
    positivity
  · have h : (NNReal.agm 1 c:ℝ) ≤ ((NNReal.agmSequences 1 c n).2:ℝ) := by
      exact_mod_cast NNReal.agm_le_agmSequences_snd (x := 1) (y := c) n
    linarith

theorem upperMass_ge (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    throatMass c ≤ upperMass c n := by
  rw [throatMass_AGM c hc]
  unfold upperMass
  apply div_le_div_of_nonneg_left (by positivity)
  · have h := (agm_iter_positive 1 c (by norm_num) hc n).1
    have h' : 0 < ((NNReal.agmSequences 1 c n).1:ℝ) := by exact_mod_cast h
    positivity
  · have h : ((NNReal.agmSequences 1 c n).1:ℝ) ≤ (NNReal.agm 1 c:ℝ) := by
      exact_mod_cast NNReal.agmSequences_fst_le_agm (x := 1) (y := c) n
    linarith

theorem lowerMass_mono (c : ℝ≥0) (hc : 0 < c) :
    Monotone (lowerMass c) := by
  intro n m hnm
  unfold lowerMass
  apply div_le_div_of_nonneg_left (by positivity)
  · have h := (agm_iter_positive 1 c (by norm_num) hc m).2
    have h' : 0 < ((NNReal.agmSequences 1 c m).2:ℝ) := by exact_mod_cast h
    positivity
  · have h : ((NNReal.agmSequences 1 c m).2:ℝ) ≤ ((NNReal.agmSequences 1 c n).2:ℝ) := by
      exact_mod_cast NNReal.agmSequences_snd_antitone (x := 1) (y := c) hnm
    linarith

theorem upperMass_antitone (c : ℝ≥0) (hc : 0 < c) :
    Antitone (upperMass c) := by
  intro n m hnm
  unfold upperMass
  apply div_le_div_of_nonneg_left (by positivity)
  · have h := (agm_iter_positive 1 c (by norm_num) hc n).1
    have h' : 0 < ((NNReal.agmSequences 1 c n).1:ℝ) := by exact_mod_cast h
    positivity
  · have h : ((NNReal.agmSequences 1 c n).1:ℝ) ≤ ((NNReal.agmSequences 1 c m).1:ℝ) := by
      exact_mod_cast NNReal.agmSequences_fst_monotone (x := 1) (y := c) hnm
    linarith

theorem mass_interval_nested (c : ℝ≥0) (hc : 0 < c) (n m : ℕ) (h : n ≤ m) :
    Icc (lowerMass c m) (upperMass c m) ⊆ Icc (lowerMass c n) (upperMass c n) := by
  intro x hx
  exact ⟨(lowerMass_mono c hc h).trans hx.1,hx.2.trans (upperMass_antitone c hc h)⟩

theorem mass_interval_contains (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    throatMass c ∈ Icc (lowerMass c n) (upperMass c n) :=
  ⟨lowerMass_le c hc n,upperMass_ge c hc n⟩

theorem lowerMass_limit (c : ℝ≥0) (hc : 0 < c) :
    Tendsto (lowerMass c) atTop (𝓝 (throatMass c)) := by
  rw [throatMass_AGM c hc]
  have hm : 0 < (NNReal.agm 1 c:ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  have ht : Tendsto (fun n => ((NNReal.agmSequences 1 c n).2:ℝ)) atTop (𝓝 (NNReal.agm 1 c:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp NNReal.tendsto_agmSequences_snd_agm
  exact tendsto_const_nhds.div (tendsto_const_nhds.mul ht) (by positivity)

theorem upperMass_limit (c : ℝ≥0) (hc : 0 < c) :
    Tendsto (upperMass c) atTop (𝓝 (throatMass c)) := by
  rw [throatMass_AGM c hc]
  have hm : 0 < (NNReal.agm 1 c:ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  have ht : Tendsto (fun n => ((NNReal.agmSequences 1 c n).1:ℝ)) atTop (𝓝 (NNReal.agm 1 c:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp NNReal.tendsto_agmSequences_fst_agm
  exact tendsto_const_nhds.div (tendsto_const_nhds.mul ht) (by positivity)

def enclosureWidth (c : ℝ≥0) (n : ℕ) : ℝ := upperMass c n-lowerMass c n

theorem enclosureWidth_nonneg (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    0 ≤ enclosureWidth c n :=
  sub_nonneg.mpr ((lowerMass_le c hc n).trans (upperMass_ge c hc n))

theorem enclosureWidth_antitone (c : ℝ≥0) (hc : 0 < c) :
    Antitone (enclosureWidth c) := by
  intro n m h
  unfold enclosureWidth
  linarith [lowerMass_mono c hc h,upperMass_antitone c hc h]

theorem enclosureWidth_limit (c : ℝ≥0) (hc : 0 < c) :
    Tendsto (enclosureWidth c) atTop (𝓝 0) := by
  change Tendsto (fun n => upperMass c n-lowerMass c n) atTop (𝓝 0)
  simpa only [sub_self] using (upperMass_limit c hc).sub (lowerMass_limit c hc)

theorem enclosureWidth_exact (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    enclosureWidth c n = (c : ℝ)*Real.pi*
      (((NNReal.agmSequences 1 c n).2:ℝ)-((NNReal.agmSequences 1 c n).1:ℝ))/
      (2*((NNReal.agmSequences 1 c n).1:ℝ)*((NNReal.agmSequences 1 c n).2:ℝ)) := by
  obtain ⟨hg,ha⟩ := agm_iter_positive 1 c (by norm_num) hc n
  have hg' : ((NNReal.agmSequences 1 c n).1:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have ha' : ((NNReal.agmSequences 1 c n).2:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold enclosureWidth upperMass lowerMass
  field_simp [hg',ha'] <;> ring

def massMidpoint (c : ℝ≥0) (n : ℕ) : ℝ := (upperMass c n+lowerMass c n)/2

theorem massMidpoint_error (c : ℝ≥0) (hc : 0 < c) (n : ℕ) :
    |massMidpoint c n-throatMass c| ≤ enclosureWidth c n/2 := by
  rw [abs_le]
  unfold massMidpoint enclosureWidth
  constructor <;> linarith [lowerMass_le c hc n,upperMass_ge c hc n]

theorem massMidpoint_limit (c : ℝ≥0) (hc : 0 < c) :
    Tendsto (massMidpoint c) atTop (𝓝 (throatMass c)) := by
  have h := ((upperMass_limit c hc).add (lowerMass_limit c hc)).div_const 2
  change Tendsto (fun n => (upperMass c n+lowerMass c n)/2) atTop (𝓝 (throatMass c))
  have he : (throatMass c+throatMass c)/2=throatMass c := by ring
  rw [he] at h
  exact h

theorem mass_first_bracket (c : ℝ≥0) (hc : 0 < c) :
    (c:ℝ)*Real.pi/(1+(c:ℝ)) ≤ throatMass c ∧
    throatMass c ≤ (c:ℝ)*Real.pi/(2*Real.sqrt (c:ℝ)) := by
  have h1 := lowerMass_le c hc 0
  have h2 := upperMass_ge c hc 0
  unfold lowerMass at h1
  unfold upperMass at h2
  rw [NNReal.agmSequences_zero] at h1 h2
  push_cast at h1 h2
  simp only [one_mul] at h1 h2
  constructor
  · convert h1 using 1 <;> ring_nf
  · exact h2

theorem actual_mass_midpoint_error (a : ℝ) (c : ℝ≥0) (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    |massMidpoint c n-(1/a)*(∫ u in Ioi (0:ℝ), weight a c u)| ≤ enclosureWidth c n/2 := by
  rw [throatMass_actual a c ha hc]
  exact massMidpoint_error c hc n

end
end Manuscript13.EulerianAGMEnclosures20261216
#print axioms Manuscript13.EulerianAGMEnclosures20261216.throatMass
#print axioms Manuscript13.EulerianAGMEnclosures20261216.lowerMass
#print axioms Manuscript13.EulerianAGMEnclosures20261216.upperMass
#print axioms Manuscript13.EulerianAGMEnclosures20261216.throatMass_actual
#print axioms Manuscript13.EulerianAGMEnclosures20261216.throatMass_AGM
#print axioms Manuscript13.EulerianAGMEnclosures20261216.lowerMass_positive
#print axioms Manuscript13.EulerianAGMEnclosures20261216.upperMass_positive
#print axioms Manuscript13.EulerianAGMEnclosures20261216.lowerMass_le
#print axioms Manuscript13.EulerianAGMEnclosures20261216.upperMass_ge
#print axioms Manuscript13.EulerianAGMEnclosures20261216.lowerMass_mono
#print axioms Manuscript13.EulerianAGMEnclosures20261216.upperMass_antitone
#print axioms Manuscript13.EulerianAGMEnclosures20261216.mass_interval_nested
#print axioms Manuscript13.EulerianAGMEnclosures20261216.mass_interval_contains
#print axioms Manuscript13.EulerianAGMEnclosures20261216.lowerMass_limit
#print axioms Manuscript13.EulerianAGMEnclosures20261216.upperMass_limit
#print axioms Manuscript13.EulerianAGMEnclosures20261216.enclosureWidth
#print axioms Manuscript13.EulerianAGMEnclosures20261216.enclosureWidth_nonneg
#print axioms Manuscript13.EulerianAGMEnclosures20261216.enclosureWidth_antitone
#print axioms Manuscript13.EulerianAGMEnclosures20261216.enclosureWidth_limit
#print axioms Manuscript13.EulerianAGMEnclosures20261216.enclosureWidth_exact
#print axioms Manuscript13.EulerianAGMEnclosures20261216.massMidpoint
#print axioms Manuscript13.EulerianAGMEnclosures20261216.massMidpoint_error
#print axioms Manuscript13.EulerianAGMEnclosures20261216.massMidpoint_limit
#print axioms Manuscript13.EulerianAGMEnclosures20261216.mass_first_bracket
#print axioms Manuscript13.EulerianAGMEnclosures20261216.actual_mass_midpoint_error
