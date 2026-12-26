import M15_V590I_DistanceError
import Mathlib.Topology.MetricSpace.Thickening

/-! A single nonempty convex holomorphic strip covers the entire real
generator line, for every positive order of the exact Eulerian geometry.
Its width is chosen from a compact-core argument and the actual tails. -/
noncomputable section
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry

def globalStrip (B : ℝ) : Set ℂ := {z | |z.im| < B}

theorem globalStrip_open (B : ℝ) : IsOpen (globalStrip B) :=
  isOpen_lt (_root_.continuous_abs.comp Complex.continuous_im) continuous_const

theorem globalStrip_convex (B : ℝ) : Convex ℝ (globalStrip B) := by
  intro z hz w hw a b ha hb hab
  change |z.im| < B at hz
  change |w.im| < B at hw
  change |(a • z+b • w).im| < B
  rw [Complex.add_im,Complex.real_smul,Complex.real_smul]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have h := abs_add_le (a*z.im) (b*w.im)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  rcases eq_or_lt_of_le ha with h0|h0
  · have hb1 : b=1 := by linarith
    rw [← h0,hb1,zero_mul,one_mul]
    simpa using hw
  · have h1 := mul_lt_mul_of_pos_left hz h0
    have h2 := mul_le_mul_of_nonneg_left hw.le hb
    exact h.trans_lt (calc
      _ < a*B+b*B := add_lt_add_of_lt_of_le h1 h2
      _ = B := by rw [← add_mul,hab,one_mul])

theorem globalStrip_real {B : ℝ} (hB : 0 < B) (x : ℝ) :
    (x:ℂ) ∈ globalStrip B := by simpa [globalStrip] using hB

theorem globalStrip_preconnected (B : ℝ) : IsPreconnected (globalStrip B) :=
  (globalStrip_convex B).isPreconnected

theorem dist_real_projection (z : ℂ) : dist z (z.re:ℂ) = |z.im| := by
  rw [dist_eq_norm]
  have h : z-(z.re:ℂ) = (z.im:ℂ)*I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem compact_core_strip (k : ℝ) (n : ℕ) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.re| ≤ R → |z.im| < B →
       z ∈ jacDomain k n := by
  let A := (Complex.ofReal '' Icc (-R) R)
  have hc : IsCompact A := isCompact_Icc.image Complex.continuous_ofReal
  have hA : A ⊆ jacDomain k n := by
    rintro _ ⟨u,_,rfl⟩
    exact jacDomain_real k n u
  obtain ⟨B,hB,hsub⟩ := hc.exists_thickening_subset_open (jacDomain_open k n) hA
  refine ⟨B,hB,fun z hz hb => hsub ?_⟩
  apply mem_thickening_iff.mpr
  refine ⟨(z.re:ℂ),?_,?_⟩
  · exact ⟨z.re,abs_le.mp hz,rfl⟩
  · rwa [dist_real_projection]

theorem global_regular_strip {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ globalStrip B ⊆ regular k n := by
  obtain ⟨R,hR,hr⟩ := strip_regular_ends hk hn 1
  obtain ⟨b,hb,hcore⟩ := compact_core_strip k n R hR.le
  refine ⟨min 1 b,lt_min (by norm_num) hb,fun z hz => ?_⟩
  change |z.im| < min 1 b at hz
  by_cases h : |z.re| ≤ R
  · exact (hcore z h (hz.trans_le (min_le_right _ _))).1
  · exact (hr z (le_of_lt (lt_of_not_ge h)) (hz.le.trans (min_le_left _ _))).1

theorem global_normalized_regular_strip {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ globalStrip B ⊆ regular (scale n) n :=
  global_regular_strip (scale_pos hn) hn

theorem global_original_regular_strip {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ globalStrip B ⊆ regular (1/2) n :=
  global_regular_strip (by norm_num) hn

theorem global_potential_holomorphic (k : ℝ) (n : ℕ) (c : ℂ)
    {B : ℝ} (hB : globalStrip B ⊆ regular k n) :
    AnalyticOnNhd ℂ (P k n c) (globalStrip B) :=
  fun _ hz => P_analytic k n c (hB hz)

end M15.Normalized.ComplexGeometry
