import M15_Jost540_FormThreshold

/-! Exact whole-line threshold on real C¹ compactly supported test pairs.
The general lemma is independent of the Eulerian potential. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.FormThreshold

theorem compact_support_joint_interval {g dg : ℝ → ℝ}
    (hg : HasCompactSupport g) (hdg : HasCompactSupport dg) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → g x = 0 ∧ dg x = 0 := by
  have hK : IsCompact (tsupport g ∪ tsupport dg) := hg.union hdg
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.subset_ball_lt 0 (0:ℝ)
  refine ⟨R,hR,fun x hx => ⟨?_,?_⟩⟩
  · apply image_eq_zero_of_nmem_tsupport
    intro hn
    have hm := hsub (Or.inl hn)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hm
    exact (not_lt_of_ge hx) hm
  · apply image_eq_zero_of_nmem_tsupport
    intro hn
    have hm := hsub (Or.inr hn)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hm
    exact (not_lt_of_ge hx) hm

theorem subcritical_full_nonnegative (u du V W : ℝ → ℝ)
    (hV : Continuous V) (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (s t : ℝ) (hst : s ≤ t)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hgK : HasCompactSupport g) (hdgK : HasCompactSupport dg) :
    0 ≤ ∫ x, formIntegrand V W s g dg x := by
  obtain ⟨R,hR,hzero⟩ := compact_support_joint_interval hgK hdgK
  have hs : Function.support (formIntegrand V W s g dg) ⊆ Ioc (-R) R := by
    intro x hx
    by_contra hn
    have hz : R ≤ |x| := by
      by_contra! hh
      exact hn ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
    have ⟨h1,h2⟩ := hzero x hz
    exact hx (by simp [formIntegrand,h1,h2])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  exact subcritical_interval_nonnegative u du V W hV hW hW0 s t hst hu hdu hu0
    hg hdg (-R) R (by linarith)
    (hzero (-R) (by simp [abs_of_pos hR])).1
    (hzero R (by simp [abs_of_pos hR])).1

def nonnegativeOnCompactTests (V W : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ g dg : ℝ → ℝ, (∀ x, HasDerivAt g (dg x) x) → Continuous dg →
    HasCompactSupport g → HasCompactSupport dg → 0 ≤ ∫ x, formIntegrand V W s g dg x

theorem exact_compact_threshold (u du V W : ℝ → ℝ)
    (hV : Continuous V) (hW : Continuous W) (hW0 : ∀ x, 0 < W x)
    (t : ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    (hub : ∃ B : ℝ, 0 < B ∧ ∀ x, u x ≤ B) (s : ℝ) :
    nonnegativeOnCompactTests V W s ↔ s ≤ t := by
  constructor
  · intro h
    by_contra! hst
    obtain ⟨g,dg,hg,hdg,hgK,hdgK,hn⟩ :=
      supercritical_full_negative u du V W hV hW hW0 s t hst hu hdu hu0 hub
    exact (not_lt_of_ge (h g dg hg hdg hgK hdgK)) hn
  · intro h g dg hg hdg hgK hdgK
    exact subcritical_full_nonnegative u du V W hV hW (fun x => (hW0 x).le)
      s t h hu hdu hu0 hg hdg hgK hdgK

theorem greatest_compact_threshold (u du V W : ℝ → ℝ)
    (hV : Continuous V) (hW : Continuous W) (hW0 : ∀ x, 0 < W x)
    (t : ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    (hub : ∃ B : ℝ, 0 < B ∧ ∀ x, u x ≤ B) :
    IsGreatest {s : ℝ | nonnegativeOnCompactTests V W s} t :=
  ⟨(exact_compact_threshold u du V W hV hW hW0 t hu hdu hu0 hub t).mpr le_rfl,
    fun s hs => (exact_compact_threshold u du V W hV hW hW0 t hu hdu hu0 hub s).mp hs⟩

end M15.FormThreshold

namespace M15.Jost522.Fredholm.Eulerian
open M15.FormThreshold
local notation "t" => staticCritical

theorem eulerian_full_supercritical (s : ℝ) (hs : t < s) :
    ∃ g dg : ℝ → ℝ, (∀ x, HasDerivAt g (dg x) x) ∧ Continuous dg ∧
      HasCompactSupport g ∧ HasCompactSupport dg ∧
      (∫ x, dg x^2+(v x-s*W x)*g x^2) < 0 :=
  supercritical_full_negative fullCriticalPsi fullCriticalSlope v W v_cont W_cont W_pos
    s t hs fullCriticalPsi_deriv fullCriticalSlope_deriv fullCriticalPsi_pos fullCriticalPsi_bounded

theorem eulerian_full_subcritical (s : ℝ) (hs : s ≤ t)
    (g dg : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hgK : HasCompactSupport g) (hdgK : HasCompactSupport dg) :
    0 ≤ ∫ x, dg x^2+(v x-s*W x)*g x^2 :=
  subcritical_full_nonnegative fullCriticalPsi fullCriticalSlope v W v_cont W_cont
    (fun x => (W_pos x).le) s t hs fullCriticalPsi_deriv fullCriticalSlope_deriv
    fullCriticalPsi_pos hg hdg hgK hdgK

theorem eulerian_full_threshold_iff (s : ℝ) :
    (∀ g dg : ℝ → ℝ, (∀ x, HasDerivAt g (dg x) x) → Continuous dg →
      HasCompactSupport g → HasCompactSupport dg →
      0 ≤ ∫ x, dg x^2+(v x-s*W x)*g x^2) ↔ s ≤ t :=
  exact_compact_threshold fullCriticalPsi fullCriticalSlope v W v_cont W_cont W_pos
    t fullCriticalPsi_deriv fullCriticalSlope_deriv fullCriticalPsi_pos fullCriticalPsi_bounded s

theorem eulerian_full_greatest_threshold :
    IsGreatest {s : ℝ | ∀ g dg : ℝ → ℝ, (∀ x, HasDerivAt g (dg x) x) → Continuous dg →
      HasCompactSupport g → HasCompactSupport dg →
      0 ≤ ∫ x, dg x^2+(v x-s*W x)*g x^2} t :=
  greatest_compact_threshold fullCriticalPsi fullCriticalSlope v W v_cont W_cont W_pos
    t fullCriticalPsi_deriv fullCriticalSlope_deriv fullCriticalPsi_pos fullCriticalPsi_bounded

end M15.Jost522.Fredholm.Eulerian
