import M15_V607G_GlobalAudit
import M15_V607C_ResonantJumps

/-! Uniform lower bounds for the actual Jost denominators on every
finite set of sheets, including both simple resonant thresholds.
The radius of the common punctured neighborhood may depend on the set. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Complex
namespace M15.Threshold

theorem eventual_norm_lower {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (h : Tendsto f l (𝓝 z)) (hz : z ≠ 0) :
    ∀ᶠ x in l, ‖z‖/2 ≤ ‖f x‖ := by
  exact (h.norm.eventually (eventually_gt_nhds (show ‖z‖/2 < ‖z‖ by have := norm_pos_iff.mpr hz; linarith))).mono fun _ hx => hx.le

theorem finite_eventually_uniform {α ι : Type*} {l : Filter α}
    (S : Finset ι) (p : ι → α → Prop)
    (h : ∀ i ∈ S, ∀ᶠ x in l, p i x) :
    ∀ᶠ x in l, ∀ i ∈ S, p i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    filter_upwards [h a (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))] with x hx hy
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hx
    · exact hy i hi

theorem lower_bound_perturbation {a b : ℂ} {d : ℝ}
    (hd : 0 < d) (ha : d ≤ ‖a‖) (he : ‖b-a‖ ≤ d/2) :
    d/2 ≤ ‖b‖ ∧ b ≠ 0 := by
  have h := norm_sub_le a b
  have h' : ‖a‖ ≤ ‖b‖ + ‖b-a‖ := by
    simpa only [add_sub_cancel, norm_sub_rev, add_comm] using norm_add_le b (a-b)
  have hb : d/2 ≤ ‖b‖ := by linarith
  exact ⟨hb, norm_pos_iff.mp (by linarith)⟩

theorem quotient_perturbation_bound {a b A B : ℂ} {d η ε M : ℝ}
    (hd : 0 < d) (ha : d ≤ ‖A‖) (hA : ‖a-A‖ ≤ d/2)
    (hη : ‖a-A‖ ≤ η) (hε : ‖b-B‖ ≤ ε) (hM : ‖B‖ ≤ M) :
    a ≠ 0 ∧ ‖b/a-B/A‖ ≤ 2*ε/d+2*M*η/d^2 := by
  obtain ⟨ha',han⟩ := lower_bound_perturbation hd ha hA
  have hAn : A ≠ 0 := norm_pos_iff.mp (hd.trans_le ha)
  refine ⟨han,?_⟩
  have he : b/a-B/A=(b-B)/a+B*(A-a)/(a*A) := by field_simp [han,hAn]; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_sub_rev A a]
  have h1 : ‖b-B‖/‖a‖ ≤ ε/(d/2) :=
    (div_le_div_of_nonneg_right hε (by positivity)).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans hε) (by positivity) ha')
  have h2 : ‖B‖*‖a-A‖/(‖a‖*‖A‖) ≤ M*η/(d/2*d) :=
    (div_le_div_of_nonneg_right (mul_le_mul hM hη (norm_nonneg _) ((norm_nonneg _).trans hM)) (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg ((norm_nonneg _).trans hM) ((norm_nonneg _).trans hη)) (by positivity)
        (mul_le_mul ha' ha hd.le (norm_nonneg _)))
  refine (add_le_add h1 h2).trans_eq ?_
  ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

/-- The same positive constant works for all sheets in a prescribed
finite set; the regular bounds are order one and the resonant bounds
are order r. -/
theorem finite_sheet_A_regular (S : Finset ℤ) (ha : g.zeroA c ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, ‖g.zeroA c‖/2 ≤ ‖g.Aat c j r‖ :=
  finite_eventually_uniform S _ (fun j _ => eventual_norm_lower (g.Aat_limit c j) ha)

theorem finite_sheet_B_regular (S : Finset ℤ) (hb : g.zeroB c ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, ‖g.zeroB c‖/2 ≤ ‖g.Bat c j r‖ :=
  finite_eventually_uniform S _ (fun j _ => eventual_norm_lower (g.Bat_limit c j) hb)

theorem finite_sheet_A_resonant_normalized (S : Finset ℤ)
    (ha : g.zeroA c=0) (hb : g.zeroB c≠0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, ‖1/g.zeroB c‖/2 ≤ ‖g.Aat c j r/(r:ℂ)‖ :=
  finite_eventually_uniform S _ (fun j _ =>
    eventual_norm_lower (g.odd_Aat_linear c j ha hb) (div_ne_zero one_ne_zero hb))

theorem finite_sheet_B_resonant_normalized (S : Finset ℤ)
    (ha : g.zeroA c≠0) (hb : g.zeroB c=0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, ‖-1/g.zeroA c‖/2 ≤ ‖g.Bat c j r/(r:ℂ)‖ :=
  finite_eventually_uniform S _ (fun j _ =>
    eventual_norm_lower (g.even_Bat_linear c j ha hb) (div_ne_zero (by norm_num) ha))

theorem finite_sheet_A_resonant (S : Finset ℤ) (ha : g.zeroA c=0) (hb : g.zeroB c≠0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, (‖1/g.zeroB c‖/2)*r ≤ ‖g.Aat c j r‖ := by
  filter_upwards [g.finite_sheet_A_resonant_normalized c S ha hb,self_mem_nhdsWithin] with r hr hr0
  intro j hj
  have h := hr j hj
  have hp : 0<r := hr0
  rw [show ‖g.Aat c j r/(r:ℂ)‖=‖g.Aat c j r‖/r by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]] at h
  exact (le_div_iff₀ hp).mp h

theorem finite_sheet_B_resonant (S : Finset ℤ) (ha : g.zeroA c≠0) (hb : g.zeroB c=0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, (‖-1/g.zeroA c‖/2)*r ≤ ‖g.Bat c j r‖ := by
  filter_upwards [g.finite_sheet_B_resonant_normalized c S ha hb,self_mem_nhdsWithin] with r hr hr0
  intro j hj
  have h := hr j hj
  have hp : 0<r := hr0
  rw [show ‖g.Bat c j r/(r:ℂ)‖=‖g.Bat c j r‖/r by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]] at h
  exact (le_div_iff₀ hp).mp h

theorem finite_sheet_W_nonzero (S : Finset ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, g.W c (deck j (thresholdChart r)) ≠ 0 :=
  finite_eventually_uniform S _ (fun j _ => g.sheet_W_eventually_ne c j)

end M15.Normalized.ComplexGeometry.LogGeometry
