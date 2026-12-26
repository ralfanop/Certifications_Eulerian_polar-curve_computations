import M15_V607F_ConcreteInverseSource
import M15_V607B_HalfLog
import M15_V607F_InverseLogRemainder

noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

/-- Translate inverse-generator error envelopes into inverse powers of
ell=log D(x). Equal radial orders must retain these logarithmic errors. -/
theorem inverse_generator_log_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ x ≥ T, ∀ L : ℕ,
      1/x^L ≤ (4*(n:ℝ)*k)^L/(Real.log ((scaledGenerator k hk.le n).distance x))^L := by
  let g := scaledGenerator k hk.le n
  have hpos : 0 < 2*(n:ℝ)*k := by positivity
  have hlim := log_distance_over_generator hk hn
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 2*(n:ℝ)*k<4*(n:ℝ)*k by linarith))
  refine ⟨max R 2,le_max_right _ _,fun x hx L => ?_⟩
  have hx2 := (le_max_right R 2).trans hx
  have hx0 : 0 < x := by linarith
  have hp : 1 < g.distance x := by linarith [g.distance_ge hx0.le]
  have hlog := Real.log_pos hp
  have hupper : Real.log (g.distance x) ≤ 4*(n:ℝ)*k*x :=
    (div_le_iff₀ hx0).mp (hR x ((le_max_left R 2).trans hx)).le
  apply (le_div_iff₀ (pow_pos hlog L)).mpr
  rw [div_eq_mul_inv,one_mul,mul_comm,← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg hlog.le hx0.le) ((div_le_iff₀ hx0).mpr hupper) L

/-- The coefficientwise inverse-generator error retains its order
after translation to the conventional inverse-log variable. -/
theorem actual_mixed_log_layer_bounds {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ L : ℕ, ∃ T : ℝ, 2 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ {q : ℂ} (d : RayData k n c 0 q), d.R ≤ x →
          ∀ j : ℕ, ∀ t ≥ x,
            ‖d.radialProfileCoefficient x j t-(d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)‖ ≤
              H j/(Real.log ((scaledGenerator k hk.le n).distance x))^(L+1) := by
  obtain ⟨a,ha,hm⟩ := actual_mixed_profile_coefficients hk hn c
  obtain ⟨S,hS,hlog⟩ := inverse_generator_log_bound hk hn
  refine ⟨a,ha,fun L => ?_⟩
  obtain ⟨T,hT,H,hH,h⟩ := hm L
  let A := 4*(n:ℝ)*k
  refine ⟨max T S,hS.trans (le_max_right _ _),fun j => H j*A^(L+1),fun j => mul_nonneg (hH j) (by unfold A; positivity),?_⟩
  intro x hx q d hd j t ht
  refine (h x ((le_max_left T S).trans hx) d hd j t ht).trans ?_
  have hh := mul_le_mul_of_nonneg_left (hlog x ((le_max_right T S).trans hx) (L+1)) (hH j)
  exact (by convert hh using 1 <;> ring)

/-- At every fixed radial layer the joint inverse-log and iterated-log
normalizer is controlled by increasing L, without sacrificing that
radial order. -/
theorem actual_mixed_log_layer_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ (L j : ℕ) (ps : List ℕ), ps.sum ≤ L →
        ∀ (d : ∀ ell : ℝ, RayData k n c 0
          (I/(((scaledGenerator k hk.le n).distance ((scaledGenerator k hk.le n).U (Real.exp ell))):ℂ))),
        (∀ᶠ ell in atTop, (d ell).R ≤ (scaledGenerator k hk.le n).U (Real.exp ell)) →
        Tendsto (fun ell : ℝ =>
          let x := (scaledGenerator k hk.le n).U (Real.exp ell)
          logarithmicWeight ps ell*
            ‖(d ell).radialProfileCoefficient x j x-
                ((d ell).mixedProfilePolynomial a x L j x).eval ((x:ℂ)⁻¹)‖) atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,hm⟩ := actual_mixed_log_layer_bounds hk hn c
  refine ⟨a,ha,fun L j ps hL d hd => ?_⟩
  obtain ⟨T,hT,H,hH,h⟩ := hm L
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  change Tendsto (fun ell => logarithmicWeight ps ell*
    ‖(d ell).radialProfileCoefficient (g.U (Real.exp ell)) j (g.U (Real.exp ell))-
      ((d ell).mixedProfilePolynomial a (g.U (Real.exp ell)) L j (g.U (Real.exp ell))).eval
        ((g.U (Real.exp ell):ℂ)⁻¹)‖) atTop (𝓝 0)
  apply inverse_log_mixed_error ps _ (hH j) L hL
  filter_upwards [hd,hU.eventually (eventually_ge_atTop T)] with ell hde hx
  rw [abs_of_nonneg (norm_nonneg _)]
  have hh := h (g.U (Real.exp ell)) hx (d ell) hde j (g.U (Real.exp ell)) le_rfl
  change _ ≤ H j/(Real.log (g.distance (g.U (Real.exp ell))))^(L+1) at hh
  refine hh.trans_eq ?_
  rw [g.distance_U,Real.log_exp]

end M15.Normalized.ComplexGeometry
