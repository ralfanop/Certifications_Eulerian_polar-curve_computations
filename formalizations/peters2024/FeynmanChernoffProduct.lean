import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Peters et al. (2024): operator approximation infrastructure
Bär–Pfäffle (2008), Lemma 2.4 (dense-set sufficiency) and Theorem 2.8,
equations (6), (8), (9). This module proves the stability and accumulated
defect estimates for actual bounded linear operators and arbitrary ordered
finite partitions. The uniform local defect estimate on semigroup orbits
is an explicit input, not yet a consequence of heat kernel asymptotics.
No oscillatory path integral or intrinsic Laplacian is assumed constructed.
-/
namespace Peters2024
noncomputable section
open Filter Topology
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Ordered product acting on a vector, with the first step outermost. -/
def chernoffProduct (S : ℝ → E →L[ℂ] E) : List ℝ → E → E
  | [], u => u
  | h :: p, u => S h (chernoffProduct S p u)

/-- Nonnegative time steps give nonnegative total length. -/
theorem chernoff_length_nonneg (p : List ℝ)
    (hp : ∀ h ∈ p, 0 ≤ h) : 0 ≤ p.sum := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [List.sum_cons]
    exact add_nonneg (hp h (by simp)) (ih (fun k hk => hp k (by simp [hk])))

/-- Exponential stability for arbitrary nonuniform positive time steps. -/
theorem chernoff_product_stability (S : ℝ → E →L[ℂ] E) (c : ℝ)
    (hS : ∀ h : ℝ, 0 ≤ h → ‖S h‖ ≤ Real.exp (c * h))
    (p : List ℝ) (hp : ∀ h ∈ p, 0 ≤ h) (u : E) :
    ‖chernoffProduct S p u‖ ≤ Real.exp (c * p.sum) * ‖u‖ := by
  induction p with
  | nil => simp [chernoffProduct]
  | cons h p ih =>
    have hh := hp h (by simp)
    have ht : ∀ k ∈ p, 0 ≤ k := fun k hk => hp k (by simp [hk])
    change ‖S h (chernoffProduct S p u)‖ ≤ _
    calc
      _ ≤ ‖S h‖ * ‖chernoffProduct S p u‖ := (S h).le_opNorm _
      _ ≤ Real.exp (c * h) * ‖chernoffProduct S p u‖ :=
        mul_le_mul_of_nonneg_right (hS h hh) (norm_nonneg _)
      _ ≤ Real.exp (c * h) * (Real.exp (c * p.sum) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (ih ht) (Real.exp_nonneg _)
      _ = _ := by rw [List.sum_cons, mul_add, Real.exp_add]; ring

/-- Dense-set extension of strong convergence under uniform operator bounds.
This is the nontrivial sufficiency implication of Bär–Pfäffle Lemma 2.4. -/
theorem chernoff_dense_strong_extension
    (A : ℕ → E →L[ℂ] E) (T : E →L[ℂ] E) (D : Set E)
    (hD : Dense D) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ n, ‖A n‖ ≤ C)
    (hconv : ∀ v ∈ D, Tendsto (fun n => A n v) atTop (𝓝 (T v)))
    (u : E) : Tendsto (fun n => A n u) atTop (𝓝 (T u)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let K : ℝ := C + ‖T‖ + 1
  have hK : 0 < K := by dsimp [K]; linarith [norm_nonneg T]
  have hr : 0 < ε / (2 * K) := div_pos hε (mul_pos (by norm_num) hK)
  obtain ⟨v, hvD, hv⟩ := Metric.mem_closure_iff.mp (hD u) _ hr
  have hv' : ‖u - v‖ < ε / (2 * K) := by
    simpa [dist_eq_norm, norm_sub_rev] using hv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv v hvD) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid : ‖A n v - T v‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn
  have hleft : ‖A n u - A n v‖ ≤ C * ‖u - v‖ := by
    rw [← map_sub]
    exact ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))
  have hright : ‖T v - T u‖ ≤ ‖T‖ * ‖u - v‖ := by
    rw [← map_sub, norm_sub_rev v u]
    exact T.le_opNorm _
  have hsmall : K * ‖u - v‖ < ε / 2 := by
    calc
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hv' hK
      _ = _ := by field_simp
  have htri : ‖A n u - T u‖ ≤
      ‖A n u - A n v‖ + ‖A n v - T v‖ + ‖T v - T u‖ := by
    calc
      _ = ‖(A n u - A n v + (A n v - T v)) + (T v - T u)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  rw [dist_eq_norm]
  have hweight : C * ‖u - v‖ + ‖T‖ * ‖u - v‖ ≤ K * ‖u - v‖ := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp [K]
    linarith
  linarith

/-- Accumulated local consistency error on an actual reference orbit.
The local consistency hypothesis must be proved separately for the
geodesic-polygon approximation. It is not the desired global convergence. -/
theorem chernoff_product_defect
    (S : ℝ → E →L[ℂ] E) (orbit : ℝ → E) (u : E)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hzero : orbit 0 = u)
    (hS : ∀ h : ℝ, 0 ≤ h → ‖S h‖ ≤ Real.exp (c * h))
    (hlocal : ∀ h s : ℝ, 0 ≤ h → 0 ≤ s →
       ‖S h (orbit s) - orbit (h + s)‖ ≤ δ * h)
    (p : List ℝ) (hp : ∀ h ∈ p, 0 ≤ h) :
    ‖chernoffProduct S p u - orbit p.sum‖ ≤
      Real.exp (c * p.sum) * (δ * p.sum) := by
  induction p with
  | nil => simp [chernoffProduct, hzero]
  | cons h p ih =>
    have hh : 0 ≤ h := hp h (by simp)
    have ht : ∀ k ∈ p, 0 ≤ k := fun k hk => hp k (by simp [hk])
    have hs := chernoff_length_nonneg p ht
    have hsum : 0 ≤ h + p.sum := add_nonneg hh hs
    have he : 1 ≤ Real.exp (c * (h + p.sum)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hc hsum)
    have hexp : Real.exp (c * (h + p.sum)) =
        Real.exp (c * h) * Real.exp (c * p.sum) := by rw [mul_add, Real.exp_add]
    have hstep : ‖S h (chernoffProduct S p u - orbit p.sum)‖ ≤
        Real.exp (c * h) * (Real.exp (c * p.sum) * (δ * p.sum)) := by
      calc
        _ ≤ ‖S h‖ * ‖chernoffProduct S p u - orbit p.sum‖ := (S h).le_opNorm _
        _ ≤ Real.exp (c * h) * ‖chernoffProduct S p u - orbit p.sum‖ :=
          mul_le_mul_of_nonneg_right (hS h hh) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih ht) (Real.exp_nonneg _)
    simp only [chernoffProduct, List.sum_cons]
    calc
      _ = ‖S h (chernoffProduct S p u - orbit p.sum) +
            (S h (orbit p.sum) - orbit (h + p.sum))‖ := by
              rw [map_sub]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ Real.exp (c * h) * (Real.exp (c * p.sum) * (δ * p.sum)) + δ * h :=
        add_le_add hstep (hlocal h p.sum hh hs)
      _ = Real.exp (c * (h + p.sum)) * (δ * p.sum) + δ * h := by rw [hexp]; ring
      _ ≤ Real.exp (c * (h + p.sum)) * (δ * p.sum) +
          Real.exp (c * (h + p.sum)) * (δ * h) := by
            exact add_le_add_left (le_mul_of_one_le_left (mul_nonneg hδ hh) he) _
      _ = _ := by ring

/-- Strong product convergence when the local defect per unit step tends
to zero, total lengths converge, and the reference orbit is continuous.
This is the quantitative end of the Chernoff proof, not the full theorem
that derives uniform consistency from the generator on its graph core. -/
theorem chernoff_product_limit
    (S : ℝ → E →L[ℂ] E) (orbit : ℝ → E) (u : E) (c : ℝ)
    (hc : 0 ≤ c) (hzero : orbit 0 = u)
    (hS : ∀ h : ℝ, 0 ≤ h → ‖S h‖ ≤ Real.exp (c * h))
    (P : ℕ → List ℝ) (hp : ∀ n h, h ∈ P n → 0 ≤ h)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hlocal : ∀ n h s, h ∈ P n → 0 ≤ s →
       ‖S h (orbit s) - orbit (h + s)‖ ≤ δ n * h)
    (t : ℝ) (ht : Tendsto (fun n => (P n).sum) atTop (𝓝 t))
    (horbit : ContinuousAt orbit t) :
    Tendsto (fun n => chernoffProduct S (P n) u) atTop (𝓝 (orbit t)) := by
  have hb : ∀ n, ‖chernoffProduct S (P n) u - orbit (P n).sum‖ ≤
      Real.exp (c * (P n).sum) * (δ n * (P n).sum) := by
    intro n
    -- Restrict the local consistency hypothesis to steps of this partition.
    have aux : ∀ p : List ℝ, (∀ h ∈ p, h ∈ P n) →
        ‖chernoffProduct S p u - orbit p.sum‖ ≤
          Real.exp (c * p.sum) * (δ n * p.sum) := by
      intro p hsub
      induction p with
      | nil => simp [chernoffProduct, hzero]
      | cons h p ih =>
        have hm : h ∈ P n := hsub h (by simp)
        have hh := hp n h hm
        have hs' : ∀ k ∈ p, k ∈ P n := fun k hk => hsub k (by simp [hk])
        have hs := chernoff_length_nonneg p (fun k hk => hp n k (hs' k hk))
        have he : 1 ≤ Real.exp (c * (h + p.sum)) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonneg hc (add_nonneg hh hs))
        have hexp : Real.exp (c * (h + p.sum)) =
            Real.exp (c * h) * Real.exp (c * p.sum) := by rw [mul_add, Real.exp_add]
        have hstep : ‖S h (chernoffProduct S p u - orbit p.sum)‖ ≤
            Real.exp (c * h) * (Real.exp (c * p.sum) * (δ n * p.sum)) := by
          calc
            _ ≤ ‖S h‖ * ‖chernoffProduct S p u - orbit p.sum‖ := (S h).le_opNorm _
            _ ≤ Real.exp (c * h) * ‖chernoffProduct S p u - orbit p.sum‖ :=
              mul_le_mul_of_nonneg_right (hS h hh) (norm_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs') (Real.exp_nonneg _)
        simp only [chernoffProduct, List.sum_cons]
        calc
          _ = ‖S h (chernoffProduct S p u - orbit p.sum) +
                (S h (orbit p.sum) - orbit (h + p.sum))‖ := by
                  rw [map_sub]; congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ ≤ Real.exp (c * h) * (Real.exp (c * p.sum) * (δ n * p.sum)) + δ n * h :=
            add_le_add hstep (hlocal n h p.sum hm hs)
          _ = Real.exp (c * (h + p.sum)) * (δ n * p.sum) + δ n * h := by rw [hexp]; ring
          _ ≤ Real.exp (c * (h + p.sum)) * (δ n * p.sum) +
              Real.exp (c * (h + p.sum)) * (δ n * h) :=
                add_le_add_left (le_mul_of_one_le_left (mul_nonneg (hδ n) hh) he) _
          _ = _ := by ring
    exact aux (P n) (fun _ h => h)
  have hbound : Tendsto
      (fun n => Real.exp (c * (P n).sum) * (δ n * (P n).sum)) atTop (𝓝 0) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := c)).mul ht)
    simpa using he.mul (hδlim.mul ht)
  have hn : Tendsto (fun n => ‖chernoffProduct S (P n) u - orbit (P n).sum‖)
      atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) hb hbound
  have hd : Tendsto (fun n => chernoffProduct S (P n) u - orbit (P n).sum)
      atTop (𝓝 (0 : E)) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have ho : Tendsto (fun n => orbit (P n).sum) atTop (𝓝 (orbit t)) :=
    horbit.tendsto.comp ht
  simpa only [sub_add_cancel, zero_add] using hd.add ho

end
end Peters2024

#print axioms Peters2024.chernoff_length_nonneg
#print axioms Peters2024.chernoff_product_stability
#print axioms Peters2024.chernoff_dense_strong_extension
#print axioms Peters2024.chernoff_product_defect
#print axioms Peters2024.chernoff_product_limit
