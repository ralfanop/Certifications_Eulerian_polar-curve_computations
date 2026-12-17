import Mathlib
noncomputable section
namespace Manuscript17.Dec17GibbsMixture
open Finset
/-! M17 eq:m17-res-joint-mean. Finite angular sampling of the manuscript's
positive hyperbolic-series weights, including the actual normalized
conditional distribution, marginal and joint expectation. The continuum
angular integration and infinite-series convergence remain explicit
future mathematical obligations; the classical variance law is not reproved. -/
variable {ι : Type*} [Fintype ι]
def w (u : ℝ) (j : ℕ) : ℝ :=
  2^(2*(j+2)-1)/(Nat.factorial (2*(j+2)):ℝ)*u^(2*(j+2))
def Z (u : ℝ) (N : ℕ) := ∑ j ∈ range N, w u j
def p (u : ℝ) (N j : ℕ) := w u j/Z u N
def H (v : ι→ℝ) := ∑ i, v i
def eta (v : ι→ℝ) (i : ι) := v i/H v
def joint (v u : ι→ℝ) (N : ℕ) (i : ι) (j : ℕ) := eta v i*p (u i) N j
def marginal (v u : ι→ℝ) (N j : ℕ) := ∑ i, joint v u N i j
def mean (u : ℝ) (N : ℕ) := ∑ j ∈ range N, (j+2:ℝ)*p u N j
def jointMean (v u : ι→ℝ) (N : ℕ) := ∑ j ∈ range N, (j+2:ℝ)*marginal v u N j
def condition (v u : ι→ℝ) (N : ℕ) := 1+∑ i, eta v i*(mean (u i) N-2)

theorem weight_zero_index (u : ℝ) : w u 0=u^4/3 := by norm_num [w]; ring
theorem weight_first_index (u : ℝ) : w u 1=2*u^6/45 := by norm_num [w]; ring
theorem weight_nonneg (u : ℝ) (hu : 0≤u) (j : ℕ) : 0≤w u j := by unfold w; positivity
theorem weight_pos (u : ℝ) (hu : 0<u) (j : ℕ) : 0<w u j := by unfold w; positivity
theorem mass_pos (u : ℝ) (hu : 0<u) (N : ℕ) (hN : 0<N) : 0<Z u N := by
  unfold Z
  apply Finset.sum_pos'
  · intro j hj; exact (weight_pos u hu j).le
  · exact ⟨0,mem_range.mpr hN,weight_pos u hu 0⟩
theorem conditional_nonneg (u : ℝ) (hu : 0<u) (N j : ℕ) (hN : 0<N) : 0≤p u N j :=
  div_nonneg (weight_nonneg u hu.le j) (mass_pos u hu N hN).le
theorem conditional_mass (u : ℝ) (hu : 0<u) (N : ℕ) (hN : 0<N) :
    ∑ j ∈ range N, p u N j=1 := by
  unfold p
  rw [← Finset.sum_div]
  change Z u N/Z u N=1
  exact div_self (mass_pos u hu N hN).ne'
theorem conditional_mean_excess (u : ℝ) (hu : 0<u) (N : ℕ) (hN : 0<N) :
    mean u N-2=∑ j ∈ range N, (j:ℝ)*p u N j := by
  unfold mean
  calc
    _ = (∑ j ∈ range N, (j+2:ℝ)*p u N j)-2*(∑ j ∈ range N,p u N j) := by
      rw [conditional_mass u hu N hN,mul_one]
    _ = _ := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj; ring
theorem conditional_mean_strict (u : ℝ) (hu : 0<u) (N : ℕ) (hN : 1<N) : 2 < mean u N := by
  have hh := conditional_mean_excess u hu N (by omega)
  have hp : 0<∑ j ∈ range N,(j:ℝ)*p u N j := by
    apply Finset.sum_pos'
    · intro j hj
      exact mul_nonneg (by positivity) (conditional_nonneg u hu N j (by omega))
    · refine ⟨1,mem_range.mpr hN,?_⟩
      have he : 0<p u N 1 := div_pos (weight_pos u hu 1) (mass_pos u hu N (by omega))
      simpa using he
  linarith
theorem conditional_mean_upper (u : ℝ) (hu : 0<u) (N : ℕ) (hN : 0<N) :
    mean u N≤(N:ℝ)+1 := by
  unfold mean
  calc
    _ ≤ ∑ j ∈ range N, ((N:ℝ)+1)*p u N j := by
      apply Finset.sum_le_sum
      intro j hj
      have he : (j:ℝ)+2≤(N:ℝ)+1 := by exact_mod_cast (show j+2≤N+1 by have := mem_range.mp hj; omega)
      exact mul_le_mul_of_nonneg_right he (conditional_nonneg u hu N j hN)
    _ = _ := by rw [← Finset.mul_sum,conditional_mass u hu N hN,mul_one]
theorem angular_mass_pos (v : ι→ℝ) (hv : ∀ i, 0<v i) [Nonempty ι] : 0<H v := by
  unfold H
  apply Finset.sum_pos'
  · intro i hi; exact (hv i).le
  · exact ⟨Classical.choice inferInstance,mem_univ _,hv _⟩
theorem angular_normalized (v : ι→ℝ) (h : H v≠0) : ∑ i,eta v i=1 := by
  unfold eta
  rw [← Finset.sum_div]
  change H v/H v=1
  exact div_self h
theorem angular_positive (v : ι→ℝ) (hv : ∀ i, 0<v i) [Nonempty ι] (i : ι) :
    0<eta v i := div_pos (hv i) (angular_mass_pos v hv)
theorem joint_nonneg (v u : ι→ℝ) (hv : ∀ i, 0<v i) (hu : ∀ i, 0<u i)
    [Nonempty ι] (N : ℕ) (hN : 0<N) (i : ι) (j : ℕ) : 0≤joint v u N i j :=
  mul_nonneg (angular_positive v hv i).le (conditional_nonneg _ (hu i) N j hN)
theorem joint_angular_marginal (v u : ι→ℝ) (hu : ∀ i, 0<u i) (N : ℕ)
    (hN : 0<N) (i : ι) : ∑ j ∈ range N,joint v u N i j=eta v i := by
  unfold joint
  rw [← Finset.mul_sum,conditional_mass _ (hu i) N hN,mul_one]
theorem marginal_nonnegative (v u : ι→ℝ) (hv : ∀ i, 0<v i) (hu : ∀ i, 0<u i)
    [Nonempty ι] (N : ℕ) (hN : 0<N) (j : ℕ) : 0 ≤ marginal v u N j := by
  unfold marginal
  exact Finset.sum_nonneg fun i _ => joint_nonneg v u hv hu N hN i j
theorem joint_mass_one (v u : ι→ℝ) (hu : ∀ i, 0<u i) (hv : H v≠0)
    (N : ℕ) (hN : 0<N) : ∑ j ∈ range N,marginal v u N j=1 := by
  unfold marginal
  rw [Finset.sum_comm]
  simp_rw [joint_angular_marginal v u hu N hN]
  exact angular_normalized v hv
theorem joint_mean_conditional (v u : ι→ℝ) (N : ℕ) :
    jointMean v u N=∑ i, eta v i*mean (u i) N := by
  unfold jointMean marginal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  unfold mean joint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem joint_condition_exact (v u : ι→ℝ) (N : ℕ) (hv : H v≠0) :
    condition v u N=jointMean v u N-1 := by
  unfold condition
  rw [joint_mean_conditional]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [mul_comm (eta v _) 2]
  rw [← Finset.mul_sum,angular_normalized v hv]
  ring
theorem joint_modular_target (v u : ι→ℝ) (N : ℕ) (hv : H v≠0) :
    condition v u N=2 ↔ jointMean v u N=3 := by
  rw [joint_condition_exact v u N hv]
  constructor <;> intro h <;> linarith
theorem joint_condition_strict (v u : ι→ℝ) (hv : ∀ i, 0<v i) (hu : ∀ i, 0<u i)
    [Nonempty ι] (N : ℕ) (hN : 1<N) : 1<condition v u N := by
  unfold condition
  have hp : 0<∑ i,eta v i*(mean (u i) N-2) := by
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (angular_positive v hv i).le (sub_nonneg.mpr (conditional_mean_strict _ (hu i) N hN).le)
    · refine ⟨Classical.choice inferInstance,mem_univ _,?_⟩
      exact mul_pos (angular_positive v hv _) (sub_pos.mpr (conditional_mean_strict _ (hu _) N hN))
  linarith
theorem joint_condition_upper (v u : ι→ℝ) (hv : ∀ i, 0<v i) (hu : ∀ i, 0<u i)
    [Nonempty ι] (N : ℕ) (hN : 0<N) : condition v u N≤(N:ℝ) := by
  have h := angular_mass_pos v hv
  rw [joint_condition_exact v u N h.ne',joint_mean_conditional]
  have hh : (∑ i,eta v i*mean (u i) N)≤(N:ℝ)+1 := by
    calc
      _ ≤ ∑ i,eta v i*((N:ℝ)+1) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (conditional_mean_upper _ (hu i) N hN) (angular_positive v hv i).le
      _ = _ := by rw [← Finset.sum_mul,angular_normalized v h.ne',one_mul]
  linarith
theorem conditional_two_weight_ratio (u : ℝ) (hu : 0<u) :
    p u 2 1/p u 2 0=2*u^2/15 := by
  have hm := mass_pos u hu 2 (by norm_num)
  unfold p
  rw [weight_first_index,weight_zero_index]
  field_simp [hu.ne',hm.ne'] <;> ring
theorem conditional_two_mean (u : ℝ) (hu : 0<u) :
    mean u 2=2+2*u^2/(15+2*u^2) := by
  have hm := mass_pos u hu 2 (by norm_num)
  unfold mean p
  norm_num [Finset.sum_range_succ,weight_zero_index,weight_first_index]
  have he : Z u 2=u^4/3+2*u^6/45 := by norm_num [Z,Finset.sum_range_succ,weight_zero_index,weight_first_index] <;> ring
  rw [he]
  have hn : 0<15+2*u^2 := by positivity
  rw [he] at hm
  field_simp [hu.ne',hm.ne',hn.ne'] <;> ring
theorem angular_rescaling (v : ι→ℝ) (c : ℝ) (hc : c≠0) (hv : H v≠0) (i : ι) :
    eta (fun j => c*v j) i=eta v i := by
  unfold eta H
  rw [← Finset.mul_sum]
  change c*v i/(c*H v)=v i/H v
  field_simp [hc,hv]
#print axioms weight_zero_index
#print axioms weight_first_index
#print axioms weight_nonneg
#print axioms weight_pos
#print axioms mass_pos
#print axioms conditional_nonneg
#print axioms conditional_mass
#print axioms conditional_mean_excess
#print axioms conditional_mean_strict
#print axioms conditional_mean_upper
#print axioms angular_mass_pos
#print axioms angular_normalized
#print axioms angular_positive
#print axioms joint_nonneg
#print axioms joint_angular_marginal
#print axioms marginal_nonnegative
#print axioms joint_mass_one
#print axioms joint_mean_conditional
#print axioms joint_condition_exact
#print axioms joint_modular_target
#print axioms joint_condition_strict
#print axioms joint_condition_upper
#print axioms conditional_two_weight_ratio
#print axioms conditional_two_mean
#print axioms angular_rescaling
end Manuscript17.Dec17GibbsMixture
