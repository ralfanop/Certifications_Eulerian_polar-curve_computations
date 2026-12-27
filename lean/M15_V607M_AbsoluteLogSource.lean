import M15_V607M_LogLayerUniqueness

/-! Convert the actual sheet germ to individual scalar coefficients
and prove uniqueness from its asymptotic remainders. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def twoLogPolynomial (p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ) (m : ℕ) : ℂ[X] :=
  ∑ S : Finset (Fin m),
    Polynomial.C (p m (fun i => if i∈S then ((0:ℝ),1) else ((1:ℝ),0)))*Polynomial.X^S.card

theorem twoLogPolynomial_degree (p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ) (m : ℕ) :
    (twoLogPolynomial p m).natDegree≤m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S hS
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simpa using Finset.card_le_univ S)

theorem twoLogPolynomial_eval (p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ) (m : ℕ) (L : ℝ) :
    (twoLogPolynomial p m).eval (L:ℂ)=p m (fun _ => (1,L)) := by
  classical
  let A : ℝ×ℝ := (0,L)
  let B : ℝ×ℝ := (1,0)
  have h : ((1:ℝ),L)=A+B := by ext <;> simp [A,B]
  unfold twoLogPolynomial
  rw [h]
  change _=(p m).toMultilinearMap ((fun _ => A)+(fun _ => B))
  rw [MultilinearMap.map_add_univ]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro S hS
  have he : S.piecewise (fun _ => A) (fun _ => B) =
      fun i => (if i∈S then L else 1) • (if i∈S then ((0:ℝ),1) else ((1:ℝ),0)) := by
    funext i
    by_cases hi : i∈S <;> simp [hi,Finset.piecewise,A,B]
  rw [he]
  change _=(p m) (fun i => (if i∈S then L else 1) • _)
  rw [(p m).map_smul_univ]
  have hprod : (∏ i : Fin m, if i∈S then L else 1)=L^S.card := by
    rw [← Finset.prod_filter]
    simp
  rw [hprod,Complex.real_smul,Complex.ofReal_pow]
  ring

theorem twoLogPolynomial_sum (p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ) (N : ℕ) (ell : ℝ) :
    logLayerSum (twoLogPolynomial p) N ell=p.partialSum (N+1) (logInputs ell) := by
  unfold logLayerSum FormalMultilinearSeries.partialSum
  apply Finset.sum_congr rfl
  intro m hm
  rw [twoLogPolynomial_eval,homogeneous_log_coefficient,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
  ring

def actualSheetLogSource (k : ℝ) (hk : 0<k) (n : ℕ) (c : ℂ) (y ell : ℝ) : ℂ :=
  continuedDistance k hk.le n ((scaledGenerator k hk.le n).U (Real.exp ell)) y^4*
  P k n c (shifted y ((scaledGenerator k hk.le n).U (Real.exp ell)))

/-- The layer family is unique for the actual potential on every fixed
ray, including the principal ray and the exceptional cancellation. -/
theorem actualSheetLogSource_unique {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    ∃! P : ℕ→ℂ[X], (∀ m, (P m).natDegree≤m) ∧ HasLogLayers (actualSheetLogSource k hk n c y) P := by
  obtain ⟨p,hp,h⟩ := actual_sheet_potential_log_all_orders hk hn c y
  have hL : HasLogLayers (actualSheetLogSource k hk n c y) (twoLogPolynomial p) := by
    intro N
    simpa only [actualSheetLogSource,twoLogPolynomial_sum] using h N
  exact ⟨twoLogPolynomial p,⟨twoLogPolynomial_degree p,hL⟩,fun q hq => logLayers_unique hq.2 hL⟩

def absoluteSheetLogPolynomial {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) : ℕ→ℂ[X] :=
  Classical.choose (actualSheetLogSource_unique hk hn c y)

theorem absoluteSheetLogPolynomial_spec {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    (∀ m, (absoluteSheetLogPolynomial hk hn c y m).natDegree≤m) ∧
      HasLogLayers (actualSheetLogSource k hk n c y) (absoluteSheetLogPolynomial hk hn c y) :=
  (Classical.choose_spec (actualSheetLogSource_unique hk hn c y)).1

def absoluteSheetLogCoefficient {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (y : ℝ) (m a : ℕ) : ℂ :=
  (absoluteSheetLogPolynomial hk hn c y m).coeff a

theorem absoluteSheetLogCoefficient_vanish {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (y : ℝ) {m a : ℕ} (ha : m<a) :
    absoluteSheetLogCoefficient hk hn c y m a=0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (((absoluteSheetLogPolynomial_spec hk hn c y).1 m).trans_lt ha)

theorem absoluteSheetLogCoefficient_expansion {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (y ell : ℝ) (m : ℕ) :
    (absoluteSheetLogPolynomial hk hn c y m).eval (Real.log ell:ℂ)=
      ∑ a ∈ Finset.range (m+1),absoluteSheetLogCoefficient hk hn c y m a*(Real.log ell:ℂ)^a := by
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((absoluteSheetLogPolynomial_spec hk hn c y).1 m)) _

end M15.Normalized.ComplexGeometry
