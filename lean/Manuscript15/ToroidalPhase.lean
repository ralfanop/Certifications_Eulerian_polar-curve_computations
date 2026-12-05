import Mathlib
noncomputable section
open Finset
namespace Manuscript15.ToroidalPhase

def P {ι : Type*} (s : Finset ι) (θ : ι → ℝ) := ∑ i ∈ s, |θ i|
def S {ι : Type*} (s : Finset ι) (θ : ι → ℝ) := ∑ i ∈ s, θ i
def Q {ι : Type*} (s : Finset ι) (θ : ι → ℝ) := ∑ i ∈ s, (θ i)^2
def distSq {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (D : ℝ) :=
  Q s θ/2 + (S s θ)^2/(2*(D-2))
def fullPhase {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (D : ℝ) :=
  P s θ + D/(D-2)*|S s θ|

theorem sign_square_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) :
    Q s θ ≤ ((P s θ)^2+(S s θ)^2)/2 := by
  let p : ι → ℝ := fun i => (|θ i|+θ i)/2
  let n : ι → ℝ := fun i => (|θ i|-θ i)/2
  have hp : ∀ i ∈ s, 0 ≤ p i := fun i _ => by dsimp [p]; linarith [neg_le_abs (θ i)]
  have hn : ∀ i ∈ s, 0 ≤ n i := fun i _ => by dsimp [n]; linarith [le_abs_self (θ i)]
  have hps := Finset.sum_sq_le_sq_sum_of_nonneg hp
  have hns := Finset.sum_sq_le_sq_sum_of_nonneg hn
  have hq : Q s θ = (∑ i ∈ s, p i^2)+(∑ i ∈ s, n i^2) := by
    unfold Q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [p,n]
    nlinarith [sq_abs (θ i)]
  have hP : (∑ i ∈ s,p i)=(P s θ+S s θ)/2 := by
    simp only [p,P,S,div_eq_mul_inv]
    rw [← Finset.sum_mul,Finset.sum_add_distrib]
  have hN : (∑ i ∈ s,n i)=(P s θ-S s θ)/2 := by
    simp only [n,P,S,div_eq_mul_inv]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
  rw [hq]
  rw [hP] at hps
  rw [hN] at hns
  nlinarith

theorem distance_square_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (D : ℝ) (hD : 2<D) :
    distSq s θ D ≤ ((P s θ)^2+D/(D-2)*(S s θ)^2)/4 := by
  have h := sign_square_bound s θ
  unfold distSq
  have he : ((P s θ)^2+D/(D-2)*(S s θ)^2)/4 =
      ((P s θ)^2+(S s θ)^2)/4+(S s θ)^2/(2*(D-2)) := by
    field_simp [show D-2≠0 by linarith]
    <;> ring
  rw [he]
  linarith

theorem full_square_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (D : ℝ) (hD : 2<D) :
    distSq s θ D ≤ (fullPhase s θ D)^2/4 := by
  have h := distance_square_bound s θ D hD
  unfold fullPhase
  apply h.trans
  have hp : 0≤P s θ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 1≤D/(D-2) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hc0 : 0≤D/(D-2) := by linarith
  let c : ℝ := D/(D-2)
  change 1≤c at hc
  change 0≤c at hc0
  change ((P s θ)^2+c*(S s θ)^2)/4 ≤ (P s θ+c*|S s θ|)^2/4
  rw [← sq_abs (S s θ)]
  have h1 := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hc0 (sq_nonneg |S s θ|))
  have h2 := mul_nonneg hp (mul_nonneg hc0 (abs_nonneg (S s θ)))
  nlinarith [h1,h2]

theorem strict_full_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (D : ℝ) (hD : 2<D)
    (h : fullPhase s θ D < Real.pi) : Real.sqrt (distSq s θ D)<Real.pi/2 := by
  have hb := full_square_bound s θ D hD
  have hp : 0≤fullPhase s θ D := by
    unfold fullPhase P
    apply add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (abs_nonneg _)
  have hq : 0≤distSq s θ D := by
    unfold distSq Q
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      (div_nonneg (sq_nonneg _) (by linarith))
  have hs := Real.sq_sqrt hq
  have hr := Real.sqrt_nonneg (distSq s θ D)
  nlinarith [Real.pi_pos]

def reflect (N u : ℝ) := -u
theorem reflect_twice (N u : ℝ) : reflect N (reflect N u)=u := by simp [reflect]
theorem volume_shape_isometry (D N u shape : ℝ) :
    N*(D+N-2)/(2*(D-2))*(reflect N u)^2+shape/2 =
    N*(D+N-2)/(2*(D-2))*u^2+shape/2 := by simp [reflect]

theorem volume_shape_coefficient (D N u shape : ℝ) (hD : D≠2) :
    (N*u^2+shape)/2+(N*u)^2/(2*(D-2)) =
    N*(D+N-2)/(2*(D-2))*u^2+shape/2 := by
  field_simp [sub_ne_zero.mpr hD]
  <;> ring

theorem reflected_determinant_lift (N u : ℝ) : N*reflect N u= -(N*u) := by
  unfold reflect
  ring

def oppositeRay (t : ℝ) (i : Fin 2) : ℝ := if i=0 then t else -t

theorem opposite_ray (D t : ℝ) :
    fullPhase (Finset.univ : Finset (Fin 2)) (oppositeRay t) D=2*|t| ∧
    distSq (Finset.univ : Finset (Fin 2)) (oppositeRay t) D=t^2 := by
  simp [fullPhase,distSq,P,S,Q,oppositeRay,Fin.sum_univ_two,abs_neg]
  <;> ring

theorem ray_sharp (D : ℝ) (b : ℝ) (hb : b<Real.pi/2) :
    ∃ t : ℝ, fullPhase (Finset.univ : Finset (Fin 2)) (oppositeRay t) D<Real.pi ∧
      b<Real.sqrt (distSq (Finset.univ : Finset (Fin 2)) (oppositeRay t) D) := by
  let t := (max b 0+Real.pi/2)/2
  have ht : 0≤t := by dsimp [t]; linarith [le_max_right b 0,Real.pi_pos]
  have hm : max b 0<Real.pi/2 := max_lt hb (by linarith [Real.pi_pos])
  have hr := opposite_ray D t
  refine ⟨t,?_,?_⟩
  · rw [hr.1,abs_of_nonneg ht]
    dsimp [t]
    linarith
  · rw [hr.2,Real.sqrt_sq ht]
    dsimp [t]
    linarith [le_max_left b 0]

end Manuscript15.ToroidalPhase
#print axioms Manuscript15.ToroidalPhase.sign_square_bound
#print axioms Manuscript15.ToroidalPhase.distance_square_bound
#print axioms Manuscript15.ToroidalPhase.full_square_bound
#print axioms Manuscript15.ToroidalPhase.strict_full_bound
#print axioms Manuscript15.ToroidalPhase.reflect_twice
#print axioms Manuscript15.ToroidalPhase.volume_shape_isometry
#print axioms Manuscript15.ToroidalPhase.volume_shape_coefficient
#print axioms Manuscript15.ToroidalPhase.reflected_determinant_lift
#print axioms Manuscript15.ToroidalPhase.opposite_ray
#print axioms Manuscript15.ToroidalPhase.ray_sharp
