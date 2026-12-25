import M15_Jost540_NormalizedHamiltonian
import M15_Jost540_ParamFrequencyProfile

/-! The all-order construction recovers the original concrete normalized
order-two radius, potentials and Hamiltonians, not just an abstract analogue. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace M15.Normalized
open M15.ClosedForm
open M15.Jost522.Fredholm
abbrev orderTwo : Generator := normalizedGenerator 2

theorem orderTwo_h : orderTwo.h = Eulerian.h := by
  funext u
  by_cases hu : u = 0
  · rw [hu,orderTwo.h_zero,Eulerian.h_zero]
  · change h (scale 2) 2 u = Eulerian.h u
    rw [normalized_formula 2 (by norm_num) u hu,Eulerian.h_formula u hu]
    norm_num only [Nat.cast_ofNat, Nat.reduceMul]
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := Eulerian.s_pos.ne'
    change 1+u^2/2*(Real.sinh (u/(2*Real.sqrt 2))/(u/(2*Real.sqrt 2)))^4 =
      1+4*Real.sinh (u/(2*Real.sqrt 2))^4/(u/(2*Real.sqrt 2))^2
    field_simp [hu,hn]
    ring_nf
    rw [show (Real.sqrt 2)^4 = 4 by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,hs]; norm_num,hs]
    ring

theorem orderTwo_hp : orderTwo.hp = Eulerian.hp := by
  funext u
  have h1 := orderTwo.h_deriv u
  rw [orderTwo_h] at h1
  exact h1.unique (Eulerian.h_deriv u)

theorem orderTwo_hpp : orderTwo.hpp = Eulerian.hpp := by
  funext u
  have h1 := orderTwo.hp_deriv u
  rw [orderTwo_hp] at h1
  exact h1.unique (Eulerian.hp_deriv u)

theorem orderTwo_D : orderTwo.D = Eulerian.D := by
  funext u
  simp only [Generator.D,Eulerian.D,orderTwo_hp]

theorem orderTwo_distance : orderTwo.distance = Eulerian.distance := by
  funext u
  simp only [Generator.distance,Eulerian.distance,orderTwo_D]

theorem orderTwo_inverse : orderTwo.U = Eulerian.U := by
  funext x
  apply Eulerian.distance_strictMono.injective
  rw [← orderTwo_distance,orderTwo.distance_U,orderTwo_distance,Eulerian.distance_U]

theorem orderTwo_radius : orderTwo.r = Eulerian.r := by
  funext x
  simp only [Generator.r,Eulerian.r,orderTwo_h,orderTwo_inverse]

theorem orderTwo_slope : orderTwo.p = Eulerian.p := by
  funext x
  simp only [Generator.p,Eulerian.p,orderTwo_hp,orderTwo_D,orderTwo_inverse]

theorem orderTwo_curvature : orderTwo.q = Eulerian.q := by
  funext x
  simp only [Generator.q,Eulerian.q,orderTwo_hpp,orderTwo_D,orderTwo_inverse]

theorem orderTwo_v : orderTwo.v = Eulerian.v := by
  funext x
  simp only [Generator.v,Eulerian.v,radialV,orderTwo_radius,orderTwo_curvature]

theorem orderTwo_kappa : orderTwo.kappa = Eulerian.kappa := by
  funext x
  simp only [Generator.kappa,Eulerian.kappa,radialKappa,orderTwo_radius,orderTwo_slope]

theorem orderTwo_W : orderTwo.W = Eulerian.W := by
  funext x
  simp only [Generator.W,Eulerian.W,radialW,orderTwo_v,orderTwo_kappa,Eulerian.v]

theorem orderTwo_potential (c : ℝ) : orderTwo.potential c = Eulerian.boundedPotential c := by
  funext x
  simp only [Generator.potential,Eulerian.boundedPotential,orderTwo_v,orderTwo_W]

theorem orderTwo_domains (c : ℝ) : (orderTwo.Hamiltonian c).domain = (Eulerian.eulerianSchrodingerC c).domain :=
  schrodingerC_common_domain _ _ _ _ _ _ _ _

theorem orderTwo_operator_action (c : ℝ) (u : (orderTwo.Hamiltonian c).domain)
    (t : (Eulerian.eulerianSchrodingerC c).domain) (ht : u.val = t.val) :
    orderTwo.Hamiltonian c u = Eulerian.eulerianSchrodingerC c t := by
  have hh := schrodingerC_action_difference
    (orderTwo.potential c) (orderTwo.C*(1+4*|c|)) (orderTwo.potential_cont c) (orderTwo.potential_bound c)
    (Eulerian.boundedPotential c) (2+8*|c|) (Eulerian.boundedPotential_cont c) (Eulerian.potential_uniform_bound c)
    u t ht
  have he : orderTwo.potentialOperator c u.val = Eulerian.potentialCLMC c u.val := by
    apply Lp.ext
    filter_upwards [orderTwo.potentialOperator_ae c u.val,Eulerian.eulerianSchrodingerC_potential_ae c u.val] with x hx hy
    rw [hx,hy,orderTwo_potential]
  change orderTwo.Hamiltonian c u - Eulerian.eulerianSchrodingerC c t =
    orderTwo.potentialOperator c u.val-Eulerian.potentialCLMC c u.val at hh
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp hh

theorem orderTwo_Hamiltonian (c : ℝ) : orderTwo.Hamiltonian c = Eulerian.eulerianSchrodingerC c := by
  apply LinearPMap.ext (orderTwo_domains c)
  intro x hx hy
  exact orderTwo_operator_action c ⟨x,hx⟩ ⟨x,hy⟩ rfl

end M15.Normalized
