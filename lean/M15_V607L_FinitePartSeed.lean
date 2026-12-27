import M15_V607L_SpatialFiniteParts

/-! The integral finite parts can actually seed the inner solution before
Volterra transport: the small-frequency Taylor remainder and the radial
error of the finite-part models are controlled independently. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem basis_state_uniform :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 1≤t → ‖w‖*t≤1 →
      ‖(g.basis c v (-w^2) t,g.basisMom c v (-w^2) t)‖≤C*‖v‖*(1+t) := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  let C := 2*frameConstant*Real.exp K
  have hfC := zero_le_one.trans frameConstant_ge_one
  refine ⟨C,by dsimp [C]; positivity,fun v w t ht hwt => ?_⟩
  have ht0 : 0≤t := by linarith
  let f := g.basis c v (-w^2) t
  let p := g.basisMom c v (-w^2) t
  let z := regularFrame w t f p
  have hz : ‖z‖≤Real.exp K*‖v‖ := (h v w t ht0 hwt).1 t ⟨ht0,le_rfl⟩
  have hw : ‖w‖≤1 := (le_mul_of_one_le_right (norm_nonneg _) ht).trans hwt
  have hpos := (regularFrame_position_bound ht0 hwt f p).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  have hws : ‖w^2*regularS w t‖≤frameConstant := by
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (regularS_norm ht0 hwt) (by positivity)).trans ?_
    calc
      _ = frameConstant*(‖w‖*(‖w‖*t)) := by ring
      _ ≤ frameConstant*1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul hw hwt (by positivity) (by norm_num)).trans_eq (one_mul _)) hfC
      _ = _ := mul_one _
  have hmom : ‖p‖≤2*frameConstant*‖z‖ := by
    calc
      ‖p‖=‖w^2*regularS w t*z.1+regularC w t*z.2‖ := by rw [show w^2*regularS w t*z.1+regularC w t*z.2=p from regularFrame_recover_momentum w t f p]
      _ ≤ ‖w^2*regularS w t‖*‖z.1‖+‖regularC w t‖*‖z.2‖ := by
        have H := norm_add_le (w^2*regularS w t*z.1) (regularC w t*z.2)
        rw [norm_mul (w^2*regularS w t) z.1,norm_mul (regularC w t) z.2] at H
        exact H
      _ ≤ frameConstant*‖z‖+frameConstant*‖z‖ := add_le_add (mul_le_mul hws (norm_fst_le z) (norm_nonneg _) hfC)
        (mul_le_mul (regularC_norm ht0 hwt) (norm_snd_le z) (norm_nonneg _) hfC)
      _ = _ := by ring
  change ‖(f,p)‖≤_
  apply norm_prod_le_iff.mpr
  constructor
  · refine hpos.trans ?_
    dsimp [C]
    nlinarith [mul_nonneg hfC (mul_nonneg (Real.exp_pos K).le (mul_nonneg (norm_nonneg v) (show 0≤1+t by linarith)))]
  · refine (hmom.trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans ?_
    dsimp [C]
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem energyCoordinates_uniform :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 1≤t → ‖w‖*t≤1 →
      ‖g.energyCoordinates c v w t‖≤C*‖v‖*(1+t)^2 := by
  obtain ⟨A,hA,h⟩ := g.basis_state_uniform c
  refine ⟨4*A^2,by positivity,fun v w t ht hwt => ?_⟩
  have ha : ‖g.zeroEven c t‖≤A*(1+t) := by simpa [zeroEven,evenBasis,evenMom,Prod.norm_def] using h (1,0) 0 t ht (by simp)
  have hb : ‖g.zeroOdd c t‖≤A*(1+t) := by simpa [zeroOdd,oddBasis,oddMom,Prod.norm_def] using h (0,1) 0 t ht (by simp)
  unfold energyCoordinates
  refine (frameCoordinates_bound _ _ _).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)) (h v w t ht hwt)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem energyCoordinate_even_sum (v : State) (t : ℝ) (w : ℂ) (N : ℕ) :
    (∑ m ∈ Finset.range (2*N),w^m • fixedTaylor (fun w => g.energyCoordinates c v w t) m)=
      ∑ m ∈ Finset.range N,w^(2*m) • g.energyCoordinateCoefficient c v t m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=(2*N+1)+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw [fixedTaylor_even_odd (g.energyCoordinates_entire c v t)
      (fun w => g.energyCoordinates_even c v w t) (show Odd (2*N+1) from ⟨N,by omega⟩)]
    simp [energyCoordinateCoefficient]

theorem energyCoordinate_Taylor_remainder :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (t : ℝ), 1≤t →
      ∀ (w : ℂ), ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
        ‖g.energyCoordinates c v w t-∑ m ∈ Finset.range N,
          w^(2*m) • g.energyCoordinateCoefficient c v t m‖≤
          2*(C*‖v‖*(1+t)^2)*(‖w‖*(1+t))^(2*N) := by
  obtain ⟨C,hC,h⟩ := g.energyCoordinates_uniform c
  refine ⟨C,hC,fun v t ht w hw N => ?_⟩
  let ρ := 1/(1+t)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρi : ρ⁻¹=1+t := by simp [ρ]
  have hb (z : ℂ) (hz : ‖z‖=ρ) : ‖g.energyCoordinates c v z t‖≤C*‖v‖*(1+t)^2 := by
    apply h v z t ht
    rw [hz]
    dsimp [ρ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hh : ‖w‖/ρ≤1/2 := by rw [div_eq_mul_inv,hρi]; exact hw
  have H := fixedTaylor_remainder (g.energyCoordinates_entire c v t) hρ (by positivity) hb hh (2*N)
  rw [g.energyCoordinate_even_sum c v t w N,div_eq_mul_inv,hρi] at H
  exact H

def finitePartCoordinateSum (F : ℕ→ℝ→State) (w : ℂ) (t : ℝ) (N : ℕ) : State :=
  ∑ m ∈ Finset.range N,w^(2*m) • F m t

theorem finitePart_coordinate_seed (v : State) (p : ℕ) (hp : 0<p) :
    ∃ (F : ℕ→ℝ→State) (C : ℝ) (H : ℕ→ℝ), 0≤C ∧ (∀ N, 0≤H N) ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ t≥1, ∀ w : ℂ, ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
        ‖g.energyCoordinates c v w t-finitePartCoordinateSum F w t N‖≤
          2*(C*‖v‖*(1+t)^2)*(‖w‖*(1+t))^(2*N)+H N/t^p := by
  obtain ⟨C,hC,hTaylor⟩ := g.energyCoordinate_Taylor_remainder c
  have hh (m : ℕ) := g.spatial_integral_finite_parts_all_orders c v m p hp
  choose F hF using hh
  have hh' (m : ℕ) := (hF m).2.2
  choose A hA hbound using hh'
  let H := fun N : ℕ => ∑ m ∈ Finset.range N,A m
  refine ⟨F,C,H,hC,fun N => Finset.sum_nonneg (fun m _ => hA m),
    fun m => ⟨(hF m).1,(hF m).2.1⟩,fun t ht w hw N => ?_⟩
  have hw1 : ‖w‖≤1 := by
    have ha : ‖w‖≤‖w‖*(1+t) := le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ m ∈ Finset.range N,w^(2*m) •
    g.energyCoordinateCoefficient c v t m) _).trans (add_le_add (hTaylor v t ht w hw N) ?_)
  unfold finitePartCoordinateSum
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
  rw [← smul_sub,norm_smul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (hbound m t ht) (by positivity)).trans
    (mul_le_of_le_one_left (div_nonneg (hA m) (by positivity)) (pow_le_one₀ (norm_nonneg _) hw1))

end M15.Normalized.ComplexGeometry.LogGeometry
