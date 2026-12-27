import M15_V607L_ConcreteFrame

/-! Arbitrary radial accuracy through the actual moving singular endpoint.
Use a=sqrt(d), not a=d, for the inner Taylor seed; then finish the
transport by a finite sequence of actual Volterra integrals. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.SpatialContinuation M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def bridgeSeed (v : State) (d : ℝ) (N : ℕ) : State :=
  ∑ m ∈ Finset.range N, (((1/d:ℝ):ℂ)^m) • g.innerCoefficient c v (Real.sqrt d) m

def bridgeEndpoint (v : State) (d : ℝ) (N : ℕ) : State :=
  tailPicard ((1/d:ℝ):ℂ) (g.spatialPotential c) (Real.sqrt d) (g.bridgeSeed c v d N) N d

theorem actual_bridge_all_orders :
    ∃ K T : ℝ, 0≤K ∧ 16≤T ∧ ∀ (v : State) (d : ℝ), T≤d → ∀ N : ℕ,
      ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-g.bridgeEndpoint c v d N‖≤
        (Real.exp K*‖v‖)*(4*(2/Real.sqrt d)^N+2*(K/Real.sqrt d)^N) := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  obtain ⟨L,hL,hF⟩ := g.innerFrame_uniform c
  obtain ⟨J,hJ,hC⟩ := g.innerCoefficient_all_order_bounds c
  let K := max (M*frameConstant^2) (max L J)
  have hMK : M*frameConstant^2≤K := le_max_left _ _
  have hLK : L≤K := (le_max_left L J).trans (le_max_right _ _)
  have hJK : J≤K := (le_max_right L J).trans (le_max_right _ _)
  have hK0 : 0≤K := hL.trans hLK
  let T : ℝ := max 16 ((2*K)^2)
  refine ⟨K,T,?_,?_,?_⟩
  · exact hK0
  · exact le_max_left (16:ℝ) ((2*K)^2)
  intro v d hd N
  change max (16:ℝ) ((2*K)^2)≤d at hd
  let a := Real.sqrt d
  let r := ((1/d:ℝ):ℂ)
  let A := Real.exp K*‖v‖
  have hd16 : (16:ℝ)≤d := (le_max_left (16:ℝ) ((2*K)^2)).trans hd
  have hd0 : 0<d := by linarith
  have ha0 : 0<a := Real.sqrt_pos.2 hd0
  have ha4 : 4≤a := by
    dsimp [a]
    rw [show (4:ℝ)=Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hd16
  have hasq : a^2=d := Real.sq_sqrt hd0.le
  have had : a≤d := by nlinarith
  have hK : 0≤K := hK0
  have hKa : 2*K≤a := by
    dsimp [a]
    rw [← Real.sqrt_sq (show 0≤2*K by positivity)]
    exact Real.sqrt_le_sqrt ((le_max_right (16:ℝ) ((2*K)^2)).trans hd)
  have hr : ‖r‖=1/d := by
    change ‖((1/d:ℝ):ℂ)‖=1/d
    rw [Complex.norm_real,Real.norm_of_nonneg (one_div_pos.mpr hd0).le]
  have hrd : ‖r‖*d≤1 := by rw [hr]; field_simp [hd0.ne']
  have hrt : ‖r‖*(1+a)≤2/a := by
    rw [hr,one_div,mul_comm,← div_eq_mul_inv,div_le_div_iff₀ hd0 ha0,← hasq]
    nlinarith
  have hrt' : ‖r‖*(1+a)≤1/2 := hrt.trans ((div_le_iff₀ ha0).mpr (by linarith))
  have hs : K/(1+a)≤1/2 := (div_le_iff₀ (by positivity : 0<1+a)).mpr (by linarith)
  let V := g.spatialPotential c
  have hV' (t : ℝ) (ht : 0≤t) : ‖V t‖≤M/(1+t)^4 := by
    simpa [V,spatialPotential,abs_of_nonneg ht] using hV t
  have hbound : ∀ t∈Icc 0 d, ‖g.innerFrame c v r t‖≤A := by
    intro t ht
    exact ((hF v r d hd0.le hrd).1 t ht).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLK) (norm_nonneg _))
  have hA : 0≤A := by dsimp [A]; positivity
  let e := 2*A*(2/a)^N
  have he : 0≤e := by dsimp [e]; positivity
  have hseed : ‖g.innerFrame c v r a-g.bridgeSeed c v d N‖≤e := by
    have hsum : g.bridgeSeed c v d N =
        ∑ m ∈ Finset.range N, r^m • g.innerCoefficient c v a m := rfl
    rw [hsum]
    refine ((hC v a ha0.le).2 r hrt' N).trans ?_
    dsimp only [e,A]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hJK) (norm_nonneg _))
        (by norm_num))
      (pow_le_pow_left₀ (by positivity) hrt N)
      (by positivity) (by positivity)
  have hsM : M*frameConstant^2/(1+a)≤1/2 :=
    (div_le_div_of_nonneg_right hMK (by positivity)).trans hs
  have H := tailPicard_error (w:=r) (V:=V) (g.spatialPotential_continuous c)
    (fun t => g.innerFrame_rhs c v r t) ha0.le had hrd hM
    (fun t ht => hV' t (ha0.le.trans ht.1)) hA
    (fun t ht => hbound t ⟨ha0.le.trans ht.1,ht.2⟩) he _ hseed hsM N d ⟨had,le_rfl⟩
  refine H.trans ?_
  have hq : M*frameConstant^2/(1+a)≤K/a := by
    refine (div_le_div_of_nonneg_right hMK (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left hK ha0
    linarith
  calc
    _ ≤ 2*e+2*A*(K/a)^N := add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)) _
    _ = _ := by dsimp [e,A,a]; ring

end M15.Normalized.ComplexGeometry.LogGeometry
