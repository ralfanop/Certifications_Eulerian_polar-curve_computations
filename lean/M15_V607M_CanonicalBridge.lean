import M15_V607M_CanonicalSpatial
import M15_V607L_RadialAccuracy
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem canonical_coordinate_seed (v : State) (p : ℕ) (hp : 0<p) :
    let F := fun m => g.canonicalSpatialModel c v m p
    ∃ (C : ℝ) (H : ℕ→ℝ), 0≤C ∧ (∀ N, 0≤H N) ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ t≥1, ∀ w : ℂ, ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
        ‖g.energyCoordinates c v w t-finitePartCoordinateSum F w t N‖≤
          2*(C*‖v‖*(1+t)^2)*(‖w‖*(1+t))^(2*N)+H N/t^p := by
  obtain ⟨C,hC,hTaylor⟩ := g.energyCoordinate_Taylor_remainder c
  dsimp only
  let F := fun m => g.canonicalSpatialModel c v m p
  have hF (m : ℕ) := g.canonicalSpatialModel_accuracy c v m p hp
  have hh' (m : ℕ) := (hF m).2.2
  choose A hA hbound using hh'
  let H := fun N : ℕ => ∑ m ∈ Finset.range N,A m
  refine ⟨C,H,hC,fun N => Finset.sum_nonneg (fun m _ => hA m),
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

theorem canonical_bridge_all_orders (v : State) (p : ℕ) (hp : 0<p) :
    let F := fun m => g.canonicalSpatialModel c v m p
    ∃ (C G K T : ℝ) (H : ℕ→ℝ),
      0≤C ∧ 0≤G ∧ 0≤K ∧ 16≤T ∧ (∀ N, 0≤H N) ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ d≥T, ∀ N J : ℕ,
        let a := Real.sqrt d
        ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-g.finitePartEndpoint c F d N J‖≤
          2*G*(1+a)^2*(2*(C*‖v‖*(1+a)^2)*(2/a)^(2*N)+H N/a^p)+
          2*(Real.exp K*‖v‖)*(K/a)^J := by
  dsimp only
  let F := fun m => g.canonicalSpatialModel c v m p
  obtain ⟨C,H,hC,hH,hModel,hseed⟩ := g.canonical_coordinate_seed c v p hp
  obtain ⟨G,hG,hframe⟩ := g.finitePartFrameSeed_error c
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  obtain ⟨L,hL,hF⟩ := g.innerFrame_uniform c
  let K := max (M*frameConstant^2) L
  have hMK : M*frameConstant^2≤K := le_max_left _ _
  have hLK : L≤K := le_max_right _ _
  have hK : 0≤K := hL.trans hLK
  let T : ℝ := max 16 ((2*K)^2)
  refine ⟨C,G,K,T,H,hC,hG,hK,le_max_left _ _,hH,hModel,?_⟩
  intro d hd N J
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
  have ha1 : 1≤a := by linarith
  have hasq : a^2=d := Real.sq_sqrt hd0.le
  have had : a≤d := by nlinarith
  have hKa : 2*K≤a := by
    dsimp [a]
    rw [← Real.sqrt_sq (show 0≤2*K by positivity)]
    exact Real.sqrt_le_sqrt ((le_max_right (16:ℝ) ((2*K)^2)).trans hd)
  have hr : ‖r‖=1/d := by
    change ‖((1/d:ℝ):ℂ)‖=1/d
    rw [Complex.norm_real,Real.norm_of_nonneg (one_div_pos.mpr hd0).le]
  have hrd : ‖r‖*d≤1 := by rw [hr]; field_simp [hd0.ne']
  have hra : ‖r‖*a≤1 := (mul_le_mul_of_nonneg_left had (norm_nonneg _)).trans hrd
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
  let e := G*(1+a)^2*(2*(C*‖v‖*(1+a)^2)*(2/a)^(2*N)+H N/a^p)
  have he : 0≤e := by
    have hHN := hH N
    dsimp [e]; positivity
  have he' : ‖g.innerFrame c v r a-g.finitePartFrameSeed c F r a N‖≤e := by
    refine (hframe v F r a ha1 hra N).trans ?_
    refine (mul_le_mul_of_nonneg_left (hseed a ha1 r hrt' N) (by positivity)).trans ?_
    dsimp [e]
    gcongr
  have hsM : M*frameConstant^2/(1+a)≤1/2 :=
    (div_le_div_of_nonneg_right hMK (by positivity)).trans hs
  have Q := tailPicard_error (w:=r) (V:=V) (g.spatialPotential_continuous c)
    (fun t => g.innerFrame_rhs c v r t) ha0.le had hrd hM
    (fun t ht => hV' t (ha0.le.trans ht.1)) hA
    (fun t ht => hbound t ⟨ha0.le.trans ht.1,ht.2⟩) he _ he' hsM J d ⟨had,le_rfl⟩
  refine Q.trans ?_
  have hq : M*frameConstant^2/(1+a)≤K/a := by
    refine (div_le_div_of_nonneg_right hMK (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left hK ha0
    linarith
  calc
    _ ≤ 2*e+2*A*(K/a)^J := add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)) _
    _ = _ := by dsimp [e,A,a]; ring

theorem canonical_endpoint_radial_accuracy (v : State) (s : ℕ) :
    let F := fun m => g.canonicalSpatialModel c v m (2*s+2)
    ∃ (C T : ℝ), 0≤C ∧ 16≤T ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ d≥T, ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-
        g.finitePartEndpoint c F d (s+2) (2*s)‖≤C/d^s := by
  dsimp only
  let F := fun m => g.canonicalSpatialModel c v m (2*s+2)
  obtain ⟨C,G,K,T,H,hC,hG,hK,hT,hH,hmodel,h⟩ :=
    g.canonical_bridge_all_orders c v (2*s+2) (by omega)
  let D := 64*G*C*‖v‖*2^(2*(s+2))+8*G*H (s+2)+2*Real.exp K*‖v‖*K^(2*s)
  have hHN := hH (s+2)
  refine ⟨D,T,by dsimp [D]; positivity,hT,hmodel,fun d hd => ?_⟩
  let a := Real.sqrt d
  have hd0 : 0<d := by linarith [hT.trans hd]
  have ha0 : 0<a := Real.sqrt_pos.2 hd0
  have hasq : a^2=d := Real.sq_sqrt hd0.le
  have ha1 : 1≤a := by
    dsimp [a]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [hT.trans hd])
  have ha2 : (1+a)^2≤4*a^2 := by nlinarith
  have Q := h d hd (s+2) (2*s)
  dsimp only at Q
  refine Q.trans ?_
  change 2*G*(1+a)^2*(2*(C*‖v‖*(1+a)^2)*(2/a)^(2*(s+2))+
    H (s+2)/a^(2*s+2))+2*(Real.exp K*‖v‖)*(K/a)^(2*s)≤_
  calc
    _ ≤ 2*G*(4*a^2)*(2*(C*‖v‖*(4*a^2))*(2/a)^(2*(s+2))+
      H (s+2)/a^(2*s+2))+2*(Real.exp K*‖v‖)*(K/a)^(2*s) := by gcongr
    _ = D/d^s := by
      dsimp [D]
      rw [div_pow,div_pow,show 2*(s+2)=2*s+4 by omega,pow_add,pow_add a]
      rw [← hasq,pow_mul]
      field_simp [ha0.ne']
      <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
