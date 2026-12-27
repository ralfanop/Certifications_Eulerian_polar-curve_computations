import M15_V607L_FinitePartSeed
import M15_V607L_ActualBridge

/-! The integral finite-part counterterms enter the genuine forward
Volterra transport, with separate Taylor, spatial and Picard errors. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

def regularFrameMap (w : ℂ) (t : ℝ) (z : State) : State :=
  regularFrame w t z.1 z.2

theorem regularFrameMap_sub (w : ℂ) (t : ℝ) (z z' : State) :
    regularFrameMap w t z-regularFrameMap w t z'=regularFrameMap w t (z-z') := by
  apply Prod.ext <;> simp [regularFrameMap,regularFrame] <;> ring

theorem regularFrameMap_bound {w : ℂ} {t : ℝ} (ht : 1≤t) (hwt : ‖w‖*t≤1)
    (z : State) : ‖regularFrameMap w t z‖≤2*frameConstant*(1+t)*‖z‖ := by
  have ht0 : 0≤t := by linarith
  have hfC := zero_le_one.trans frameConstant_ge_one
  have hw : ‖w‖≤1 := (le_mul_of_one_le_right (norm_nonneg _) ht).trans hwt
  have hC := regularC_norm ht0 hwt
  have hS := regularS_norm ht0 hwt
  have hS' : ‖w^2*regularS w t‖≤frameConstant*t := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hw))
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖regularC w t*z.1-regularS w t*z.2‖≤_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul hC (norm_fst_le z) (norm_nonneg _) hfC)
      (mul_le_mul hS (norm_snd_le z) (norm_nonneg _) (by positivity))).trans ?_
    nlinarith [mul_nonneg hfC (mul_nonneg (show 0≤1+t by linarith) (norm_nonneg z))]
  · change ‖-w^2*regularS w t*z.1+regularC w t*z.2‖≤_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (-w^2*regularS w t) z.1,norm_mul (regularC w t) z.2,
      show -w^2*regularS w t=-(w^2*regularS w t) by ring,norm_neg]
    refine (add_le_add (mul_le_mul hS' (norm_fst_le z) (norm_nonneg _) (by positivity))
      (mul_le_mul hC (norm_snd_le z) (norm_nonneg _) hfC)).trans ?_
    nlinarith [mul_nonneg hfC (mul_nonneg (show 0≤1+t by linarith) (norm_nonneg z))]

def parityLift (a b : State) (z : State) : State := z.1 • a+z.2 • b

theorem parityLift_sub (a b z z' : State) :
    parityLift a b z-parityLift a b z'=parityLift a b (z-z') := by
  apply Prod.ext <;> simp [parityLift,smul_eq_mul] <;> ring

theorem parityLift_bound (a b z : State) : ‖parityLift a b z‖≤(‖a‖+‖b‖)*‖z‖ := by
  unfold parityLift
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg a))
    (mul_le_mul_of_nonneg_right (norm_snd_le z) (norm_nonneg b))).trans_eq (by ring)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def finitePartFrameSeed (F : ℕ→ℝ→State) (w : ℂ) (a : ℝ) (N : ℕ) : State :=
  regularFrameMap w a (parityLift (g.zeroEven c a) (g.zeroOdd c a)
    (finitePartCoordinateSum F w a N))

theorem finitePartFrameSeed_error :
    ∃ G : ℝ, 0≤G ∧ ∀ (v : State) (F : ℕ→ℝ→State) (w : ℂ) (a : ℝ),
      1≤a → ‖w‖*a≤1 → ∀ N : ℕ,
        ‖g.innerFrame c v w a-g.finitePartFrameSeed c F w a N‖≤
          G*(1+a)^2*‖g.energyCoordinates c v w a-finitePartCoordinateSum F w a N‖ := by
  obtain ⟨C,hC,h⟩ := g.basis_state_uniform c
  have hfC := zero_le_one.trans frameConstant_ge_one
  refine ⟨4*frameConstant*C,by positivity,fun v F w a ha hwa N => ?_⟩
  have he : g.innerFrame c v w a=regularFrameMap w a (parityLift
      (g.zeroEven c a) (g.zeroOdd c a) (g.energyCoordinates c v w a)) := by
    rw [parityLift,g.energyCoordinates_recover c v w a]
    rfl
  have hE : ‖g.zeroEven c a‖≤C*(1+a) := by
    simpa [zeroEven,evenBasis,evenMom,Prod.norm_def] using h (1,0) 0 a ha (by simp)
  have hO : ‖g.zeroOdd c a‖≤C*(1+a) := by
    simpa [zeroOdd,oddBasis,oddMom,Prod.norm_def] using h (0,1) 0 a ha (by simp)
  let z := g.energyCoordinates c v w a-finitePartCoordinateSum F w a N
  rw [he,finitePartFrameSeed,regularFrameMap_sub,parityLift_sub]
  change ‖regularFrameMap w a (parityLift _ _ z)‖≤_
  refine (regularFrameMap_bound ha hwa _).trans ?_
  refine (mul_le_mul_of_nonneg_left (parityLift_bound _ _ _) (by positivity)).trans ?_
  calc
    _ ≤ 2*frameConstant*(1+a)*((C*(1+a)+C*(1+a))*‖z‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hE hO) (norm_nonneg z)) (by positivity)
    _ = _ := by ring

def finitePartEndpoint (F : ℕ→ℝ→State) (d : ℝ) (N J : ℕ) : State :=
  tailPicard ((1/d:ℝ):ℂ) (g.spatialPotential c) (Real.sqrt d)
    (g.finitePartFrameSeed c F ((1/d:ℝ):ℂ) (Real.sqrt d) N) J d

/-- This is the actual endpoint, not a comparison of two formal series.
The model array is chosen once for each spatial precision p. -/
theorem finitePart_bridge_all_orders (v : State) (p : ℕ) (hp : 0<p) :
    ∃ (F : ℕ→ℝ→State) (C G K T : ℝ) (H : ℕ→ℝ),
      0≤C ∧ 0≤G ∧ 0≤K ∧ 16≤T ∧ (∀ N, 0≤H N) ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ d≥T, ∀ N J : ℕ,
        let a := Real.sqrt d
        ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-g.finitePartEndpoint c F d N J‖≤
          2*G*(1+a)^2*(2*(C*‖v‖*(1+a)^2)*(2/a)^(2*N)+H N/a^p)+
          2*(Real.exp K*‖v‖)*(K/a)^J := by
  obtain ⟨F,C,H,hC,hH,hModel,hseed⟩ := g.finitePart_coordinate_seed c v p hp
  obtain ⟨G,hG,hframe⟩ := g.finitePartFrameSeed_error c
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  obtain ⟨L,hL,hF⟩ := g.innerFrame_uniform c
  let K := max (M*frameConstant^2) L
  have hMK : M*frameConstant^2≤K := le_max_left _ _
  have hLK : L≤K := le_max_right _ _
  have hK : 0≤K := hL.trans hLK
  let T : ℝ := max 16 ((2*K)^2)
  refine ⟨F,C,G,K,T,H,hC,hG,hK,le_max_left _ _,hH,hModel,?_⟩
  intro d hd N J
  dsimp only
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

end M15.Normalized.ComplexGeometry.LogGeometry
