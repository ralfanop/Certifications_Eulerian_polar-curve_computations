import EulerianGrothendieck.JacobiGeneralContourJets20261201
import EulerianGrothendieck.JacobiNormalizedCauchy20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology ENNReal
namespace M12GeneralContourComposition
open M12BilateralJacobi M12JacobiPropagation M12GeneralContourJets
open M12HigherJetSpatialRemoval M12LocalJetCutoff M12RecurrenceAllOrder
open M12AnalyticResolvent M12NormalizedCauchy M12CauchyResolventCoefficients

def polynomialWeight (p : ℕ) (k : ℤ) : ℝ := (1+|(k:ℝ)|)^p

theorem polynomialWeight_nonneg (p : ℕ) (k : ℤ) : 0 ≤ polynomialWeight p k := by
  unfold polynomialWeight
  positivity

theorem polynomialWeight_add (p : ℕ) (k d : ℤ) :
    polynomialWeight p (k+d) ≤ polynomialWeight p k * polynomialWeight p d := by
  unfold polynomialWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have h := abs_add_le (k:ℝ) (d:ℝ)
  nlinarith [mul_nonneg (abs_nonneg (k:ℝ)) (abs_nonneg (d:ℝ))]

def moment (γ : ℝ) (p : ℕ) : ℝ :=
  ∑' d : ℤ, polynomialWeight p d * Real.exp (-γ*|(d:ℝ)|)

theorem moment_nonneg (γ : ℝ) (p : ℕ) : 0 ≤ moment γ p := by
  unfold moment
  exact tsum_nonneg (fun d => mul_nonneg (polynomialWeight_nonneg p d) (Real.exp_nonneg _))

/-- Basis decomposition proves the exact matrix multiplication rule for
every bounded operator, before imposing any localization condition. -/
theorem operator_apply_kernel (T : Op) (x : H) (k : ℤ) :
    T x k = ∑' d : ℤ, entry T k (k+d) * x (k+d) := by
  let ev : H →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun y => y k
        map_add' := by intro a b; rfl
        map_smul' := by intro c y; rfl } 1
      (by
        intro y
        change ‖y k‖ ≤ 1*‖y‖
        simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) y k)
  have h := (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) x).mapL (ev.comp T)
  have he (m : ℤ) :
      (ev.comp T) (lp.single 2 m (x m)) = entry T k m*x m := by
    have hv : (lp.single 2 m (x m) : H) =
        (x m : ℂ) • (lp.single 2 m (1:ℂ) : H) := by
      ext j
      by_cases hj : m=j <;> simp [lp.single_apply,hj,eq_comm]
    rw [hv,map_smul]
    change x m*entry T k m = _
    exact mul_comm _ _
  have hs : HasSum (fun m : ℤ => entry T k m*x m) (T x k) := by
    convert h using 1
    · funext m
      exact (he m).symm
    · rfl
  let e : ℤ ≃ ℤ :=
    { toFun := fun d => k+d
      invFun := fun m => m-k
      left_inv := by intro d; change k+d-k=d; omega
      right_inv := by intro m; change k+(m-k)=m; omega }
  calc
    _ = ∑' m : ℤ, entry T k m*x m := hs.tsum_eq.symm
    _ = _ := by
      first
      | exact (e.tsum_eq (fun m => entry T k m*x m)).symm
      | exact e.tsum_eq (fun m => entry T k m*x m)

def kernelApply (T : Op) (x : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑' d : ℤ, entry T k (k+d)*x (k+d)

theorem kernel_term_bound (T : Op) (x : ℤ → ℂ) (C A γ : ℝ)
    (p : ℕ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hT : ∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (hx : ∀ k, ‖x k‖ ≤ A*polynomialWeight p k) (k d : ℤ) :
    ‖entry T k (k+d)*x (k+d)‖ ≤
      (C*A*polynomialWeight p k)*(polynomialWeight p d*Real.exp (-γ*|(d:ℝ)|)) := by
  have he : |(k:ℝ)-((k+d:ℤ):ℝ)| = |(d:ℝ)| := by
    push_cast
    rw [show (k:ℝ)-((k:ℝ)+(d:ℝ)) = -(d:ℝ) by ring,abs_neg]
  rw [norm_mul]
  calc
    _ ≤ (C*Real.exp (-γ*|(d:ℝ)|))*(A*polynomialWeight p (k+d)) := by
      apply mul_le_mul
      · simpa only [he] using hT k (k+d)
      · exact hx _
      · exact norm_nonneg _
      · positivity
    _ ≤ (C*Real.exp (-γ*|(d:ℝ)|))*(A*(polynomialWeight p k*polynomialWeight p d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polynomialWeight_add p k d) hA)
        (by positivity)
    _ = _ := by ring

/-- Absolute convergence and a weighted bound for a genuine localized
kernel acting on any polynomial-growth sequence. -/
theorem kernelApply_bound (T : Op) (x : ℤ → ℂ) (C A γ : ℝ) (p : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hT : ∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (hx : ∀ k, ‖x k‖ ≤ A*polynomialWeight p k) (k : ℤ) :
    Summable (fun d : ℤ => ‖entry T k (k+d)*x (k+d)‖) ∧
      ‖kernelApply T x k‖ ≤ C*A*moment γ p*polynomialWeight p k := by
  let b : ℤ → ℝ := fun d =>
    (C*A*polynomialWeight p k)*(polynomialWeight p d*Real.exp (-γ*|(d:ℝ)|))
  have hb : Summable b := (lattice_polynomial_exp_summable γ hγ p).mul_left _
  have hn : Summable (fun d : ℤ => ‖entry T k (k+d)*x (k+d)‖) :=
    Summable.of_nonneg_of_le (fun d => norm_nonneg _)
      (kernel_term_bound T x C A γ p hC hA hT hx k) hb
  refine ⟨hn,?_⟩
  unfold kernelApply
  calc
    _ ≤ ∑' d : ℤ, ‖entry T k (k+d)*x (k+d)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' d : ℤ, b d := hn.tsum_le_tsum
      (kernel_term_bound T x C A γ p hC hA hT hx k) hb
    _ = _ := by
      unfold b moment
      rw [tsum_mul_left]
      ring

def bondAction (b : ℤ → ℝ) (x : ℤ → ℂ) (k : ℤ) : ℂ :=
  (b k:ℂ)*x (k-1)+(b (k+1):ℂ)*x (k+1)

def bondConstant (A B : ℝ) (p q : ℕ) : ℝ :=
  A*B*((2:ℝ)^p+2^(p+q))

theorem bondConstant_nonneg (A B : ℝ) (p q : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ bondConstant A B p q := by unfold bondConstant; positivity

theorem bondAction_bound (b : ℤ → ℝ) (x : ℤ → ℂ) (A B : ℝ) (p q : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∀ k, ‖x k‖ ≤ A*polynomialWeight p k)
    (hb : ∀ k, |b k| ≤ B*polynomialWeight q k) (k : ℤ) :
    ‖bondAction b x k‖ ≤ bondConstant A B p q*polynomialWeight (p+q) k := by
  have hprev : polynomialWeight p (k-1) ≤ polynomialWeight p k*2^p := by
    have h := polynomialWeight_add p k (-1)
    norm_num [sub_eq_add_neg,polynomialWeight] at h ⊢ <;> exact h
  have hnext (s : ℕ) : polynomialWeight s (k+1) ≤ polynomialWeight s k*2^s := by
    have h := polynomialWeight_add s k 1
    norm_num [polynomialWeight] at h ⊢ <;> exact h
  have hp : ‖x (k-1)‖ ≤ A*(polynomialWeight p k*2^p) :=
    (hx _).trans (mul_le_mul_of_nonneg_left hprev hA)
  have hn : ‖x (k+1)‖ ≤ A*(polynomialWeight p k*2^p) :=
    (hx _).trans (mul_le_mul_of_nonneg_left (hnext p) hA)
  have hbn : |b (k+1)| ≤ B*(polynomialWeight q k*2^q) :=
    (hb _).trans (mul_le_mul_of_nonneg_left (hnext q) hB)
  unfold bondAction
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ (B*polynomialWeight q k)*(A*(polynomialWeight p k*2^p))+
          (B*(polynomialWeight q k*2^q))*(A*(polynomialWeight p k*2^p)) := by
      exact add_le_add (mul_le_mul (hb k) hp (norm_nonneg _) (by
        exact mul_nonneg hB (polynomialWeight_nonneg _ _)))
        (mul_le_mul hbn hn (norm_nonneg _) (by
          exact mul_nonneg hB (mul_nonneg (polynomialWeight_nonneg _ _) (by positivity))))
    _ = _ := by unfold bondConstant polynomialWeight; rw [pow_add, pow_add]; ring

def cutoffChain (T : Op) (jet : ℕ → ℕ → ℝ) (R : ℕ) : List ℕ → Op
  | [] => T
  | q::qs => T*(jetOperator jet q R*cutoffChain T jet R qs)

def fullChain (T : Op) (jet : ℕ → ℕ → ℝ) (l : ℤ) : List ℕ → ℤ → ℂ
  | [] => fun k => entry T k l
  | q::qs => kernelApply T (bondAction (localBond jet q) (fullChain T jet l qs))

theorem cutoffChain_cons (T : Op) (jet : ℕ → ℕ → ℝ) (R q : ℕ) (qs : List ℕ)
    (k l : ℤ) :
    entry (cutoffChain T jet R (q::qs)) k l =
      kernelApply T (bondAction (cutoffJet jet q R)
        (fun m => entry (cutoffChain T jet R qs) m l)) k := by
  change T (jetOperator jet q R (cutoffChain T jet R qs (lp.single 2 l 1))) k = _
  rw [operator_apply_kernel]
  unfold kernelApply
  apply tsum_congr
  intro d
  rw [jetOperator_apply]
  rfl

/-- Uniform polynomial envelope for an arbitrary finite ordered chain,
with a constant independent of the spatial truncation. -/
theorem cutoffChain_uniform (T : Op) (jet : ℕ → ℕ → ℝ) (C γ : ℝ)
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (hT : ∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (qs : List ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℕ) (k l : ℤ),
      ‖entry (cutoffChain T jet R qs) k l‖ ≤ A*polynomialWeight qs.sum k := by
  induction qs with
  | nil =>
    refine ⟨C,hC,?_⟩
    intro R k l
    simp only [cutoffChain,List.sum_nil,polynomialWeight,pow_zero,mul_one]
    apply (hT k l).trans
    have he : Real.exp (-γ*|(k:ℝ)-l|) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hγ.le (abs_nonneg ((k:ℝ)-l))])
    simpa using mul_le_mul_of_nonneg_left he hC
  | cons q qs ih =>
    obtain ⟨A,hA,ha⟩ := ih
    let B := bondConstant A (jetGrowth jet q) qs.sum q
    have hB : 0 ≤ B := bondConstant_nonneg _ _ _ _ hA (jetGrowth_nonneg _ _)
    refine ⟨C*B*moment γ (qs.sum+q),mul_nonneg (mul_nonneg hC hB) (moment_nonneg _ _),?_⟩
    intro R k l
    rw [cutoffChain_cons]
    have hb := bondAction_bound (cutoffJet jet q R)
      (fun m => entry (cutoffChain T jet R qs) m l)
      A (jetGrowth jet q) qs.sum q hA (jetGrowth_nonneg _ _) (fun m => ha R m l)
      (cutoffJet_polynomial_growth jet q R)
    have h := (kernelApply_bound T _ C B γ (qs.sum+q) hC hB hγ hT hb k).2
    simpa [List.sum_cons, Nat.add_comm q qs.sum] using h

/-- Removal of every spatial cutoff in an arbitrary ordered product of
localized resolvents with literal polynomial bond jets. -/
theorem cutoffChain_limit (T : Op) (jet : ℕ → ℕ → ℝ) (C γ : ℝ)
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (hT : ∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (qs : List ℕ) (l : ℤ) :
    ∀ k : ℤ, Tendsto (fun R : ℕ => entry (cutoffChain T jet R qs) k l) atTop
      (𝓝 (fullChain T jet l qs k)) := by
  induction qs with
  | nil => intro k; exact tendsto_const_nhds
  | cons q qs ih =>
    intro k
    obtain ⟨A,hA,ha⟩ := cutoffChain_uniform T jet C γ hC hγ hT qs
    let B := bondConstant A (jetGrowth jet q) qs.sum q
    have hB : 0 ≤ B := bondConstant_nonneg _ _ _ _ hA (jetGrowth_nonneg _ _)
    let p := qs.sum+q
    let x := fun R : ℕ => bondAction (cutoffJet jet q R)
      (fun m => entry (cutoffChain T jet R qs) m l)
    let y := bondAction (localBond jet q) (fullChain T jet l qs)
    have hx (R : ℕ) : ∀ m, ‖x R m‖ ≤ B*polynomialWeight p m :=
      bondAction_bound _ _ _ _ _ _ hA (jetGrowth_nonneg _ _) (fun m => ha R m l)
        (cutoffJet_polynomial_growth jet q R)
    have ht (m : ℤ) : Tendsto (fun R : ℕ => x R m) atTop (𝓝 (y m)) := by
      unfold x y bondAction
      exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (cutoff_bond_limit jet q m)).mul (ih (m-1))).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (cutoff_bond_limit jet q (m+1))).mul (ih (m+1))))
    simp_rw [cutoffChain_cons]
    change Tendsto (fun R : ℕ => kernelApply T (x R) k) atTop (𝓝 (kernelApply T y k))
    unfold kernelApply
    let b : ℤ → ℝ := fun d =>
      (C*B*polynomialWeight p k)*(polynomialWeight p d*Real.exp (-γ*|(d:ℝ)|))
    have hb : Summable b := (lattice_polynomial_exp_summable γ hγ p).mul_left _
    apply tendsto_tsum_of_dominated_convergence hb
    · intro d
      exact (ht (k+d)).const_mul _
    · exact Eventually.of_forall (fun R d => kernel_term_bound T (x R) C B γ p hC hB hT (hx R) k d)

/-- The preceding limit is for the actual resolvent at every spectral
parameter in the resolvent set, not just outside the unit disk. -/
theorem actual_resolvent_chain_limit (u : Bonds) (z : ℂ)
    (hz : z ∈ resolventSet ℂ (J u)) (C : ℝ)
    (hC : ‖resolvent (J u) z‖ ≤ C) (jet : ℕ → ℕ → ℝ)
    (qs : List ℕ) (k l : ℤ) :
    Tendsto (fun R : ℕ => entry (cutoffChain (resolvent (J u) z) jet R qs) k l) atTop
      (𝓝 (fullChain (resolvent (J u) z) jet l qs k)) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans hC
  obtain ⟨γ,hγ,h⟩ := uniform_resolvent_entry_decay C hc
  have hi := resolvent_inverse_equations (J u) z hz
  exact cutoffChain_limit _ _ (2*C) γ (by positivity) hγ
    (h u _ z hC hi.1 hi.2) qs l k

/-- Each occurrence of the actual bond difference contributes a factor
h, without estimating its global operator norm by h. The constant
is independent of h and of the actual bounded tridiagonal difference. -/
theorem iterated_difference_uniform (C γ B : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hB : 0 ≤ B) (q N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T U V : Op) (b : ℤ → ℝ) (h : ℝ), 0 ≤ h →
      (∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|)) →
      ‖U‖ ≤ C →
      (∀ (x : H) (k : ℤ), V x k = bondAction b (fun m => x m) k) →
      (∀ k, |b k| ≤ h*B*polynomialWeight q k) →
      ∀ k l : ℤ, ‖entry ((T*V)^N*U) k l‖ ≤ h^N*D*polynomialWeight (N*q) k := by
  induction N with
  | zero =>
    refine ⟨C,hC,?_⟩
    intro T U V b h hh hT hU hV hb k l
    simpa [polynomialWeight] using (entry_norm_le U k l).trans hU
  | succ N ih =>
    obtain ⟨D,hD,hi⟩ := ih
    let p := N*q
    let E := bondConstant D B p q
    have hE : 0 ≤ E := bondConstant_nonneg _ _ _ _ hD hB
    refine ⟨C*E*moment γ (p+q),mul_nonneg (mul_nonneg hC hE) (moment_nonneg _ _),?_⟩
    intro T U V b h hh hT hU hV hb k l
    let x : H := ((T*V)^N*U) (lp.single 2 l 1)
    have hx : ∀ m, ‖x m‖ ≤ (h^N*D)*polynomialWeight p m :=
      fun m => hi T U V b h hh hT hU hV hb m l
    have hy := bondAction_bound b (fun m => x m) (h^N*D) (h*B) p q
      (by positivity) (by positivity) hx hb
    have hye (m : ℤ) : ‖V x m‖ ≤ (h^(N+1)*E)*polynomialWeight (p+q) m := by
      rw [hV]
      calc
        _ ≤ _ := hy m
        _ = _ := by unfold E bondConstant; rw [pow_succ]; ring
    have hk := (kernelApply_bound T (fun m => V x m) C (h^(N+1)*E) γ
      (p+q) hC (by positivity) hγ hT hye k).2
    have he : (T*V)^(N+1)*U = T*(V*((T*V)^N*U)) := by
      rw [pow_succ']
      simp only [mul_assoc]
    rw [he]
    change ‖T (V x) k‖ ≤ _
    rw [operator_apply_kernel]
    change ‖kernelApply T (fun m => V x m) k‖ ≤ _
    calc
      _ ≤ _ := hk
      _ = _ := by
        rw [Nat.succ_mul]
        change _ = h^(N+1)*(C*E*moment γ (p+q))*polynomialWeight (p+q) k
        ring

/-- The exact iterated remainder for two actual Jacobi resolvents on
the general spectral set, using the bondwise O(h) estimate. -/
theorem actual_resolvent_remainder_uniform (C B : ℝ) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (q N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u v : Bonds) (z : ℂ) (h : ℝ),
      0 ≤ h →
      z ∈ resolventSet ℂ (J u) → z ∈ resolventSet ℂ (J v) →
      ‖resolvent (J u) z‖ ≤ C → ‖resolvent (J v) z‖ ≤ C →
      (∀ k : ℤ, |v.1 k-u.1 k| ≤ h*B*polynomialWeight q k) →
      ∀ k l : ℤ,
        ‖entry (resolvent (J v) z) k l -
          ∑ n ∈ range N, entry (((resolvent (J u) z*(J v-J u))^n)*
            resolvent (J u) z) k l‖ ≤ h^N*D*polynomialWeight (N*q) k := by
  obtain ⟨γ,hγ,hdec⟩ := uniform_resolvent_entry_decay C hC
  obtain ⟨D,hD,hr⟩ := iterated_difference_uniform (2*C) γ B (by positivity) hγ hB q N
  refine ⟨D,hD,?_⟩
  intro u v z h hh hzu hzv hnu hnv hb k l
  let T := resolvent (J u) z
  let U := resolvent (J v) z
  let V := J v-J u
  let b := fun m : ℤ => v.1 m-u.1 m
  have hi := resolvent_inverse_equations (J u) z hzu
  have hj := resolvent_inverse_equations (J v) z hzv
  have hV (x : H) (m : ℤ) : V x m = bondAction b (fun i => x i) m := by
    change J v x m-J u x m = _
    rw [J_apply,J_apply]
    unfold bondAction b
    push_cast
    ring
  have h1 : (z • (1:Op)-(J u+(1:ℂ) • V))*U=1 := by
    rw [one_smul,show J u+V=J v by unfold V; abel]
    exact hj.1
  have he := resolvent_entry_expansion (J u) V T U z 1 hi.2 h1 N k l
  simp only [one_pow,one_mul] at he
  change ‖entry U k l-∑ n ∈ range N, entry ((T*V)^n*T) k l‖ ≤ _
  rw [he,add_sub_cancel_left]
  exact hr T U V b h hh (hdec u T z hnu hi.1 hi.2)
    (hnv.trans (by linarith)) hV hb k l

/-- Holomorphic dependence on the spectral parameter on the full
resolvent set. -/
theorem actual_resolvent_holomorphic (A : Op) (z : ℂ)
    (hz : z ∈ resolventSet ℂ A) : AnalyticAt ℂ (fun w : ℂ => resolvent A w) z := by
  let F : ℂ → Op := fun w => w • (1:Op)-A
  have hF : AnalyticAt ℂ F z := (analyticAt_id.smul analyticAt_const).sub analyticAt_const
  have hu : IsUnit (F z) := by
    unfold F
    rw [← Algebra.algebraMap_eq_smul_one]
    exact hz
  have hi : AnalyticAt ℂ Ring.inverse (F z) := analyticOnNhd_inverse (𝕜 := ℂ) (F z) hu
  simpa only [Function.comp_def,F,resolvent,Algebra.algebraMap_eq_smul_one] using hi.comp hF

theorem actual_jet_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ)
    (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) :
    AnalyticAt ℂ (fun e : ℂ => resolvent (jetFamily (J u) jet R N e) z) 0 := by
  let F : ℂ → Op := fun e => z • (1:Op)-jetFamily (J u) jet R N e
  have hF : AnalyticAt ℂ F 0 :=
    analyticAt_const.sub (jetFamily_analytic (J u) jet R N 0)
  have hu : IsUnit (F 0) := by
    unfold F
    rw [jetFamily_zero,← Algebra.algebraMap_eq_smul_one]
    exact hz
  have hi : AnalyticAt ℂ Ring.inverse (F 0) := analyticOnNhd_inverse (𝕜 := ℂ) (F 0) hu
  simpa only [Function.comp_def,F,resolvent,Algebra.algebraMap_eq_smul_one] using hi.comp hF

theorem actual_chain_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ)
    (qs : List ℕ) (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) :
    AnalyticAt ℂ (fun w : ℂ => cutoffChain (resolvent (J u) w) jet R qs) z := by
  induction qs with
  | nil => exact actual_resolvent_holomorphic (J u) z hz
  | cons q qs ih =>
    exact (actual_resolvent_holomorphic (J u) z hz).mul (analyticAt_const.mul ih)

theorem actual_chain_entry_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ)
    (qs : List ℕ) (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) (k l : ℤ) :
    AnalyticAt ℂ (fun w : ℂ => entry (cutoffChain (resolvent (J u) w) jet R qs) k l) z :=
  ((entryMap k l).analyticAt _).comp (actual_chain_holomorphic u jet R qs z hz)

end M12GeneralContourComposition
#print axioms M12GeneralContourComposition.polynomialWeight_nonneg
#print axioms M12GeneralContourComposition.polynomialWeight_add
#print axioms M12GeneralContourComposition.moment_nonneg
#print axioms M12GeneralContourComposition.operator_apply_kernel
#print axioms M12GeneralContourComposition.kernel_term_bound
#print axioms M12GeneralContourComposition.kernelApply_bound
#print axioms M12GeneralContourComposition.bondConstant_nonneg
#print axioms M12GeneralContourComposition.bondAction_bound
#print axioms M12GeneralContourComposition.cutoffChain_cons
#print axioms M12GeneralContourComposition.cutoffChain_uniform
#print axioms M12GeneralContourComposition.cutoffChain_limit
#print axioms M12GeneralContourComposition.actual_resolvent_chain_limit
#print axioms M12GeneralContourComposition.iterated_difference_uniform
#print axioms M12GeneralContourComposition.actual_resolvent_remainder_uniform
#print axioms M12GeneralContourComposition.actual_resolvent_holomorphic
#print axioms M12GeneralContourComposition.actual_jet_holomorphic
#print axioms M12GeneralContourComposition.actual_chain_holomorphic
#print axioms M12GeneralContourComposition.actual_chain_entry_holomorphic
