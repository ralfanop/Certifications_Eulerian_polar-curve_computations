import EulerianGrothendieck.JacobiGeneralCauchyDeformation20261201
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology ENNReal
namespace M12UniformContourLimit
open M12BilateralJacobi M12JacobiPropagation M12GeneralContourComposition
open M12GeneralContourJets M12HigherJetSpatialRemoval M12LocalJetCutoff
open M12RecurrenceAllOrder M12AnalyticResolvent M12NormalizedCauchy
open M12GeneralCauchyDeformation

theorem uniform_add {α : Type*} {S : Set α}
    {F G : ℕ → α → ℂ} {f g : α → ℂ}
    (hF : TendstoUniformlyOn F f atTop S)
    (hG : TendstoUniformlyOn G g atTop S) :
    TendstoUniformlyOn (fun R z => F R z+G R z) (fun z => f z+g z) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF (ε/2) (by positivity),hG (ε/2) (by positivity)] with R h1 h2
  intro z hz
  have h1' := h1 z hz
  have h2' := h2 z hz
  rw [dist_eq_norm] at h1' h2' ⊢
  rw [show f z+g z-(F R z+G R z) = (f z-F R z)+(g z-G R z) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem uniform_finset_sum {α β : Type*} {S : Set α} (T : Finset β)
    (F : β → ℕ → α → ℂ) (f : β → α → ℂ)
    (h : ∀ i ∈ T, TendstoUniformlyOn (F i) (f i) atTop S) :
    TendstoUniformlyOn (fun R z => ∑ i ∈ T, F i R z) (fun z => ∑ i ∈ T, f i z) atTop S := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun R z hz => by simpa using hε)
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact uniform_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem uniform_mul_left_of_bound {α : Type*} {S : Set α}
    {F : ℕ → α → ℂ} {f a : α → ℂ} (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ z ∈ S, ‖a z‖ ≤ A)
    (hF : TendstoUniformlyOn F f atTop S) :
    TendstoUniformlyOn (fun R z => a z*F R z) (fun z => a z*f z) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  have hp : 0 < A+1 := by linarith
  filter_upwards [hF (ε/(A+1)) (div_pos hε hp)] with R h
  intro z hz
  have hh := h z hz
  rw [dist_eq_norm] at hh ⊢
  rw [← mul_sub,norm_mul]
  calc
    _ ≤ A*‖f z-F R z‖ := mul_le_mul_of_nonneg_right (ha z hz) (norm_nonneg _)
    _ ≤ (A+1)*‖f z-F R z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (A+1)*(ε/(A+1)) := mul_lt_mul_of_pos_left hh hp
    _ = ε := by field_simp

/-- Uniform Tannery theorem, with the same explicit tail argument as the
pointwise theorem in Mathlib. One summable majorant controls the entire set. -/
theorem uniform_tsum_limit {α : Type*} (S : Set α)
    (F : ℕ → α → ℤ → ℂ) (f : α → ℤ → ℂ) (b : ℤ → ℝ)
    (hb : Summable b)
    (hF : ∀ R z, z ∈ S → ∀ i, ‖F R z i‖ ≤ b i)
    (hconv : ∀ i, TendstoUniformlyOn (fun R z => F R z i) (fun z => f z i) atTop S) :
    TendstoUniformlyOn (fun R z => ∑' i, F R z i) (fun z => ∑' i, f z i) atTop S := by
  have hg (z : α) (hz : z ∈ S) (i : ℤ) : ‖f z i‖ ≤ b i :=
    le_of_tendsto ((hconv i).tendsto_at hz).norm (Eventually.of_forall fun R => hF R z hz i)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hs := hb.hasSum
  rw [HasSum,Metric.tendsto_nhds] at hs
  obtain ⟨T,hT⟩ : ∃ T : Finset ℤ,
      dist (∑ i ∈ T, b i) (∑' i, b i) < ε/3 :=
    Eventually.exists (hs (ε/3) (by positivity))
  have he : (∑' i : (Tᶜ : Set ℤ), b i) = (∑' i, b i)-∑ i ∈ T, b i := by
    rw [← hb.sum_add_tsum_compl (s:=T)]
    abel
  have htail : (∑' i : (Tᶜ : Set ℤ), b i) < ε/3 := by
    calc
      _ ≤ ‖∑' i : (Tᶜ : Set ℤ), b i‖ := Real.le_norm_self _
      _ = ‖(∑' i, b i)-∑ i ∈ T, b i‖ := congrArg norm he
      _ < _ := by rwa [dist_eq_norm,norm_sub_rev] at hT
  have hfin := uniform_finset_sum T (fun i R z => F R z i) (fun i z => f z i)
    (fun i _ => hconv i)
  rw [Metric.tendstoUniformlyOn_iff] at hfin
  filter_upwards [hfin (ε/3) (by positivity)] with R hR
  intro z hz
  have hsumF : Summable (fun i => ‖F R z i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (hF R z hz) hb
  have hsumf : Summable (fun i => ‖f z i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (hg z hz) hb
  rw [dist_comm,dist_eq_norm,← hsumF.of_norm.tsum_sub hsumf.of_norm,
    ← (hsumF.of_norm.sub hsumf.of_norm).sum_add_tsum_compl (s:=T),
    (by ring : ε=ε/3+(ε/3+ε/3))]
  refine (norm_add_le _ _).trans_lt (add_lt_add ?_ ?_)
  · have h := hR z hz
    rw [dist_eq_norm,norm_sub_rev] at h
    simpa only [Finset.sum_sub_distrib] using h
  · rw [(hsumF.subtype _).of_norm.tsum_sub (hsumf.subtype _).of_norm]
    refine (norm_sub_le _ _).trans_lt (add_lt_add ?_ ?_)
    · refine ((norm_tsum_le_tsum_norm (hsumF.subtype _)).trans ?_).trans_lt htail
      exact (hsumF.subtype _).tsum_le_tsum (fun i => hF R z hz i) (hb.subtype _)
    · refine ((norm_tsum_le_tsum_norm (hsumf.subtype _)).trans ?_).trans_lt htail
      exact (hsumf.subtype _).tsum_le_tsum (fun i => hg z hz i) (hb.subtype _)

theorem cutoff_bond_eventually_exact (jet : ℕ → ℕ → ℝ) (q : ℕ) (m : ℤ) :
    ∀ᶠ R : ℕ in atTop, cutoffJet jet q R m = localBond jet q m := by
  filter_upwards [eventually_ge_atTop m.natAbs] with R hR
  have hl : -m ≤ ((-m).natAbs:ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hl
  have hr : m ≤ (m.natAbs:ℤ) := Int.le_natAbs
  have hm : m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simp [cutoffJet,hm]

/-- Uniform removal of one literal bond jet between actual localized
resolvent kernels and any uniformly polynomial-bounded family. -/
theorem uniform_jet_insertion {α : Type*} (S : Set α) (T : α → Op)
    (jet : ℕ → ℕ → ℝ) (q p : ℕ) (C A γ : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hT : ∀ z ∈ S, ∀ k l : ℤ, ‖entry (T z) k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (X : ℕ → α → ℤ → ℂ) (x : α → ℤ → ℂ)
    (hX : ∀ R z, z ∈ S → ∀ k, ‖X R z k‖ ≤ A*polynomialWeight p k)
    (hx : ∀ k, TendstoUniformlyOn (fun R z => X R z k) (fun z => x z k) atTop S)
    (k : ℤ) :
    TendstoUniformlyOn
      (fun R z => kernelApply (T z) (bondAction (cutoffJet jet q R) (X R z)) k)
      (fun z => kernelApply (T z) (bondAction (localBond jet q) (x z)) k) atTop S := by
  let B := bondConstant A (jetGrowth jet q) p q
  have hB : 0 ≤ B := bondConstant_nonneg _ _ _ _ hA (jetGrowth_nonneg _ _)
  let b : ℤ → ℝ := fun d =>
    (C*B*polynomialWeight (p+q) k)*(polynomialWeight (p+q) d*Real.exp (-γ*|(d:ℝ)|))
  have hb : Summable b := (lattice_polynomial_exp_summable γ hγ (p+q)).mul_left _
  let Y := fun R z => bondAction (cutoffJet jet q R) (X R z)
  let y := fun z => bondAction (localBond jet q) (x z)
  have hY (R : ℕ) (z : α) (hz : z ∈ S) : ∀ m, ‖Y R z m‖ ≤ B*polynomialWeight (p+q) m :=
    bondAction_bound _ _ _ _ _ _ hA (jetGrowth_nonneg _ _) (hX R z hz)
      (cutoffJet_polynomial_growth jet q R)
  have hy (m : ℤ) : TendstoUniformlyOn (fun R z => Y R z m) (fun z => y z m) atTop S := by
    have hl : TendstoUniformlyOn
        (fun R z => (localBond jet q m:ℂ)*X R z (m-1))
        (fun z => (localBond jet q m:ℂ)*x z (m-1)) atTop S :=
      uniform_mul_left_of_bound |localBond jet q m| (abs_nonneg _)
        (fun z hz => by rw [Complex.norm_real,Real.norm_eq_abs]) (hx (m-1))
    have hr : TendstoUniformlyOn
        (fun R z => (localBond jet q (m+1):ℂ)*X R z (m+1))
        (fun z => (localBond jet q (m+1):ℂ)*x z (m+1)) atTop S :=
      uniform_mul_left_of_bound |localBond jet q (m+1)| (abs_nonneg _)
        (fun z hz => by rw [Complex.norm_real,Real.norm_eq_abs]) (hx (m+1))
    have h := uniform_add hl hr
    apply h.congr
    filter_upwards [cutoff_bond_eventually_exact jet q m,
      cutoff_bond_eventually_exact jet q (m+1)] with R hm hn
    intro z hz
    simp [Y,bondAction,hm,hn]
  unfold kernelApply
  change TendstoUniformlyOn (fun R z => ∑' d : ℤ, entry (T z) k (k+d)*Y R z (k+d))
    (fun z => ∑' d : ℤ, entry (T z) k (k+d)*y z (k+d)) atTop S
  apply uniform_tsum_limit S _ _ b hb
  · exact fun R z hz d => kernel_term_bound (T z) (Y R z) C B γ (p+q) hC hB
      (hT z hz) (hY R z hz) k d
  · intro d
    apply uniform_mul_left_of_bound C hC _ (hy (k+d))
    intro z hz
    apply (hT z hz k (k+d)).trans
    have he : Real.exp (-γ*|(k:ℝ)-((k+d:ℤ):ℝ)|) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hγ.le (abs_nonneg ((k:ℝ)-((k+d:ℤ):ℝ)))])
    simpa using mul_le_mul_of_nonneg_left he hC

theorem jet_product_entry (T U : Op) (jet : ℕ → ℕ → ℝ) (q R : ℕ) (k l : ℤ) :
    entry (T*(jetOperator jet q R*U)) k l =
      kernelApply T (bondAction (cutoffJet jet q R) (fun m => entry U m l)) k := by
  change T (jetOperator jet q R (U (lp.single 2 l 1))) k = _
  rw [operator_apply_kernel]
  unfold kernelApply
  apply tsum_congr
  intro d
  rw [jetOperator_apply]
  rfl

/-- A single polynomial bound controls every operator with the given
localization rate, uniformly in its spectral parameter and cutoff. -/
theorem cutoffChain_uniform_family (jet : ℕ → ℕ → ℝ) (C γ : ℝ)
    (hC : 0 ≤ C) (hγ : 0 < γ) (qs : List ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : Op,
      (∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|)) →
      ∀ (R : ℕ) (k l : ℤ),
        ‖entry (cutoffChain T jet R qs) k l‖ ≤ A*polynomialWeight qs.sum k := by
  induction qs with
  | nil =>
    refine ⟨C,hC,?_⟩
    intro T hT R k l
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
    intro T hT R k l
    rw [cutoffChain_cons]
    have hb := bondAction_bound (cutoffJet jet q R)
      (fun m => entry (cutoffChain T jet R qs) m l)
      A (jetGrowth jet q) qs.sum q hA (jetGrowth_nonneg _ _) (fun m => ha T hT R m l)
      (cutoffJet_polynomial_growth jet q R)
    have h := (kernelApply_bound T _ C B γ (qs.sum+q) hC hB hγ hT hb k).2
    simpa [List.sum_cons, Nat.add_comm q qs.sum] using h

theorem cutoffChain_uniform_limit {α : Type*} (S : Set α) (T : α → Op)
    (jet : ℕ → ℕ → ℝ) (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hT : ∀ z ∈ S, ∀ k l : ℤ, ‖entry (T z) k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (qs : List ℕ) (l : ℤ) :
    ∀ k : ℤ, TendstoUniformlyOn
      (fun R z => entry (cutoffChain (T z) jet R qs) k l)
      (fun z => fullChain (T z) jet l qs k) atTop S := by
  induction qs with
  | nil =>
    intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun R z hz => by simpa [cutoffChain,fullChain] using hε)
  | cons q qs ih =>
    intro k
    obtain ⟨A,hA,ha⟩ := cutoffChain_uniform_family jet C γ hC hγ qs
    simp_rw [cutoffChain_cons]
    change TendstoUniformlyOn
      (fun R z => kernelApply (T z) (bondAction (cutoffJet jet q R)
        (fun m => entry (cutoffChain (T z) jet R qs) m l)) k)
      (fun z => kernelApply (T z) (bondAction (localBond jet q)
        (fullChain (T z) jet l qs)) k) atTop S
    exact uniform_jet_insertion S T jet q qs.sum C A γ hC hA hγ hT _ _
      (fun R z hz m => ha (T z) (hT z hz) R m l) ih k

def fullCoefficient (T : Op) (jet : ℕ → ℕ → ℝ) (l : ℤ) : ℕ → ℤ → ℂ
  | 0 => fun k => entry T k l
  | n+1 => fun k => ∑ q : Fin (n+1),
      kernelApply T (bondAction (localBond jet (q.val+1))
        (fullCoefficient T jet l (n-q.val))) k
termination_by n => n
decreasing_by omega

theorem fullCoefficient_zero (T : Op) (jet : ℕ → ℕ → ℝ) (k l : ℤ) :
    fullCoefficient T jet l 0 k = entry T k l := by rw [fullCoefficient]

theorem fullCoefficient_succ (T : Op) (jet : ℕ → ℕ → ℝ) (n : ℕ) (k l : ℤ) :
    fullCoefficient T jet l (n+1) k =
      ∑ q : Fin (n+1), kernelApply T (bondAction (localBond jet (q.val+1))
        (fullCoefficient T jet l (n-q.val))) k := by rw [fullCoefficient]

theorem cutoffCoefficient_succ_entry (T : Op) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (k l : ℤ) :
    entry (resolventCoeff T (fun q => jetOperator jet q R) (n+1)) k l =
      ∑ q : Fin (n+1), kernelApply T (bondAction (cutoffJet jet (q.val+1) R)
        (fun m => entry (resolventCoeff T (fun i => jetOperator jet i R) (n-q.val)) m l)) k := by
  rw [resolventCoeff_succ,Finset.mul_sum,← entryMap_apply,map_sum]
  simp only [entryMap_apply,jet_product_entry]

/-- A cutoff-independent bound for the full noncommutative recursion,
not just for a preselected product of jet operators. -/
theorem cutoffCoefficient_uniform (jet : ℕ → ℕ → ℝ) (C γ : ℝ)
    (hC : 0 ≤ C) (hγ : 0 < γ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : Op,
      (∀ k l : ℤ, ‖entry T k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|)) →
      ∀ (R : ℕ) (k l : ℤ),
        ‖entry (resolventCoeff T (fun q => jetOperator jet q R) n) k l‖ ≤ A*polynomialWeight n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨C,hC,?_⟩
      intro T hT R k l
      simp only [resolventCoeff_zero,polynomialWeight,pow_zero,mul_one]
      apply (hT k l).trans
      have he : Real.exp (-γ*|(k:ℝ)-l|) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hγ.le (abs_nonneg ((k:ℝ)-l))])
      simpa using mul_le_mul_of_nonneg_left he hC
    | succ n =>
      classical
      have hs (q : Fin (n+1)) := ih (n-q.val) (by omega)
      choose A hA ha using hs
      let B := fun q : Fin (n+1) => bondConstant (A q) (jetGrowth jet (q.val+1)) (n-q.val) (q.val+1)
      have hB (q : Fin (n+1)) : 0 ≤ B q :=
        bondConstant_nonneg _ _ _ _ (hA q) (jetGrowth_nonneg _ _)
      let D := fun q : Fin (n+1) => C*B q*moment γ (n+1)
      have hD (q : Fin (n+1)) : 0 ≤ D q :=
        mul_nonneg (mul_nonneg hC (hB q)) (moment_nonneg _ _)
      refine ⟨∑ q : Fin (n+1), D q,Finset.sum_nonneg (fun q _ => hD q),?_⟩
      intro T hT R k l
      rw [cutoffCoefficient_succ_entry]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro q hq
      have he : n-q.val+(q.val+1)=n+1 := by have := q.isLt; omega
      have hb := bondAction_bound (cutoffJet jet (q.val+1) R)
        (fun m => entry (resolventCoeff T (fun i => jetOperator jet i R) (n-q.val)) m l)
        (A q) (jetGrowth jet (q.val+1)) (n-q.val) (q.val+1)
        (hA q) (jetGrowth_nonneg _ _) (fun m => ha q T hT R m l)
        (cutoffJet_polynomial_growth jet (q.val+1) R)
      have hb' : ∀ m, ‖bondAction (cutoffJet jet (q.val+1) R)
          (fun j => entry (resolventCoeff T (fun i => jetOperator jet i R) (n-q.val)) j l) m‖ ≤
          B q*polynomialWeight (n+1) m := by intro m; simpa only [he] using hb m
      exact (kernelApply_bound T _ C (B q) γ (n+1) hC (hB q) hγ hT hb' k).2

/-- The actual Taylor coefficients converge on every set with a uniform
resolvent bound. This closes the cutoff limit for the entire recursion. -/
theorem cutoffCoefficient_uniform_limit {α : Type*} (S : Set α) (T : α → Op)
    (jet : ℕ → ℕ → ℝ) (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hT : ∀ z ∈ S, ∀ k l : ℤ, ‖entry (T z) k l‖ ≤ C*Real.exp (-γ*|(k:ℝ)-l|))
    (n : ℕ) (l : ℤ) :
    ∀ k : ℤ, TendstoUniformlyOn
      (fun R z => entry (resolventCoeff (T z) (fun q => jetOperator jet q R) n) k l)
      (fun z => fullCoefficient (T z) jet l n k) atTop S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro k
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall (fun R z hz => by
        simpa [resolventCoeff_zero,fullCoefficient_zero] using hε)
    | succ n =>
      intro k
      simp_rw [cutoffCoefficient_succ_entry,fullCoefficient_succ]
      apply uniform_finset_sum
      intro q hq
      obtain ⟨A,hA,ha⟩ := cutoffCoefficient_uniform jet C γ hC hγ (n-q.val)
      exact uniform_jet_insertion S T jet (q.val+1) (n-q.val) C A γ hC hA hγ hT _ _
        (fun R z hz m => ha (T z) (hT z hz) R m l) (ih (n-q.val) (by omega)) k

theorem actual_coefficient_uniform_on (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (n : ℕ) (k l : ℤ) (S : Set ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hS : S ⊆ resolventSet ℂ (J u))
    (hbound : ∀ z ∈ S, ‖resolvent (J u) z‖ ≤ C) :
    TendstoUniformlyOn
      (fun R z => entry (resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n) k l)
      (fun z => fullCoefficient (resolvent (J u) z) jet l n k) atTop S := by
  obtain ⟨γ,hγ,hd⟩ := uniform_resolvent_entry_decay C hC
  have hT (z : ℂ) (hz : z ∈ S) :=
    hd u (resolvent (J u) z) z (hbound z hz)
      (resolvent_inverse_equations _ _ (hS hz)).1
      (resolvent_inverse_equations _ _ (hS hz)).2
  exact cutoffCoefficient_uniform_limit S (fun z => resolvent (J u) z)
    jet (2*C) γ (by positivity) hγ hT n l k

theorem actual_coefficient_locally_uniform (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (n : ℕ) (k l : ℤ) :
    TendstoLocallyUniformlyOn
      (fun R z => entry (resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n) k l)
      (fun z => fullCoefficient (resolvent (J u) z) jet l n k)
      atTop (resolventSet ℂ (J u)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (spectrum.isOpen_resolventSet (J u))]
  intro K hK hc
  have hcont : ContinuousOn (fun z => ‖resolvent (J u) z‖) K :=
    fun z hz => (actual_resolvent_holomorphic (J u) z (hK hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.image_of_continuousOn hcont).bddAbove
  apply actual_coefficient_uniform_on u jet n k l K (max C 0) (le_max_right _ _) hK
  intro z hz
  exact (hC (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)

theorem full_coefficient_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (k l : ℤ) :
    AnalyticOnNhd ℂ (fun z => fullCoefficient (resolvent (J u) z) jet l n k)
      (resolventSet ℂ (J u)) := by
  have hS : IsOpen (resolventSet ℂ (J u)) := spectrum.isOpen_resolventSet (J u)
  apply DifferentiableOn.analyticOnNhd _ hS
  apply (actual_coefficient_locally_uniform u jet n k l).differentiableOn _ hS
  exact Eventually.of_forall (fun R z hz =>
    (general_coeff_entry_holomorphic u jet R n z hz k l).differentiableAt.differentiableWithinAt)

theorem actual_taylor_general_uniform (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (N n : ℕ) (hn : n ≤ N) (k l : ℤ) (S : Set ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hS : S ⊆ resolventSet ℂ (J u))
    (hbound : ∀ z ∈ S, ‖resolvent (J u) z‖ ≤ C) :
    TendstoUniformlyOn
      (fun R z => entry (taylor (inverseFamily u jet R N z) n) k l)
      (fun z => fullCoefficient (resolvent (J u) z) jet l n k) atTop S := by
  apply (actual_coefficient_uniform_on u jet n k l S C hC hS hbound).congr
  exact Eventually.of_forall (fun R z hz =>
    (general_actual_entry_taylor u jet R N n z (hS hz) hn k l).symm)

end M12UniformContourLimit
#print axioms M12UniformContourLimit.uniform_add
#print axioms M12UniformContourLimit.uniform_finset_sum
#print axioms M12UniformContourLimit.uniform_mul_left_of_bound
#print axioms M12UniformContourLimit.uniform_tsum_limit
#print axioms M12UniformContourLimit.cutoff_bond_eventually_exact
#print axioms M12UniformContourLimit.uniform_jet_insertion
#print axioms M12UniformContourLimit.jet_product_entry
#print axioms M12UniformContourLimit.cutoffChain_uniform_family
#print axioms M12UniformContourLimit.cutoffChain_uniform_limit
#print axioms M12UniformContourLimit.fullCoefficient_zero
#print axioms M12UniformContourLimit.fullCoefficient_succ
#print axioms M12UniformContourLimit.cutoffCoefficient_succ_entry
#print axioms M12UniformContourLimit.cutoffCoefficient_uniform
#print axioms M12UniformContourLimit.cutoffCoefficient_uniform_limit
#print axioms M12UniformContourLimit.actual_coefficient_uniform_on
#print axioms M12UniformContourLimit.actual_coefficient_locally_uniform
#print axioms M12UniformContourLimit.full_coefficient_holomorphic
#print axioms M12UniformContourLimit.actual_taylor_general_uniform
