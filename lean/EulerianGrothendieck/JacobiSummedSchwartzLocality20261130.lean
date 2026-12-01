import EulerianGrothendieck.JacobiArbitraryBilateralFrechet20261130
import EulerianGrothendieck.JacobiFourierLocality20261127
import EulerianGrothendieck.JacobiSmoothCompressions20261127
import Mathlib.Analysis.PSeries

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open MeasureTheory Filter Set NormedSpace Finset
open scoped SchwartzMap ENNReal Topology
namespace M12SummedSchwartzLocality
open M12BilateralJacobi M12JacobiFrechet M12JacobiPropagation
open M12FourierLocality M12SchwartzFourier

def bondEntry (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) : ℂ :=
  ∫ t : ℝ, M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
    entry (bondDuhamel u t m) k l

def momentConstant (g : 𝓢(ℝ,ℂ)) (N : ℕ) : ℝ :=
  2*2^N*K N*(∫ t : ℝ, ‖M12SchwartzFourier.weight g t‖*|t| * (1+|t|)^N)

theorem momentConstant_nonneg (g : 𝓢(ℝ,ℂ)) (N : ℕ) : 0 ≤ momentConstant g N := by
  unfold momentConstant
  exact mul_nonneg (mul_nonneg (by positivity) (propagation_constant_nonneg N))
    (integral_nonneg (fun t => by positivity))

theorem bondDuhamel_continuous (u : Bonds) (m : ℤ) :
    Continuous (fun t => bondDuhamel u t m) := by
  change Continuous (fun t => M12SmoothCompressions.D u t m)
  unfold M12SmoothCompressions.D
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact M12SmoothCompressions.density_joint_cont u m

theorem bondEntry_integrable (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) :
    Integrable (fun t : ℝ => M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
      entry (bondDuhamel u t m) k l) := by
  have hc : Continuous (fun t : ℝ => M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*
      entry (bondDuhamel u t m) k l) :=
    ((weight_continuous g).mul (Complex.continuous_ofReal.mul continuous_const)).mul
      ((entryMap k l).continuous.comp (bondDuhamel_continuous u m))
  have hi : Integrable (fun t : ℝ => 2*(‖M12SchwartzFourier.weight g t‖*|t|)) := by
    have h : Integrable (fun t : ℝ => ‖M12SchwartzFourier.weight g t‖*|t|) := by
      simpa using weight_moment g 0
    exact h.const_mul 2
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  have hd : ‖entry (bondDuhamel u t m) k l‖ ≤ 2 :=
    (entry_norm_le _ _ _).trans (M12SmoothCompressions.integrated_density_norm u t m)
  calc
    _ ≤ (‖M12SchwartzFourier.weight g t‖*|t|)*2 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem actual_bond_decay (u : Bonds) (g : 𝓢(ℝ,ℂ)) (m k l : ℤ) (N : ℕ) :
    ‖bondEntry u g m k l‖ ≤
      momentConstant g N/(1+|(k:ℝ)-m|+|(m:ℝ)-l|)^N :=
  fourier_bond_decay u (M12SchwartzFourier.weight g) m k l N
    (weight_moment g N) (bondEntry_integrable u g m k l)

/-- Summable majorant on the entire integer lattice, including the
origin. Translation does not change its sum. -/
theorem lattice_majorant_summable (k : ℤ) (N : ℕ) (hN : 1 < N) :
    Summable (fun m : ℤ => 1/(1+|(k:ℝ)-m|)^N) := by
  have hn : Summable (fun n : ℕ => 1/((n:ℝ)+1)^N) := by
    have h := Real.summable_one_div_nat_pow.mpr hN
    have hs := (summable_nat_add_iff 1).2 h
    simpa only [Nat.cast_add,Nat.cast_one] using hs
  have hZ : Summable (fun m : ℤ => 1/(1+|(m:ℝ)|)^N) := by
    apply Summable.of_nat_of_neg
    · simpa [abs_of_nonneg,add_comm] using hn
    · simpa [Int.cast_neg,abs_neg,abs_of_nonneg,add_comm] using hn
  have h := ((translation (-k)).summable_iff).2 hZ
  convert h using 1
  funext m
  have he : ((translation (-k) m : ℤ):ℝ) = (m:ℝ)-k := by
    change ((m + -k : ℤ):ℝ) = _
    push_cast
    ring
  change 1/(1+|(k:ℝ)-m|)^N = 1/(1+|((translation (-k) m : ℤ):ℝ)|)^N
  rw [he,abs_sub_comm]

/-- Arbitrary bounded bilateral differences, not just finite support. -/
theorem bond_difference_bound (v w : Bonds) (m : ℤ) :
    ‖((v.1 m-w.1 m : ℝ):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(v.2 m).1,(v.2 m).2,(w.2 m).1,(w.2 m).2]

def term (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l m : ℤ) : ℂ :=
  ((v.1 m-w.1 m : ℝ):ℂ)*bondEntry u g m k l

theorem term_decay (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l m : ℤ) (N : ℕ) :
    ‖term u v w g k l m‖ ≤ momentConstant g N/(1+|(k:ℝ)-m|)^N := by
  unfold term
  rw [norm_mul]
  calc
    _ ≤ 1*‖bondEntry u g m k l‖ :=
      mul_le_mul_of_nonneg_right (bond_difference_bound v w m) (norm_nonneg _)
    _ ≤ momentConstant g N/(1+|(k:ℝ)-m|+|(m:ℝ)-l|)^N := by
      simpa using actual_bond_decay u g m k l N
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (momentConstant_nonneg g N) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg ((m:ℝ)-l)]) N

theorem actual_summable_norm (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) : Summable (fun m => ‖term u v w g k l m‖) := by
  have hs := (lattice_majorant_summable k N hN).mul_left (momentConstant g N)
  have hs' : Summable (fun m : ℤ => momentConstant g N/(1+|(k:ℝ)-m|)^N) := by
    simpa only [mul_one_div] using hs
  exact hs'.of_norm_bounded (fun m => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact term_decay u v w g k l m N)

theorem actual_summable (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) :
    Summable (term u v w g k l) :=
  (actual_summable_norm u v w g k l 2 (by norm_num)).of_norm

theorem summed_locality_bound (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) :
    ‖∑' m : ℤ, term u v w g k l m‖ ≤
      momentConstant g N * ∑' m : ℤ, 1/(1+|(k:ℝ)-m|)^N := by
  have hs := (lattice_majorant_summable k N hN).mul_left (momentConstant g N)
  calc
    _ ≤ ∑' m : ℤ, ‖term u v w g k l m‖ :=
      norm_tsum_le_tsum_norm (actual_summable_norm u v w g k l N hN)
    _ ≤ ∑' m : ℤ, momentConstant g N*(1/(1+|(k:ℝ)-m|)^N) :=
      (actual_summable_norm u v w g k l N hN).tsum_le_tsum
        (fun m => by simpa only [mul_one_div] using term_decay u v w g k l m N) hs
    _ = _ := tsum_mul_left

open M12DKBilateral M12StrongCompressions

def window (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

theorem window_exhaustion : Tendsto window atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro i j hij m hm
    rw [window,Finset.mem_Icc] at hm ⊢
    have hij' : (i:ℤ) ≤ j := by exact_mod_cast hij
    omega
  · intro m
    refine ⟨m.natAbs,?_⟩
    rw [window,Finset.mem_Icc]
    omega

/-- Exact finite bond decomposition of the literal difference. -/
theorem cut_difference_sum (v w : Bonds) (N : ℕ) :
    J (cut v N)-J (cut w N) =
      ∑ m ∈ window N, ((v.1 m-w.1 m : ℝ):ℂ) • bond m := by
  classical
  ext x k
  change J (cut v N) x k-J (cut w N) x k =
    ((∑ m ∈ window N, ((v.1 m-w.1 m : ℝ):ℂ) • bond m : Op) x) k
  rw [J_apply,J_apply]
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,
    ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,bond_apply]
  simp_rw [mul_add,Finset.sum_add_distrib]
  have h₁ : (∑ m ∈ window N, ((v.1 m-w.1 m : ℝ):ℂ)*(if k=m then x (k-1) else 0)) =
      if k ∈ window N then ((v.1 k-w.1 k : ℝ):ℂ)*x (k-1) else 0 := by
    simp_rw [mul_ite,mul_zero]
    simp [Finset.sum_ite_eq',eq_comm]
  have h₂ : (∑ m ∈ window N, ((v.1 m-w.1 m : ℝ):ℂ)*(if k+1=m then x (k+1) else 0)) =
      if k+1 ∈ window N then ((v.1 (k+1)-w.1 (k+1) : ℝ):ℂ)*x (k+1) else 0 := by
    simp_rw [mul_ite,mul_zero]
    simp [Finset.sum_ite_eq',eq_comm]
  rw [h₁,h₂]
  simp only [window,Finset.mem_Icc,cut]
  split_ifs <;> push_cast <;> ring

def fullDensity (u v w : Bonds) (t s : ℝ) (k l : ℤ) : ℂ :=
  entry (U u ((1-s)*t)*(J v-J w)*U u (s*t)) k l

def fullDuhamelEntry (u v w : Bonds) (t : ℝ) (k l : ℤ) : ℂ :=
  ∫ s in (0:ℝ)..1, fullDensity u v w t s k l

def fullFourierEntry (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) : ℂ :=
  ∫ t : ℝ, M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*fullDuhamelEntry u v w t k l

theorem density_cut_tendsto (u v w : Bonds) (t s : ℝ) (k l : ℤ) :
    Tendsto (fun N : ℕ => fullDensity u (cut v N) (cut w N) t s k l) atTop
      (𝓝 (fullDensity u v w t s k l)) := by
  let x : H := U u (s*t) (lp.single 2 l 1)
  have h := (cutoff_strong v x).sub (cutoff_strong w x)
  have h' := (U u ((1-s)*t)).continuous.continuousAt.tendsto.comp h
  have he : Continuous (fun y : H => y k) :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous
  exact he.continuousAt.tendsto.comp h'

theorem density_cut_sum (u v w : Bonds) (t s : ℝ) (k l : ℤ) (N : ℕ) :
    fullDensity u (cut v N) (cut w N) t s k l =
      ∑ m ∈ window N, ((v.1 m-w.1 m : ℝ):ℂ)*
        entry (U u ((1-s)*t)*bond m*U u (s*t)) k l := by
  unfold fullDensity
  rw [cut_difference_sum,mul_sum,Finset.sum_mul,← entryMap_apply,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_smul_comm,smul_mul_assoc,map_smul,entryMap_apply,smul_eq_mul]

theorem density_term_bound (u v w : Bonds) (t s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (k l m : ℤ) (N : ℕ) :
    ‖((v.1 m-w.1 m : ℝ):ℂ)*entry (U u ((1-s)*t)*bond m*U u (s*t)) k l‖ ≤
      (2*2^N*K N*(1+|t|)^N)/(1+|(k:ℝ)-m|)^N := by
  rw [norm_mul]
  calc
    _ ≤ 1*‖entry (U u ((1-s)*t)*bond m*U u (s*t)) k l‖ :=
      mul_le_mul_of_nonneg_right (bond_difference_bound v w m) (norm_nonneg _)
    _ ≤ 2*2^N*K N*(1+|t|)^N/(1+|(k:ℝ)-m|+|(m:ℝ)-l|)^N := by
      simpa using bond_density_bound u t s hs m k l N
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by positivity) (propagation_constant_nonneg N)) (by positivity))
        (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg ((m:ℝ)-l)]) N

/-- The full density equals the absolutely convergent bilateral series,
with no norm convergence of the operator truncation assumed. -/
theorem density_hasSum (u v w : Bonds) (t s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (k l : ℤ) :
    HasSum (fun m : ℤ => ((v.1 m-w.1 m : ℝ):ℂ)*
      entry (U u ((1-s)*t)*bond m*U u (s*t)) k l) (fullDensity u v w t s k l) := by
  let F : ℤ → ℂ := fun m => ((v.1 m-w.1 m : ℝ):ℂ)*
      entry (U u ((1-s)*t)*bond m*U u (s*t)) k l
  have hb := (lattice_majorant_summable k 2 (by norm_num)).mul_left
    (2*2^2*K 2*(1+|t|)^2)
  have hf : Summable F := hb.of_norm_bounded (fun m => by
    simpa only [mul_one_div] using density_term_bound u v w t s hs k l m 2)
  have h := hf.hasSum
  have hlim : Tendsto (fun N : ℕ => ∑ m ∈ window N, F m) atTop (𝓝 (∑' m, F m)) :=
    h.comp window_exhaustion
  have hlim' : Tendsto (fun N : ℕ => ∑ m ∈ window N, F m) atTop
      (𝓝 (fullDensity u v w t s k l)) := by
    simpa only [F,← density_cut_sum] using density_cut_tendsto u v w t s k l
  rw [← tendsto_nhds_unique hlim hlim']
  exact h

theorem density_bond_continuous (u : Bonds) (t : ℝ) (m k l : ℤ) :
    Continuous (fun s : ℝ => entry (U u ((1-s)*t)*bond m*U u (s*t)) k l) := by
  have hc : Continuous (U u) := by
    unfold U
    apply (show Continuous (exp : Op → Op) from M12ExpFrechet.exp_cont).comp
    exact (Complex.continuous_ofReal.mul (continuous_const : Continuous (fun _ : ℝ => Complex.I))).smul continuous_const
  have hleft : Continuous (fun s : ℝ => (1-s)*t) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hright : Continuous (fun s : ℝ => s*t) := continuous_id.mul continuous_const
  have hd : Continuous (fun s : ℝ => U u ((1-s)*t)*bond m*U u (s*t)) :=
    ((hc.comp hleft).mul continuous_const).mul (hc.comp hright)
  change Continuous (fun s : ℝ => entryMap k l (U u ((1-s)*t)*bond m*U u (s*t)))
  exact (entryMap k l).continuous.comp hd

theorem bondDuhamel_entry_integral (u : Bonds) (t : ℝ) (m k l : ℤ) :
    entry (bondDuhamel u t m) k l =
      ∫ s in (0:ℝ)..1, entry (U u ((1-s)*t)*bond m*U u (s*t)) k l := by
  have hi : IntervalIntegrable (fun s : ℝ => U u ((1-s)*t)*bond m*U u (s*t)) volume 0 1 :=
    ((M12SmoothCompressions.density_joint_cont u m).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  unfold bondDuhamel
  rw [← entryMap_apply,← (entryMap k l).intervalIntegral_comp_comm hi]
  simp only [entryMap_apply]

/-- Interchange the actual bilateral bond series with the Duhamel
integral on the compact parameter interval. -/
theorem duhamel_hasSum (u v w : Bonds) (t : ℝ) (k l : ℤ) :
    HasSum (fun m : ℤ => ((v.1 m-w.1 m : ℝ):ℂ)*entry (bondDuhamel u t m) k l)
      (fullDuhamelEntry u v w t k l) := by
  let F : ℤ → ℝ → ℂ := fun m s => ((v.1 m-w.1 m : ℝ):ℂ)*
    entry (U u ((1-s)*t)*bond m*U u (s*t)) k l
  let b : ℤ → ℝ := fun m =>
    2*2^2*K 2*(1+|t|)^2/(1+|(k:ℝ)-m|)^2
  have hb : Summable b := by
    simpa only [b,mul_one_div] using
      (lattice_majorant_summable k 2 (by norm_num)).mul_left (2*2^2*K 2*(1+|t|)^2)
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := F) (f := fun s => fullDensity u v w t s k l) (fun m _ => b m)
    (fun m => (continuous_const.mul (density_bond_continuous u t m k l)).aestronglyMeasurable)
    (fun m => by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun s hs =>
        density_term_bound u v w t s ⟨hs.1.le,hs.2⟩ k l m 2)
    (Eventually.of_forall fun _ => hb)
    (integrable_const _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun s hs => density_hasSum u v w t s ⟨hs.1.le,hs.2⟩ k l)
  unfold fullDuhamelEntry
  rw [intervalIntegral.integral_of_le zero_le_one]
  convert h using 1
  funext m
  rw [bondDuhamel_entry_integral,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one]

/-- Integrate the full bilateral Duhamel series against the actual
Schwartz Fourier density. No summation or integrability premise remains. -/
theorem fullFourier_hasSum (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) :
    HasSum (term u v w g k l) (fullFourierEntry u v w g k l) := by
  let F : ℤ → ℝ → ℂ := fun m t =>
    ((v.1 m-w.1 m : ℝ):ℂ)*
      (M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*entry (bondDuhamel u t m) k l)
  let b : ℤ → ℝ := fun m => 1/(1+|(k:ℝ)-m|)^2
  let c : ℝ → ℝ := fun t => 2*2^2*K 2*(‖M12SchwartzFourier.weight g t‖*|t| * (1+|t|)^2)
  have hb : Summable b := lattice_majorant_summable k 2 (by norm_num)
  have hc : Integrable c := (weight_moment g 2).const_mul _
  have h := hasSum_integral_of_dominated_convergence (F := F)
    (f := fun t => M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*fullDuhamelEntry u v w t k l)
    (fun m t => c t*b m)
    (fun m => (bondEntry_integrable u g m k l).aestronglyMeasurable.const_mul _)
    (fun m => by
      filter_upwards [] with t
      dsimp [F,c,b]
      simp only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
      have hb' : |v.1 m-w.1 m| ≤ 1 := by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using bond_difference_bound v w m
      have h₁ := duhamel_entry_bound u t m k l 2
      have h₂ : ‖entry (bondDuhamel u t m) k l‖ ≤
          2*2^2*K 2*(1+|t|)^2/(1+|(k:ℝ)-m|)^2 := by
        apply h₁.trans
        apply div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (by positivity) (propagation_constant_nonneg 2)) (by positivity))
          (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg ((m:ℝ)-l)]) 2
      calc
        _ ≤ 1*(‖M12SchwartzFourier.weight g t‖*|t| * ‖entry (bondDuhamel u t m) k l‖) :=
          mul_le_mul_of_nonneg_right hb' (by positivity)
        _ ≤ 1*(‖M12SchwartzFourier.weight g t‖*|t| * 
            (2*2^2*K 2*(1+|t|)^2/(1+|(k:ℝ)-m|)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) zero_le_one
        _ = (2*2^2*K 2*(‖M12SchwartzFourier.weight g t‖*|t| * (1+|t|)^2))*(1/(1+|(k:ℝ)-m|)^2) := by ring)
    (Eventually.of_forall fun t => hb.mul_left (c t))
    (by simp_rw [tsum_mul_left]; exact hc.mul_const _)
    (Eventually.of_forall fun t => by
      have ht := (duhamel_hasSum u v w t k l).mul_left
        (M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I))
      convert ht using 1
      funext m
      dsimp [F]
      ring)
  unfold fullFourierEntry
  convert h using 1
  funext m
  unfold term bondEntry
  rw [← integral_const_mul]

theorem fullFourier_eq_sum (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) :
    fullFourierEntry u v w g k l = ∑' m : ℤ, term u v w g k l m :=
  (fullFourier_hasSum u v w g k l).tsum_eq.symm

theorem fullFourier_locality (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) :
    ‖fullFourierEntry u v w g k l‖ ≤
      momentConstant g N * ∑' m : ℤ, 1/(1+|(k:ℝ)-m|)^N := by
  rw [fullFourier_eq_sum]
  exact summed_locality_bound u v w g k l N hN

end M12SummedSchwartzLocality
#print axioms M12SummedSchwartzLocality.momentConstant_nonneg
#print axioms M12SummedSchwartzLocality.bondDuhamel_continuous
#print axioms M12SummedSchwartzLocality.bondEntry_integrable
#print axioms M12SummedSchwartzLocality.actual_bond_decay
#print axioms M12SummedSchwartzLocality.lattice_majorant_summable
#print axioms M12SummedSchwartzLocality.bond_difference_bound
#print axioms M12SummedSchwartzLocality.term_decay
#print axioms M12SummedSchwartzLocality.actual_summable_norm
#print axioms M12SummedSchwartzLocality.actual_summable
#print axioms M12SummedSchwartzLocality.summed_locality_bound

#print axioms M12SummedSchwartzLocality.window_exhaustion
#print axioms M12SummedSchwartzLocality.cut_difference_sum
#print axioms M12SummedSchwartzLocality.density_cut_tendsto
#print axioms M12SummedSchwartzLocality.density_cut_sum
#print axioms M12SummedSchwartzLocality.density_term_bound
#print axioms M12SummedSchwartzLocality.density_hasSum
#print axioms M12SummedSchwartzLocality.density_bond_continuous
#print axioms M12SummedSchwartzLocality.bondDuhamel_entry_integral
#print axioms M12SummedSchwartzLocality.duhamel_hasSum

#print axioms M12SummedSchwartzLocality.fullFourier_hasSum
#print axioms M12SummedSchwartzLocality.fullFourier_eq_sum
#print axioms M12SummedSchwartzLocality.fullFourier_locality
