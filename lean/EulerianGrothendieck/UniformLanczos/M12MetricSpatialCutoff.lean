import UniformLanczos.M12WalkAllDegreeMajorant
import UniformLanczos.M12FollowupM1
import UniformLanczos.M12WalkSeriesTruncationRate

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12JetPolynomialDegree
open UniformLanczos.M12FixedDegreeProductMajorant
open UniformLanczos.M12FollowupM1
open UniformLanczos.M12FollowupM3
open UniformLanczos.M12FactorialPolynomialTail
open UniformLanczos.M12WalkSeriesTruncationRate
namespace UniformLanczos.M12MetricSpatialCutoff

/-- Keep the exact frozen bond everywhere; cut only positive-order insertions. -/
def cutBond (b : Profiles) (a : ℝ) (Q R : ℕ) (m : ℤ) : Polynomial ℝ :=
  if |(m:ℝ)| ≤ (R:ℝ) then truncatedBond b a Q m else Polynomial.C (b 0 a)

def cutWalk {n : ℕ} (b : Profiles) (a : ℝ) (Q R : ℕ) (w : Walk n 0) : Polynomial ℝ :=
  ∏ k : Fin n, cutBond b a Q R (walkBondIndex 0 w k)

def cutTerm (b : Profiles) (a t : ℝ) (q R l : ℕ) : ℝ :=
  (2*t)^(2*l)/((2*l).factorial:ℝ) *
    ∑ w : Walk (2*l) 0, (cutWalk b a q R w).coeff q

def envelope (b : Profiles) (a t : ℝ) (q : ℕ) : ℝ :=
  (|2*t|*(metricJetConstant b a q*((q:ℝ)+1)))^2*(3:ℝ)^q

theorem cutoff_frozen_coefficient (b : Profiles) (a : ℝ) (Q R : ℕ) (m : ℤ) :
    (cutBond b a Q R m).coeff 0 = b 0 a := by
  by_cases hm : |(m:ℝ)| ≤ (R:ℝ)
  · rw [cutBond,if_pos hm]
    unfold truncatedBond
    rw [metric_literal_bond_coeff b a Q 0 (Nat.zero_le Q),bond_zero]
  · simp [cutBond,hm]

theorem cutoff_positive_coefficient (b : Profiles) (a : ℝ) (Q R r : ℕ)
    (m : ℤ) (hr : 0<r) (hq : r≤Q) :
    (cutBond b a Q R m).coeff r =
      if |(m:ℝ)|≤(R:ℝ) then bondJet b a r m else 0 := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · simp only [cutBond,if_pos hm]
    unfold truncatedBond
    exact metric_literal_bond_coeff b a Q r hq m
  · simp [cutBond,hm,Polynomial.coeff_C,Nat.ne_of_gt hr,Ne.symm (Nat.ne_of_gt hr)]

theorem cutoff_bond_degree (b : Profiles) (a : ℝ) (Q R : ℕ) (m : ℤ) :
    (cutBond b a Q R m).natDegree≤Q := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · rw [cutBond,if_pos hm]
    exact truncated_bond_degree b a Q m
  · simp [cutBond,hm]

theorem cutoff_walk_stable {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a : ℝ) (Q R : ℕ) (hR : n+1≤R) :
    cutWalk b a Q R w = truncatedWalk b a 0 Q w := by
  unfold cutWalk truncatedWalk
  apply Finset.prod_congr rfl
  intro k _
  have h : ((n:ℝ)+1)≤(R:ℝ) := by exact_mod_cast hR
  rw [cutBond,if_pos ((metric_walk_bond_bound w k).trans h)]

theorem cutoff_term_stable (b : Profiles) (a t : ℝ) (q R l : ℕ)
    (hR : 2*l+1≤R) : cutTerm b a t q R l = walkTerm b a t q l := by
  unfold cutTerm
  rw [literal_walk_sum_common_cutoff b a t q q l le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [cutoff_walk_stable w b a q R hR]

theorem cutoff_walk_coefficient_bound {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a : ℝ) (Q R r : ℕ) :
    |(cutWalk b a Q R w).coeff r|≤
      (metricJetConstant b a Q*((Q:ℝ)+1))^n*((n:ℝ)+1)^r := by
  unfold cutWalk
  have hC := metric_jet_constant_ge_one b a Q
  have h := fixed_degree_product_majorant (Finset.univ : Finset (Fin n))
    (fun k => cutBond b a Q R (walkBondIndex 0 w k)) Q
    (metricJetConstant b a Q) ((n:ℝ)+1) hC (by positivity)
    (fun k => cutoff_bond_degree b a Q R _) (by
      intro k p hp
      let m := walkBondIndex 0 w k
      change |(cutBond b a Q R m).coeff p| ≤ _
      have hj := metric_jet_constant_bound b a ((n:ℝ)+1) (by positivity)
        Q p hp m (metric_walk_bond_bound w k)
      by_cases hm : |(m:ℝ)|≤(R:ℝ)
      · rw [cutBond,if_pos hm]
        unfold truncatedBond
        rw [metric_literal_bond_coeff b a Q p hp]
        exact hj
      · by_cases hz : p=0
        · subst p
          rw [cutoff_frozen_coefficient,← bond_zero b a m]
          exact hj
        · rw [cutoff_positive_coefficient b a Q R p m (Nat.pos_of_ne_zero hz) hp,if_neg hm,abs_zero]
          have hC0 : 0≤metricJetConstant b a Q := by linarith
          positivity) r
  simpa only [Finset.card_univ,Fintype.card_fin] using h

theorem cutoff_term_majorant (b : Profiles) (a t : ℝ) (q R l : ℕ) :
    |cutTerm b a t q R l| ≤
      (|2*t|*(metricJetConstant b a q*((q:ℝ)+1)))^(2*l)*
        (((2*l:ℕ):ℝ)+1)^q/((l.factorial:ℝ)^2) := by
  classical
  let A := metricJetConstant b a q*((q:ℝ)+1)
  let L : ℝ := ((2*l:ℕ):ℝ)+1
  let P := fun w : Walk (2*l) 0 => (cutWalk b a q R w).coeff q
  have hs : |∑ w, P w| ≤ (((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q) := by
    calc
      _ ≤ ∑ w, |P w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Walk (2*l) 0, A^(2*l)*L^q := by
        apply Finset.sum_le_sum
        intro w _
        exact cutoff_walk_coefficient_bound w b a q R q
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,metric_closed_walk_count]
  unfold cutTerm
  change |(2*t)^(2*l)/((2*l).factorial:ℝ)*∑ w,P w|≤_
  rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤((2*l).factorial:ℝ))]
  calc
    _ ≤ (|2*t|^(2*l)/((2*l).factorial:ℝ))*
        ((((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (|2*t|*A)^(2*l)*L^q*
        ((((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ)) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [metric_central_factorial] <;> dsimp [A,L] <;> ring

theorem cutoff_term_exponential_majorant (b : Profiles) (a t : ℝ)
    (q R l : ℕ) :
    |cutTerm b a t q R l| ≤ (envelope b a t q)^l/(l.factorial:ℝ) := by
  let A : ℝ := |2*t|*(metricJetConstant b a q*((q:ℝ)+1))
  have hC := metric_jet_constant_ge_one b a q
  have hA : 0≤A := by dsimp [A]; positivity
  have hf : (1:ℝ)≤(l.factorial:ℝ) := by
    exact_mod_cast (show 1≤l.factorial from Nat.factorial_pos l)
  have hp : 0<(l.factorial:ℝ) := by positivity
  have hpow : (((2*l:ℕ):ℝ)+1)^q ≤ (3:ℝ)^(q*l) := by
    calc
      _ ≤ ((3:ℝ)^l)^q := pow_le_pow_left₀ (by positivity) (metric_displacement_exponential l) q
      _ = _ := by rw [← pow_mul,Nat.mul_comm l q]
  change |cutTerm b a t q R l|≤(A^2*(3:ℝ)^q)^l/(l.factorial:ℝ)
  calc
    _ ≤ A^(2*l)*(((2*l:ℕ):ℝ)+1)^q/((l.factorial:ℝ)^2) :=
      cutoff_term_majorant b a t q R l
    _ ≤ A^(2*l)*(3:ℝ)^(q*l)/((l.factorial:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (A^2*(3:ℝ)^q)^l/((l.factorial:ℝ)^2) := by
      rw [pow_mul A 2 l,pow_mul (3:ℝ) q l]
      exact congrArg (fun x : ℝ => x/((l.factorial:ℝ)^2))
        (mul_pow (A^2) ((3:ℝ)^q) l).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hf) hp.le]

theorem cutoff_series_abs_summable (b : Profiles) (a t : ℝ) (q R : ℕ) :
    Summable (fun l => |cutTerm b a t q R l|) :=
  Summable.of_nonneg_of_le (fun l => abs_nonneg _)
    (cutoff_term_exponential_majorant b a t q R)
    (Real.summable_pow_div_factorial (envelope b a t q))

theorem cutoff_series_summable (b : Profiles) (a t : ℝ) (q R : ℕ) :
    Summable (cutTerm b a t q R) := by
  have h : Summable (fun l => ‖cutTerm b a t q R l‖) := by
    simpa only [Real.norm_eq_abs] using cutoff_series_abs_summable b a t q R
  exact h.of_norm

theorem cutoff_finite_sum_stable (b : Profiles) (a t : ℝ) (q R L : ℕ)
    (hR : 2*L≤R) :
    (∑ l∈range L,cutTerm b a t q R l) = ∑ l∈range L,walkTerm b a t q l := by
  apply Finset.sum_congr rfl
  intro l hl
  exact cutoff_term_stable b a t q R l (by have := Finset.mem_range.mp hl; omega)

theorem cutoff_shifted_abs_summable (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    Summable (fun k : ℕ => |cutTerm b a t q R (L+k)|) := by
  have h := (summable_nat_add_iff L).2 (cutoff_series_abs_summable b a t q R)
  simpa only [Nat.add_comm] using h

theorem cutoff_series_remainder (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    (∑' l,cutTerm b a t q R l) - ∑ l∈range L,cutTerm b a t q R l =
      ∑' k : ℕ,cutTerm b a t q R (L+k) := by
  have h := (cutoff_series_summable b a t q R).sum_add_tsum_nat_add L
  have he : (∑' k : ℕ,cutTerm b a t q R (k+L)) =
      ∑' k : ℕ,cutTerm b a t q R (L+k) := by
    apply tsum_congr
    intro k
    rw [Nat.add_comm]
  rw [← he,← h]
  abel

theorem cutoff_series_remainder_abs (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    |(∑' l,cutTerm b a t q R l)-∑ l∈range L,cutTerm b a t q R l| ≤
      ∑' k : ℕ,|cutTerm b a t q R (L+k)| := by
  rw [cutoff_series_remainder]
  have hs : Summable (fun k : ℕ => ‖cutTerm b a t q R (L+k)‖) := by
    simpa only [Real.norm_eq_abs] using cutoff_shifted_abs_summable b a t q R L
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs

theorem cutoff_compact_envelope (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0)) (T : ℝ) (hT : 0≤T) :
    ∃ D : ℝ, 0≤D ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R l : ℕ,
      |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ) ∧
      |walkTerm b a t q l|≤D^l/(l.factorial:ℝ) := by
  obtain ⟨C,hC,hc⟩ := metric_compact_jet_constant b S hS hpos q hb
  let D := (2*T*(C*((q:ℝ)+1)))^2*(3:ℝ)^q
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro a ha t ht R l
  have hj : 0≤metricJetConstant b a q := by
    linarith [metric_jet_constant_ge_one b a q]
  have hC0 : 0≤C := by linarith
  have ht' : |2*t|≤2*T := by
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    linarith
  have hA : |2*t|*(metricJetConstant b a q*((q:ℝ)+1))≤2*T*(C*((q:ℝ)+1)) :=
    mul_le_mul ht' (mul_le_mul_of_nonneg_right (hc a ha) (by positivity))
      (by positivity) (by positivity)
  have hD : envelope b a t q≤D := by
    unfold envelope D
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2) (by positivity)
  have hpow := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (show 0≤envelope b a t q by unfold envelope; positivity) hD l)
    (show 0≤(l.factorial:ℝ) by positivity)
  exact ⟨(cutoff_term_exponential_majorant b a t q R l).trans hpow,
    (metric_walk_exponential_majorant b a t q l).trans hpow⟩

theorem cutoff_shifted_envelope (b : Profiles) (a t D : ℝ) (q R L : ℕ)
    (hD : 0≤D) (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    ∀ k : ℕ, |cutTerm b a t q R (L+k)|≤
      (D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) :=
  fun k => (he (L+k)).trans (shifted_factorial_majorant D hD L k)

theorem cutoff_tail_bound (b : Profiles) (a t D : ℝ) (q R L : ℕ)
    (hD : 0≤D) (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    (∑' k : ℕ,|cutTerm b a t q R (L+k)|)≤
      (D^L/(L.factorial:ℝ))*(∑' k : ℕ,D^k/(k.factorial:ℝ)) := by
  have hs := cutoff_shifted_abs_summable b a t q R L
  have hm := (Real.summable_pow_div_factorial D).mul_left (D^L/(L.factorial:ℝ))
  calc
    _ ≤ ∑' k : ℕ,(D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) :=
      hs.tsum_le_tsum (cutoff_shifted_envelope b a t D q R L hD he) hm
    _ = _ := tsum_mul_left

theorem cutoff_tail_inverse_power (b : Profiles) (a t D : ℝ)
    (q R n P : ℕ) (hD : 0≤D)
    (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    (∑' k : ℕ,|cutTerm b a t q R (n+P+k)|)≤
      D^P*(∑' k : ℕ,D^k/(k.factorial:ℝ))^2/((n:ℝ)+1)^P := by
  let A := ∑' k : ℕ,D^k/(k.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ (D^(n+P)/((n+P).factorial:ℝ))*A := cutoff_tail_bound b a t D q R (n+P) hD he
    _ ≤ (D^P*A/((n:ℝ)+1)^P)*A :=
      mul_le_mul_of_nonneg_right (factorial_inverse_power D hD n P) hA
    _ = _ := by ring

theorem cutoff_full_difference (b : Profiles) (a t : ℝ) (q R L : ℕ)
    (hR : 2*L≤R) :
    |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)| ≤
      (∑' k : ℕ,|cutTerm b a t q R (L+k)|)+
      (∑' k : ℕ,|walkTerm b a t q (L+k)|) := by
  let x := ∑' l,cutTerm b a t q R l
  let y := ∑' l,walkTerm b a t q l
  let z := ∑ l∈range L,walkTerm b a t q l
  have hx := cutoff_series_remainder_abs b a t q R L
  rw [cutoff_finite_sum_stable b a t q R L hR] at hx
  have hy := walk_series_remainder_abs b a t q L
  change |x-y|≤_
  calc
    _ = |(x-z)+(z-y)| := by congr 1; ring
    _ ≤ |x-z|+|z-y| := abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm z y]; exact add_le_add hx hy

/-- Arbitrary inverse-power removal of the cutoff, uniform on the
compact index and bounded time windows, for the exponential walk side. -/
theorem cutoff_compact_inverse_rate (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R n : ℕ,
      2*(n+P)≤R →
      |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)|≤
        C/((n:ℝ)+1)^P := by
  obtain ⟨D,hD,h⟩ := cutoff_compact_envelope b S hS hpos q hb T hT
  obtain ⟨E,hE,g⟩ := compact_walk_inverse_power_tail b S hS hpos q P hb T hT
  let A := ∑' k : ℕ,D^k/(k.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  refine ⟨1+D^P*A^2+E,by positivity,?_⟩
  intro a ha t ht R n hR
  have hc := cutoff_tail_inverse_power b a t D q R n P hD
    (fun l => (h a ha t ht R l).1)
  have hw := g a ha t ht n
  calc
    _ ≤ _ := cutoff_full_difference b a t q R (n+P) hR
    _ ≤ D^P*A^2/((n:ℝ)+1)^P+E/((n:ℝ)+1)^P := add_le_add hc hw
    _ ≤ _ := by rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith

end UniformLanczos.M12MetricSpatialCutoff

#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_frozen_coefficient
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_positive_coefficient
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_bond_degree
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_walk_stable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_term_stable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_walk_coefficient_bound
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_term_majorant
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_term_exponential_majorant
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_series_abs_summable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_series_summable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_finite_sum_stable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_shifted_abs_summable
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_series_remainder
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_series_remainder_abs
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_compact_envelope
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_shifted_envelope
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_tail_bound
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_tail_inverse_power
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_full_difference
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_compact_inverse_rate
