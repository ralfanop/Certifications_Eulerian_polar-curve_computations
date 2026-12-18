import SpecialImaginaryPoint.M14HaarPadeParameterBridge
import SpecialImaginaryPoint.EulerianJacobiNormalization

/-! Rational spectral function associated with the actual finite Jacobi
boundary vector. Group degenerate squared eigenvalues before extracting
residues. The local cancellation is explicit; no general spectral
classification of partial fractions is reproved. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.JacobiRationalResidues
open M14.EulerianSpin Filter Set
open scoped BigOperators Topology

def node (N : ℕ) (k : Fin N) : ℝ := Real.cos (jacobiAngle N k)^2
def weight (N : ℕ) (k : Fin N) : ℝ :=
  (2/((N:ℝ)+1))*Real.sin (jacobiAngle N k)^2

theorem node_nonneg (N : ℕ) (k : Fin N) : 0≤node N k := sq_nonneg _
theorem node_le_one (N : ℕ) (k : Fin N) : node N k≤1 := by
  unfold node
  nlinarith [Real.sin_sq_add_cos_sq (jacobiAngle N k),sq_nonneg (Real.sin (jacobiAngle N k))]

theorem weight_nonneg (N : ℕ) (k : Fin N) : 0≤weight N k := by
  unfold weight
  positivity

theorem weight_pos (N : ℕ) (k : Fin N) : 0<weight N k := by
  unfold weight
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi (jacobiAngle_range N k).1 (jacobiAngle_range N k).2).ne')

theorem weight_total (N : ℕ) (hN : 0<N) : ∑ k : Fin N,weight N k=1 :=
  jacobi_weights_sum N hN

def spectral (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k : Fin N,(weight N k:ℂ)/(1+z*(node N k:ℂ))

def admissible (N : ℕ) (z : ℂ) : Prop :=
  ∀ k : Fin N, 1+z*(node N k:ℂ)≠0

theorem admissible_nonneg (N : ℕ) (u : ℝ) (hu : 0≤u) : admissible N (u:ℂ) := by
  intro k
  have h : 0<1+u*node N k := by have := node_nonneg N k; positivity
  exact_mod_cast h.ne'

theorem spectral_real (N : ℕ) (u : ℝ) :
    spectral N (u:ℂ)=(jacobiSpectralScalar N u:ℂ) := by
  unfold spectral jacobiSpectralScalar jacobiShiftEigenvalue node weight
  push_cast
  rfl

theorem spectral_zero (N : ℕ) (hN : 0<N) : spectral N 0=1 := by
  rw [show (0:ℂ)=((0:ℝ):ℂ) by norm_num,spectral_real,jacobi_spectralScalar_zero N hN]
  norm_num

theorem spectral_pade (n : ℕ) (u : ℝ) (hu : 0≤u) :
    spectral (n+1) (u:ℂ)=(Manuscript14.HaarPadeParameterBridge.Q u n:ℂ) := by
  rw [spectral_real,← Manuscript14.HaarPadeParameterBridge.Q_jacobi u hu n]

def slope (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k : Fin N,-(weight N k:ℂ)*(node N k:ℂ)/(1+z*(node N k:ℂ))^2

theorem spectral_hasDerivAt (N : ℕ) (z : ℂ) (hz : admissible N z) :
    HasDerivAt (spectral N) (slope N z) z := by
  unfold spectral slope
  apply HasDerivAt.fun_sum
  intro k _
  have h : HasDerivAt (fun w : ℂ=>1+w*(node N k:ℂ)) (node N k:ℂ) z := by
    simpa using ((hasDerivAt_id z).mul_const (node N k:ℂ)).const_add 1
  convert (hasDerivAt_const z (weight N k:ℂ)).div h (hz k) using 1
  ring

theorem spectral_deriv (N : ℕ) (z : ℂ) (hz : admissible N z) :
    deriv (spectral N) z=slope N z := (spectral_hasDerivAt N z hz).deriv

theorem slope_real_nonpos (N : ℕ) (u : ℝ) (hu : 0≤u) :
    (slope N (u:ℂ)).re≤0 := by
  have he : slope N (u:ℂ)=((∑ k : Fin N,-weight N k*node N k/(1+u*node N k)^2:ℝ):ℂ) := by
    unfold slope
    push_cast
    rfl
  rw [he,Complex.ofReal_re]
  apply Finset.sum_nonpos
  intro k _
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weight_nonneg N k)) (node_nonneg N k))
    (sq_nonneg _)

def pole (x : ℝ) : ℂ := -1/(x:ℂ)

theorem pole_denom_zero (x : ℝ) (hx : x≠0) :
    1+pole x*(x:ℂ)=0 := by
  unfold pole
  field_simp [Complex.ofReal_ne_zero.mpr hx] <;> ring

theorem pole_denom_ne (x y : ℝ) (hx : x≠0) (hy : y≠x) :
    1+pole x*(y:ℂ)≠0 := by
  intro h
  unfold pole at h
  field_simp [Complex.ofReal_ne_zero.mpr hx] at h
  have he : (x:ℂ)=(y:ℂ) := by linear_combination h
  exact hy (Complex.ofReal_injective he.symm)

def groupWeight (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N=>node N k=x),weight N k

theorem groupWeight_pos (N : ℕ) (x : ℝ) (k : Fin N) (hk : node N k=x) :
    0<groupWeight N x := by
  classical
  unfold groupWeight
  exact Finset.sum_pos' (fun j _=>weight_nonneg N j)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,weight_pos N k⟩

def residue (N : ℕ) (x : ℝ) : ℝ := groupWeight N x/x

theorem residue_pos (N : ℕ) (x : ℝ) (hx : 0<x) (k : Fin N) (hk : node N k=x) :
    0<residue N x := div_pos (groupWeight_pos N x k hk) hx

def regularPart (N : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N=>node N k≠x),
    (weight N k:ℂ)/(1+z*(node N k:ℂ))

theorem spectral_split (N : ℕ) (x : ℝ) (z : ℂ) :
    spectral N z=(groupWeight N x:ℂ)/(1+z*(x:ℂ))+regularPart N x z := by
  classical
  unfold spectral groupWeight regularPart
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N=>node N k=x)]
  congr 1
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(Finset.mem_filter.mp hk).2]

theorem regular_continuousAt_pole (N : ℕ) (x : ℝ) (hx : x≠0) :
    ContinuousAt (regularPart N x) (pole x) := by
  classical
  have hs (t : Finset (Fin N)) (ht : ∀ k ∈ t, node N k ≠ x) :
      ContinuousAt (fun z : ℂ => ∑ k ∈ t,
        (weight N k : ℂ) / (1 + z * (node N k : ℂ))) (pole x) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) (pole x))
    | @insert k t hk ih =>
      have hterm : ContinuousAt (fun z : ℂ =>
          (weight N k : ℂ) / (1 + z * (node N k : ℂ))) (pole x) :=
        continuousAt_const.div
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (pole_denom_ne x (node N k) hx (ht k (Finset.mem_insert_self k t)))
      have htail := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hk]
      change ContinuousAt
        ((fun z : ℂ => (weight N k : ℂ) / (1 + z * (node N k : ℂ))) +
          (fun z : ℂ => ∑ j ∈ t, (weight N j : ℂ) / (1 + z * (node N j : ℂ))))
        (pole x)
      exact hterm.add htail
  unfold regularPart
  exact hs _ (fun k hk => (Finset.mem_filter.mp hk).2)

theorem residue_identity (N : ℕ) (x : ℝ) (hx : x≠0) (z : ℂ) (hz : z≠pole x) :
    (z-pole x)*spectral N z=(residue N x:ℂ)+(z-pole x)*regularPart N x z := by
  rw [spectral_split]
  have h : 1+z*(x:ℂ)=(z-pole x)*(x:ℂ) := by
    unfold pole
    field_simp [Complex.ofReal_ne_zero.mpr hx] <;> ring
  rw [h,mul_add]
  unfold residue
  push_cast
  field_simp [sub_ne_zero.mpr hz,Complex.ofReal_ne_zero.mpr hx] <;> ring

theorem residue_limit (N : ℕ) (x : ℝ) (hx : x≠0) :
    Tendsto (fun z : ℂ=>(z-pole x)*spectral N z)
      (𝓝[≠] (pole x)) (𝓝 (residue N x:ℂ)) := by
  have hreg : Tendsto (regularPart N x) (𝓝[≠] (pole x)) (𝓝 (regularPart N x (pole x))) :=
    (regular_continuousAt_pole N x hx).tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun z : ℂ=>z-pole x) (𝓝[≠] (pole x)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ=>z-pole x) (pole x) := continuousAt_id.sub continuousAt_const
    have ht := hc.tendsto.mono_left (show 𝓝[≠] (pole x) ≤ 𝓝 (pole x) from nhdsWithin_le_nhds)
    simpa only [sub_self] using ht
  have h := (tendsto_const_nhds (x := (residue N x:ℂ))).add (hz.mul hreg)
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (residue_identity N x hx z hz).symm

end Manuscript14.JacobiRationalResidues

#print axioms Manuscript14.JacobiRationalResidues.node
#print axioms Manuscript14.JacobiRationalResidues.weight
#print axioms Manuscript14.JacobiRationalResidues.node_nonneg
#print axioms Manuscript14.JacobiRationalResidues.node_le_one
#print axioms Manuscript14.JacobiRationalResidues.weight_nonneg
#print axioms Manuscript14.JacobiRationalResidues.weight_pos
#print axioms Manuscript14.JacobiRationalResidues.weight_total
#print axioms Manuscript14.JacobiRationalResidues.spectral
#print axioms Manuscript14.JacobiRationalResidues.admissible
#print axioms Manuscript14.JacobiRationalResidues.admissible_nonneg
#print axioms Manuscript14.JacobiRationalResidues.spectral_real
#print axioms Manuscript14.JacobiRationalResidues.spectral_zero
#print axioms Manuscript14.JacobiRationalResidues.spectral_pade
#print axioms Manuscript14.JacobiRationalResidues.slope
#print axioms Manuscript14.JacobiRationalResidues.spectral_hasDerivAt
#print axioms Manuscript14.JacobiRationalResidues.spectral_deriv
#print axioms Manuscript14.JacobiRationalResidues.slope_real_nonpos
#print axioms Manuscript14.JacobiRationalResidues.pole
#print axioms Manuscript14.JacobiRationalResidues.pole_denom_zero
#print axioms Manuscript14.JacobiRationalResidues.pole_denom_ne
#print axioms Manuscript14.JacobiRationalResidues.groupWeight
#print axioms Manuscript14.JacobiRationalResidues.groupWeight_pos
#print axioms Manuscript14.JacobiRationalResidues.residue
#print axioms Manuscript14.JacobiRationalResidues.residue_pos
#print axioms Manuscript14.JacobiRationalResidues.regularPart
#print axioms Manuscript14.JacobiRationalResidues.spectral_split
#print axioms Manuscript14.JacobiRationalResidues.regular_continuousAt_pole
#print axioms Manuscript14.JacobiRationalResidues.residue_identity
#print axioms Manuscript14.JacobiRationalResidues.residue_limit
