import M15_Jost522_AbsolutePencil

/-! The Eulerian potential admits a bounded invertible square-root
multiplier. Its conjugated base pencil has norm < 1 by the strict mass
bound, so the absolute determinant's Jacobi law is proved concretely. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
local notation "Op" => Ltwo potential.measure →L[ℂ] Ltwo potential.measure

theorem concrete_mv_lower (x : ℝ) : 1/5 ≤ potential.mv x := by
  unfold PotentialData.mv
  apply (le_div_iff₀ (potential.density_pos x)).mpr
  change 1/5*(v x+W x) ≤ v x
  linarith [W_le x]

theorem concrete_root_pos (x : ℝ) : 0 < Real.sqrt (potential.mv x) :=
  Real.sqrt_pos.2 (by linarith [concrete_mv_lower x])

theorem concrete_root_ne (x : ℝ) : rootWeight potential.mv x ≠ 0 := by
  unfold rootWeight
  exact_mod_cast (concrete_root_pos x).ne'

def inverseRoot (x : ℝ) : ℂ := (rootWeight potential.mv x)⁻¹

theorem inverseRoot_meas : StronglyMeasurable inverseRoot :=
  (rootWeight_meas potential.mv potential.mv_meas).measurable.inv.stronglyMeasurable

theorem inverseRoot_bound (x : ℝ) : ‖inverseRoot x‖ ≤ 3 := by
  have hs := Real.sq_sqrt (potential.mv_nonneg x)
  have hp := concrete_root_pos x
  have hh : 1/3 ≤ Real.sqrt (potential.mv x) := by
    nlinarith [concrete_mv_lower x,hs,hp]
  rw [inverseRoot,norm_inv,rootWeight,Complex.norm_real,Real.norm_of_nonneg hp.le,inv_eq_one_div]
  apply (div_le_iff₀ hp).mpr
  linarith

def rootOp : Op := weightedMul (rootWeight potential.mv)
  (rootWeight_meas potential.mv potential.mv_meas) 1 (rootWeight_norm potential.mv potential.mv_le_one)

def inverseRootOp : Op := weightedMul inverseRoot inverseRoot_meas 3 inverseRoot_bound

theorem rootOp_ae (f : Ltwo potential.measure) :
    (fun x => rootOp f x) =ᵐ[potential.measure] fun x => rootWeight potential.mv x*f x :=
  weightedMul_ae _ _ _ _ f
theorem inverseRootOp_ae (f : Ltwo potential.measure) :
    (fun x => inverseRootOp f x) =ᵐ[potential.measure] fun x => inverseRoot x*f x :=
  weightedMul_ae _ _ _ _ f

theorem root_inverse_left : rootOp*inverseRootOp = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [rootOp_ae (inverseRootOp f),inverseRootOp_ae f] with x h1 h2
  change rootOp (inverseRootOp f) x = f x
  rw [h1,h2,← mul_assoc,inverseRoot,mul_inv_cancel₀ (concrete_root_ne x),one_mul]
theorem root_inverse_right : inverseRootOp*rootOp = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [inverseRootOp_ae (rootOp f),rootOp_ae f] with x h1 h2
  change inverseRootOp (rootOp f) x = f x
  rw [h1,h2,← mul_assoc,inverseRoot,inv_mul_cancel₀ (concrete_root_ne x),one_mul]

theorem root_square : rootOp*rootOp = potential.V := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [rootOp_ae (rootOp f),rootOp_ae f,
    weightedMul_ae (realWeight potential.mv) (realWeight_meas potential.mv potential.mv_meas)
      1 (realWeight_bound potential.mv potential.mv_nonneg potential.mv_le_one) f] with x h1 h2 h3
  change rootOp (rootOp f) x = potential.V f x
  change potential.V f x = _ at h3
  rw [h1,h2,h3,← mul_assoc,rootWeight_product potential.mv potential.mv_nonneg]

theorem concrete_conjugate_small : ‖rootOp*potential.G*potential.V*inverseRootOp‖ < 1 := by
  have hh : rootOp*potential.G*potential.V*inverseRootOp = rootOp*(potential.G*rootOp) := by
    rw [← root_square]
    calc
      _ = rootOp*(potential.G*rootOp)*(rootOp*inverseRootOp) := by noncomm_ring
      _ = _ := by rw [root_inverse_left,mul_one]
  rw [hh]
  have he := symKernel_eq potential.measure potential.mv potential.mv_meas potential.mv_nonneg
    potential.mv_le_one potential.measure_firstMoment
  change (symKernel potential.measure potential.mv potential.mv_meas potential.mv_nonneg
    potential.mv_le_one).operator = rootOp*(potential.G*rootOp) at he
  rw [← he]
  apply (symKernel_norm_bound potential.measure potential.mv potential.mv_meas potential.mv_nonneg
    potential.mv_le_one).trans_lt
  rw [potential.mv_mass]
  linarith [potential.mass_small]

def concreteDet {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) : ℂ :=
  M15.Fredholm.absolutePencilDet b (M15.Fredholm.line potential.G potential.V potential.Wop σ z)

theorem concreteDet_jacobi {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure)) (σ : ℝ) :
    M15.Fredholm.Jacobi b potential.G potential.V potential.Wop σ (concreteDet b σ) :=
  M15.Fredholm.absolutePencil_jacobi b potential.G potential.V potential.Wop rootOp inverseRootOp
    potential.G_astra_nuclear root_inverse_right root_inverse_left potential.pencil_isUnit concrete_conjugate_small σ

theorem concreteDet_zero_ne {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure)) (σ : ℝ) :
    concreteDet b σ 0 ≠ 0 := (concreteDet_jacobi b σ).2.1

theorem concreteDet_relative {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure)) (σ : ℝ) :
    (fun z => concreteDet b σ z/concreteDet b σ 0) =ᶠ[𝓝 0]
      M15.Fredholm.det b potential.B σ := by
  rw [potential.B_eq_astra_radial]
  exact M15.Fredholm.eq2156 b potential.G potential.V potential.Wop potential.G_astra_nuclear
    potential.pencil_isUnit σ _ (concreteDet_jacobi b σ)

theorem concreteDet_apex {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure)) :
    M15.Fredholm.Statement b potential.B (concreteDet b 1) (concreteDet b (-1)) :=
  concrete_absolute_apex b (M15.Fredholm.absolutePencilDet b)
    (concreteDet_jacobi b 1) (concreteDet_jacobi b (-1))

end M15.Jost522.Fredholm.Eulerian
