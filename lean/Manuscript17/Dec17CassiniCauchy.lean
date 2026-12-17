import Mathlib
import Manuscript17.Dec16CassiniGlobalMetric

noncomputable section
namespace Manuscript17.Dec17CassiniCauchy
open Set Filter Real
open Manuscript17.CassiniPolynomialLift Manuscript17.CassiniMeridian
open Manuscript17.CassiniIntrinsicPath Manuscript17.CassiniIntrinsicMetric
open Manuscript17.CassiniIntrinsicSeparation Manuscript17.Dec16CassiniGlobalMetric

/-! M17 thm:m17-curvature-area: Cauchy classification through the
certified polynomial embedding of the actual path metric. Convergence
back in the intrinsic metric on a regular coordinate chart is also
proved, given convergence of its latitude and longitude representatives.
The global regular chart convergence and the final completion isometry
are separate obligations. -/
def IntrinsicCauchy (X : ℕ → Point) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, intrinsicDistance (X i) (X j)<ε
def IntrinsicLimit (X : ℕ → Point) (x : Point) : Prop :=
  Tendsto (fun n => intrinsicDistance (X n) x) atTop (nhds 0)

theorem embed_altitude (x : Point) : embedCoord x 2=(x 2)^3 := by unfold embedCoord; ring
theorem embed_sphere_norm (x : Point) (hx : Regular x) :
    sphereDot (embedCoord x) (embedCoord x)=(x 2)^4 := by
  have he := hx.1
  unfold sphereDot embedCoord at *
  linear_combination (x 2)^4*he
theorem embed_bound (x : Point) (hx : Regular x) (i : Fin 3) :
    |embedCoord x i| ≤ (x 2)^2 := by
  unfold embedCoord
  rw [abs_mul,abs_of_nonneg (sq_nonneg (x 2))]
  simpa using mul_le_mul_of_nonneg_left (regular_coordinate_bound x hx i) (sq_nonneg (x 2))
theorem altitude_cube_bound (x y : Point) (hx : Regular x) (hy : Regular y) :
    |(x 2)^3-(y 2)^3| ≤ 6*intrinsicDistance x y := by
  have h := global_coordinate_bound x y hx hy 2
  rw [embed_altitude,embed_altitude,abs_sub_comm] at h
  exact h
theorem cube_difference_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    |a-b|^3≤|a^3-b^3| := by
  rcases le_total a b with h|h
  · have h1 : a^3≤b^3 := by gcongr
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h1)]
    have hh := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg a)]
  · have h1 : b^3≤a^3 := by gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h)]
theorem altitude_holder_cube (x y : Point) (hx : Regular x) (hy : Regular y) :
    |x 2-y 2|^3≤6*intrinsicDistance x y :=
  (cube_difference_bound _ _ hx.2.le hy.2.le).trans (altitude_cube_bound x y hx hy)
theorem altitude_regular_lipschitz (x y : Point) (hx : Regular x) (hy : Regular y)
    (c : ℝ) (hc : 0<c) (hcx : c≤x 2) (hcy : c≤y 2) :
    |x 2-y 2| ≤ 2*intrinsicDistance x y/c^2 := by
  have hxy : c^2≤x 2*y 2 := by nlinarith [mul_le_mul hcx hcy hc.le hx.2.le]
  have hsx : c^2≤(x 2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcx) (add_nonneg hc.le hx.2.le)]
  have hsy : c^2≤(y 2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcy) (add_nonneg hc.le hy.2.le)]
  have hsum : 3*c^2≤(x 2)^2+x 2*y 2+(y 2)^2 := by linarith
  have he : |(x 2)^3-(y 2)^3|=|x 2-y 2| * ((x 2)^2+x 2*y 2+(y 2)^2) := by
    rw [show (x 2)^3-(y 2)^3=(x 2-y 2)*((x 2)^2+x 2*y 2+(y 2)^2) by ring,abs_mul,abs_of_nonneg (by linarith [sq_nonneg c] : 0 ≤ (x 2)^2+x 2*y 2+(y 2)^2)]
  have hh := mul_le_mul_of_nonneg_left hsum (abs_nonneg (x 2-y 2))
  have hd := altitude_cube_bound x y hx hy
  rw [he] at hd
  apply (le_div_iff₀ (sq_pos_of_ne_zero hc.ne')).2
  nlinarith only [hh,hd]

theorem coordinate_cauchy (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : IntrinsicCauchy X) (i : Fin 3) : CauchySeq (fun n => embedCoord (X n) i) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/6) (by positivity)
  refine ⟨N,?_⟩
  intro a ha b hb
  rw [Real.dist_eq]
  have hd := global_coordinate_bound (X b) (X a) (hX b) (hX a) i
  exact hd.trans_lt (by linarith [hN b hb a ha])
theorem coordinate_limit_exists (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : IntrinsicCauchy X) : ∃ q : Point, ∀ i, Tendsto (fun n => embedCoord (X n) i) atTop (nhds (q i)) := by
  choose q hq using fun i => cauchySeq_tendsto_of_complete (coordinate_cauchy X hX h i)
  exact ⟨q,hq⟩
theorem altitude_cauchy (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : IntrinsicCauchy X) : CauchySeq (fun n => X n 2) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε^3/6) (by positivity)
  refine ⟨N,?_⟩
  intro a ha b hb
  rw [Real.dist_eq]
  have hh := altitude_holder_cube (X a) (X b) (hX a) (hX b)
  have hc : |X a 2-X b 2|^3<ε^3 := hh.trans_lt (by linarith [hN a ha b hb])
  by_contra! hn
  have he : ε^3≤|X a 2-X b 2|^3 := by gcongr
  linarith
theorem altitude_limit_exists (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : IntrinsicCauchy X) : ∃ a : ℝ, Tendsto (fun n => X n 2) atTop (nhds a) :=
  cauchySeq_tendsto_of_complete (altitude_cauchy X hX h)
theorem altitude_limit_range (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (a : ℝ)
    (ha : Tendsto (fun n => X n 2) atTop (nhds a)) : 0≤a ∧ a≤1 := by
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ha (fun n => (hX n).2.le)
  · exact le_of_tendsto_of_tendsto' ha tendsto_const_nhds (fun n => altitude_le_one _ (hX n))
theorem coordinate_limit_altitude (X : ℕ → Point) (a : ℝ) (q : Point)
    (ha : Tendsto (fun n => X n 2) atTop (nhds a))
    (hq : ∀ i, Tendsto (fun n => embedCoord (X n) i) atTop (nhds (q i))) :
    q 2=a^3 := by
  have he := hq 2
  simp_rw [embed_altitude] at he
  exact tendsto_nhds_unique he (ha.pow 3)
theorem coordinate_limit_norm (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (a : ℝ) (q : Point)
    (ha : Tendsto (fun n => X n 2) atTop (nhds a))
    (hq : ∀ i, Tendsto (fun n => embedCoord (X n) i) atTop (nhds (q i))) :
    sphereDot q q=a^4 := by
  have hh := (((hq 0).mul (hq 0)).add ((hq 1).mul (hq 1))).add ((hq 2).mul (hq 2))
  change Tendsto (fun n => sphereDot (embedCoord (X n)) (embedCoord (X n))) atTop (nhds (sphereDot q q)) at hh
  have he : (fun n => sphereDot (embedCoord (X n)) (embedCoord (X n))) = (fun n => (X n 2)^4) := funext fun n => embed_sphere_norm (X n) (hX n)
  rw [he] at hh
  exact tendsto_nhds_unique hh (ha.pow 4)
theorem coordinate_limit_zero (q : Point) (hq : sphereDot q q=0) : q=0 := by
  unfold sphereDot at hq
  have h0 : q 0=0 := by nlinarith [sq_nonneg (q 1),sq_nonneg (q 2)]
  have h1 : q 1=0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 2)]
  have h2 : q 2=0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1)]
  funext i; fin_cases i <;> simp [h0,h1,h2]
def recover (q : Point) (a : ℝ) : Point := fun i => q i/a^2
theorem recover_altitude (q : Point) (a : ℝ) (ha : 0<a) (hq : q 2=a^3) :
    recover q a 2=a := by
  unfold recover; rw [hq]; field_simp [ha.ne']
theorem recover_regular (q : Point) (a : ℝ) (ha : 0<a)
    (h2 : q 2=a^3) (hN : sphereDot q q=a^4) : Regular (recover q a) := by
  refine ⟨?_,?_⟩
  · unfold sphereDot recover at *
    field_simp [ha.ne']
    nlinarith only [hN]
  · rw [recover_altitude q a ha h2]; exact ha
theorem recover_embedding (q : Point) (a : ℝ) (ha : 0<a) (hq : q 2=a^3) :
    embedCoord (recover q a)=q := by
  funext i
  unfold embedCoord
  rw [recover_altitude q a ha hq]
  unfold recover
  field_simp [ha.ne']
theorem coordinate_limit_regular (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (a : ℝ) (q : Point)
    (ha : Tendsto (fun n => X n 2) atTop (nhds a)) (hap : 0<a)
    (hq : ∀ i, Tendsto (fun n => embedCoord (X n) i) atTop (nhds (q i))) :
    ∀ i, Tendsto (fun n => X n i) atTop (nhds (recover q a i)) := by
  intro i
  have he := (hq i).div (ha.pow 2) (pow_ne_zero 2 hap.ne')
  have hf : (fun n => embedCoord (X n) i/(X n 2)^2)=(fun n => X n i) := by
    funext n
    unfold embedCoord
    field_simp [(hX n).2.ne']
  change Tendsto (fun n => embedCoord (X n) i / (X n 2)^2) atTop (nhds (q i / a^2)) at he
  rw [hf] at he
  exact he
theorem limit_dichotomy (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (h : IntrinsicCauchy X) :
    Tendsto (fun n => X n 2) atTop (nhds 0) ∨
      ∃ x : Point, Regular x ∧ ∀ i, Tendsto (fun n => X n i) atTop (nhds (x i)) := by
  obtain ⟨a,ha⟩ := altitude_limit_exists X hX h
  obtain ⟨q,hq⟩ := coordinate_limit_exists X hX h
  have har := altitude_limit_range X hX a ha
  rcases eq_or_lt_of_le har.1 with he|hp
  · left; simpa [← he] using ha
  · right
    exact ⟨recover q a,recover_regular q a hp (coordinate_limit_altitude X a q ha hq) (coordinate_limit_norm X hX a q ha hq),coordinate_limit_regular X hX a q ha hp hq⟩
theorem intrinsic_limit_coordinates (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (x : Point)
    (hx : Regular x) (h : IntrinsicLimit X x) (i : Fin 3) :
    Tendsto (fun n => embedCoord (X n) i) atTop (nhds (embedCoord x i)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h (ε/6) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq]
  have he := global_coordinate_bound x (X n) hx (hX n) i
  rw [distance_symm x (X n)] at he
  have hb := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (global_distance_nonneg _ _ (hX n) hx)] at hb
  exact he.trans_lt (by linarith)
theorem intrinsic_limit_unique (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (x y : Point)
    (hx : Regular x) (hy : Regular y) (h1 : IntrinsicLimit X x) (h2 : IntrinsicLimit X y) :
    x=y := by
  apply embedding_injective_regular hx hy
  intro i
  exact tendsto_nhds_unique (intrinsic_limit_coordinates X hX x hx h1 i) (intrinsic_limit_coordinates X hX y hy h2 i)
theorem boundary_has_no_regular_limit (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h0 : Tendsto (fun n => X n 2) atTop (nhds 0)) (x : Point) (hx : Regular x) :
    ¬IntrinsicLimit X x := by
  intro h
  have he := intrinsic_limit_coordinates X hX x hx h 2
  simp_rw [embed_altitude] at he
  have hh := tendsto_nhds_unique he (h0.pow 3)
  nlinarith [pow_pos hx.2 3]
theorem regular_chart_limit (s p : ℕ → ℝ) (a b : ℝ)
    (hs : ∀ n, 0<s n ∧ s n≤Real.pi/2) (ha : 0<a) (ha' : a≤Real.pi/2)
    (h1 : Tendsto s atTop (nhds a)) (h2 : Tendsto p atTop (nhds b)) :
    IntrinsicLimit (fun n => latitude (s n) (p n)) (latitude a b) := by
  unfold IntrinsicLimit
  have hcos := (Real.continuous_arctan.comp Real.continuous_cos).continuousAt.tendsto.comp h1
  have hca : Tendsto (fun _ : ℕ => Real.arctan (Real.cos a)) atTop (nhds (Real.arctan (Real.cos a))) := tendsto_const_nhds
  have hcb : Tendsto (fun _ : ℕ => b) atTop (nhds b) := tendsto_const_nhds
  have hcp : Tendsto (fun _ : ℕ => |parallelSpeed a|) atTop (nhds |parallelSpeed a|) := tendsto_const_nhds
  have hh := (hcos.sub hca).abs.add ((hcb.sub h2).abs.mul hcp)
  have hb : Tendsto (fun n => |Real.arctan (Real.cos (s n))-Real.arctan (Real.cos a)|+
      |b-p n| * |parallelSpeed a|) atTop (nhds 0) := by
    simpa [Function.comp_def] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => global_distance_nonneg _ _ (latitude_regular _ _ (hs n).1 (hs n).2) (latitude_regular _ _ ha ha'))
    (fun n => distance_le_meridian_parallel _ _ _ _ (hs n).1 ha (hs n).2 ha')
theorem boundary_pair_cauchy (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h0 : Tendsto (fun n => X n 2) atTop (nhds 0))
    (h : IntrinsicCauchy X) (Y : ℕ → Point) (hY : ∀ n, Regular (Y n))
    (hY0 : Tendsto (fun n => Y n 2) atTop (nhds 0)) :
    Tendsto (fun n => intrinsicDistance (X n) (Y n)) atTop (nhds 0) :=
  equator_sequence_same_end X Y hX hY h0 hY0
#print axioms embed_altitude
#print axioms embed_sphere_norm
#print axioms embed_bound
#print axioms altitude_cube_bound
#print axioms cube_difference_bound
#print axioms altitude_holder_cube
#print axioms altitude_regular_lipschitz
#print axioms coordinate_cauchy
#print axioms coordinate_limit_exists
#print axioms altitude_cauchy
#print axioms altitude_limit_exists
#print axioms altitude_limit_range
#print axioms coordinate_limit_altitude
#print axioms coordinate_limit_norm
#print axioms coordinate_limit_zero
#print axioms recover_altitude
#print axioms recover_regular
#print axioms recover_embedding
#print axioms coordinate_limit_regular
#print axioms limit_dichotomy
#print axioms intrinsic_limit_coordinates
#print axioms intrinsic_limit_unique
#print axioms boundary_has_no_regular_limit
#print axioms regular_chart_limit
#print axioms boundary_pair_cauchy
end Manuscript17.Dec17CassiniCauchy
