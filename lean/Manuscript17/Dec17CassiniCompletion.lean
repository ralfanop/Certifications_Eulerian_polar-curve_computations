import Mathlib
import Manuscript17.Dec17CassiniCauchy

noncomputable section
namespace Manuscript17.Dec17CassiniCompletion
open Set Filter Real
open Manuscript17.CassiniPolynomialLift Manuscript17.CassiniMeridian
open Manuscript17.CassiniIntrinsicPath Manuscript17.CassiniIntrinsicMetric
open Manuscript17.CassiniIntrinsicSeparation Manuscript17.Dec16CassiniGlobalMetric
open Manuscript17.Dec17CassiniCauchy

/-! thm:m17-curvature-area. Classification of Cauchy representatives
for the actual regular-lobe path metric. Compactness of a bounded
longitude interval is taken from Mathlib. No proof of general metric
completion theory is repeated. -/
def EndsAtVertex (X : ℕ → Point) : Prop :=
  Tendsto (fun n => X n 2) atTop (nhds 0)
def Equivalent (X Y : ℕ → Point) : Prop :=
  Tendsto (fun n => intrinsicDistance (X n) (Y n)) atTop (nhds 0)
def vertexSeq (n : ℕ) : Point := latitude (1/((n:ℝ)+1)) 0

theorem latitude_continuous (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => latitude p.1 p.2 i) := by
  fin_cases i <;> simp [latitude] <;> fun_prop

theorem latitude_coordinate_limit (s p : ℕ → ℝ) (a b : ℝ)
    (hs : Tendsto s atTop (nhds a)) (hp : Tendsto p atTop (nhds b)) (i : Fin 3) :
    Tendsto (fun n => latitude (s n) (p n) i) atTop (nhds (latitude a b i)) := by
  exact (latitude_continuous i).continuousAt.tendsto.comp (hs.prodMk_nhds hp)

theorem longitude_subsequence (X : ℕ → Point) :
    ∃ b ∈ Icc (-Real.pi) Real.pi, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => lon (X (φ n))) atTop (nhds b) := by
  have hm : ∀ n, lon (X n) ∈ Icc (-Real.pi) Real.pi := fun n => longitude_range (X n)
  obtain ⟨b,hb,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨b,hb,φ,hφ,ht⟩

theorem lat_coordinate_limit (X : ℕ → Point) (x : Point)
    (h : Tendsto (fun n => X n 2) atTop (nhds (x 2))) :
    Tendsto (fun n => lat (X n)) atTop (nhds (lat x)) :=
  Real.continuous_arcsin.continuousAt.tendsto.comp h

theorem regular_subsequence_limit (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (x : Point) (hx : Regular x) (h : ∀ i, Tendsto (fun n => X n i) atTop (nhds (x i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IntrinsicLimit (fun n => X (φ n)) x := by
  obtain ⟨b,hb,φ,hφ,hp⟩ := longitude_subsequence X
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hs : Tendsto (fun n => lat (X (φ n))) atTop (nhds (lat x)) :=
    (lat_coordinate_limit X x (h 2)).comp hφt
  have he : ∀ n, latitude (lat (X (φ n))) (lon (X (φ n)))=X (φ n) :=
    fun n => latitude_inverse _ (hX _)
  have hl := regular_chart_limit (fun n => lat (X (φ n))) (fun n => lon (X (φ n)))
    (lat x) b (fun n => ⟨lat_positive _ (hX _),lat_upper _⟩)
    (lat_positive x hx) (lat_upper x) hs hp
  have hx' : latitude (lat x) b=x := by
    funext i
    have ht := latitude_coordinate_limit _ _ _ _ hs hp i
    have hfun : (fun n => latitude (lat (X (φ n))) (lon (X (φ n))) i) =
        (fun n => X (φ n) i) := funext fun n => congrFun (he n) i
    rw [hfun] at ht
    exact tendsto_nhds_unique ht ((h i).comp hφt)
  rw [hx'] at hl
  have hf : (fun n => latitude (lat (X (φ n))) (lon (X (φ n)))) = (fun n => X (φ n)) := funext he
  rw [hf] at hl
  exact ⟨φ,hφ,hl⟩

theorem cauchy_subsequence_upgrade (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hC : IntrinsicCauchy X) (x : Point) (hx : Regular x)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (h : IntrinsicLimit (fun n => X (φ n)) x) :
    IntrinsicLimit X x := by
  unfold IntrinsicLimit at *
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 h (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  let k := max N M
  have hkN : N ≤ φ k := (le_max_left N M).trans (hφ.id_le k)
  have hkM : M ≤ k := le_max_right N M
  have he := hM k hkM
  change dist (intrinsicDistance (X (φ k)) x) 0 < ε/2 at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (global_distance_nonneg _ _ (hX _) hx)] at he
  have ht := global_distance_triangle (X n) (X (φ k)) x (hX n) (hX _) hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (global_distance_nonneg _ _ (hX n) hx)]
  linarith [hN n hn (φ k) hkN]

theorem regular_coordinate_upgrade (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hC : IntrinsicCauchy X) (x : Point) (hx : Regular x)
    (h : ∀ i, Tendsto (fun n => X n i) atTop (nhds (x i))) : IntrinsicLimit X x := by
  obtain ⟨φ,hφ,hlim⟩ := regular_subsequence_limit X hX x hx h
  exact cauchy_subsequence_upgrade X hX hC x hx φ hφ hlim

theorem full_cauchy_classification (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hC : IntrinsicCauchy X) :
    EndsAtVertex X ∨ ∃ x : Point, Regular x ∧ IntrinsicLimit X x := by
  rcases limit_dichotomy X hX hC with h|⟨x,hx,hlim⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hx,regular_coordinate_upgrade X hX hC x hx hlim⟩

theorem vertex_regular (n : ℕ) : Regular (vertexSeq n) := by
  unfold vertexSeq
  have hp : 0 < (n:ℝ)+1 := by positivity
  have h1 : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hp).2 (by simp)
  exact latitude_regular _ _ (by positivity) (h1.trans (by linarith [Real.pi_gt_three]))

theorem vertex_altitude_zero : EndsAtVertex vertexSeq := by
  unfold EndsAtVertex
  have h : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds 0) := by
    first
    | exact tendsto_one_div_add_atTop_nhds_zero_nat
    | simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.add_const 1)
  simpa [vertexSeq,latitude,Function.comp_def] using Real.continuous_sin.continuousAt.tendsto.comp h

theorem vertex_equivalence (X : ℕ → Point) (hX : ∀ n, Regular (X n)) (h : EndsAtVertex X) :
    Equivalent X vertexSeq :=
  equator_sequence_same_end X vertexSeq hX vertex_regular h vertex_altitude_zero

theorem boundary_cauchy (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : EndsAtVertex X) : IntrinsicCauchy X := by
  have ht : Tendsto (fun n => lat (X n)) atTop (nhds 0) := by
    simpa [lat,Function.comp_def] using Real.continuous_arcsin.continuousAt.tendsto.comp h
  have hb := boundary_bound_tendsto
  unfold IntrinsicCauchy
  intro ε hε
  have hh : ∀ᶠ p : ℝ × ℝ in nhds (0,0),
      |Real.arctan (Real.cos p.1)-Real.arctan (Real.cos p.2)|+
        2*Real.pi*|parallelSpeed p.2| < ε :=
    hb (Iio_mem_nhds hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht δ hδ
  refine ⟨N,?_⟩
  intro i hi j hj
  have hp : (lat (X i),lat (X j)) ∈ Metric.ball (0,0) δ := by
    change dist (lat (X i),lat (X j)) (0,0) < δ
    rw [Prod.dist_eq]
    exact max_lt (hN i hi) (hN j hj)
  exact (global_boundary_bound (X i) (X j) (hX i) (hX j)).trans_lt (hball hp)

theorem vertex_cauchy : IntrinsicCauchy vertexSeq :=
  boundary_cauchy vertexSeq vertex_regular vertex_altitude_zero

theorem equivalent_embedding (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (h : Equivalent X Y) (i : Fin 3) :
    Tendsto (fun n => embedCoord (Y n) i-embedCoord (X n) i) atTop (nhds 0) := by
  unfold Equivalent at h
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h (ε/6) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq,sub_zero]
  have hd := global_coordinate_bound (X n) (Y n) (hX n) (hY n) i
  have he := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (global_distance_nonneg _ _ (hX n) (hY n))] at he
  exact hd.trans_lt (by linarith)

theorem equivalent_altitude (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (h : Equivalent X Y) :
    Tendsto (fun n => X n 2-Y n 2) atTop (nhds 0) := by
  unfold Equivalent at h
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h (ε^3/6) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq,sub_zero]
  have hd := altitude_holder_cube (X n) (Y n) (hX n) (hY n)
  have he := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (global_distance_nonneg _ _ (hX n) (hY n))] at he
  have hf : |X n 2-Y n 2|^3 < ε^3 := hd.trans_lt (by linarith)
  by_contra! hn'
  have hh : ε^3 ≤ |X n 2-Y n 2|^3 := by gcongr
  linarith

theorem equivalent_preserves_end (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (h : Equivalent X Y) (hx : EndsAtVertex X) :
    EndsAtVertex Y := by
  unfold EndsAtVertex at *
  have he := hx.sub (equivalent_altitude X Y hX hY h)
  have hf : (fun n => X n 2-(X n 2-Y n 2)) = (fun n => Y n 2) := by funext n; ring
  rw [hf,sub_zero] at he
  exact he

theorem equivalent_vertex_iff (X : ℕ → Point) (hX : ∀ n, Regular (X n)) :
    Equivalent X vertexSeq ↔ EndsAtVertex X := by
  constructor
  · intro h
    have h' : Equivalent vertexSeq X := by
      unfold Equivalent at *
      simpa only [distance_symm] using h
    exact equivalent_preserves_end vertexSeq X vertex_regular hX h' vertex_altitude_zero
  · exact vertex_equivalence X hX

theorem regular_constant_equivalence (X : ℕ → Point) (x : Point) :
    Equivalent X (fun _ => x) ↔ IntrinsicLimit X x := Iff.rfl

theorem regular_limits_equivalent (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (x : Point) (hx : Regular x)
    (h1 : IntrinsicLimit X x) (h2 : IntrinsicLimit Y x) : Equivalent X Y := by
  unfold Equivalent IntrinsicLimit at *
  have hh := h1.add h2
  have hz : Tendsto (fun n => intrinsicDistance (X n) x+intrinsicDistance (Y n) x) atTop (nhds 0) := by simpa using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => global_distance_nonneg _ _ (hX n) (hY n))
    (fun n => by simpa only [distance_symm x (Y n)] using global_distance_triangle (X n) x (Y n) (hX n) hx (hY n))

theorem equivalent_regular_limit (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (x : Point) (hx : Regular x)
    (h : Equivalent X Y) (h1 : IntrinsicLimit X x) : IntrinsicLimit Y x := by
  unfold Equivalent IntrinsicLimit at *
  have hh := h.add h1
  have hz : Tendsto (fun n => intrinsicDistance (X n) (Y n)+intrinsicDistance (X n) x) atTop (nhds 0) := by simpa using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => global_distance_nonneg _ _ (hY n) hx)
    (fun n => by simpa only [distance_symm (Y n) (X n)] using global_distance_triangle (Y n) (X n) x (hY n) (hX n) hx)

theorem regular_vertex_distinct (x : Point) (hx : Regular x) :
    ¬ Equivalent vertexSeq (fun _ => x) :=
  boundary_has_no_regular_limit vertexSeq vertex_regular vertex_altitude_zero x hx

theorem representative_exists (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hC : IntrinsicCauchy X) :
    Equivalent X vertexSeq ∨ ∃ x : Point, Regular x ∧ Equivalent X (fun _ => x) := by
  rcases full_cauchy_classification X hX hC with h|⟨x,hx,hl⟩
  · exact Or.inl (vertex_equivalence X hX h)
  · exact Or.inr ⟨x,hx,hl⟩

theorem representative_regular_unique (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (x y : Point) (hx : Regular x) (hy : Regular y)
    (h1 : Equivalent X (fun _ => x)) (h2 : Equivalent X (fun _ => y)) : x=y :=
  intrinsic_limit_unique X hX x y hx hy h1 h2

theorem vertex_representative_exclusive (X : ℕ → Point) (hX : ∀ n, Regular (X n))
    (h : Equivalent X vertexSeq) : ¬ ∃ x : Point, Regular x ∧ Equivalent X (fun _ => x) := by
  rintro ⟨x,hx,hlim⟩
  exact boundary_has_no_regular_limit X hX ((equivalent_vertex_iff X hX).mp h) x hx hlim

theorem unique_added_class (X Y : ℕ → Point) (hX : ∀ n, Regular (X n))
    (hY : ∀ n, Regular (Y n)) (hx : EndsAtVertex X) (hy : EndsAtVertex Y) :
    Equivalent X Y := equator_sequence_same_end X Y hX hY hx hy

#print axioms latitude_continuous
#print axioms latitude_coordinate_limit
#print axioms longitude_subsequence
#print axioms lat_coordinate_limit
#print axioms regular_subsequence_limit
#print axioms cauchy_subsequence_upgrade
#print axioms regular_coordinate_upgrade
#print axioms full_cauchy_classification
#print axioms vertex_regular
#print axioms vertex_altitude_zero
#print axioms vertex_equivalence
#print axioms boundary_cauchy
#print axioms vertex_cauchy
#print axioms equivalent_embedding
#print axioms equivalent_altitude
#print axioms equivalent_preserves_end
#print axioms equivalent_vertex_iff
#print axioms regular_constant_equivalence
#print axioms regular_limits_equivalent
#print axioms equivalent_regular_limit
#print axioms regular_vertex_distinct
#print axioms representative_exists
#print axioms representative_regular_unique
#print axioms vertex_representative_exclusive
#print axioms unique_added_class
end Manuscript17.Dec17CassiniCompletion
