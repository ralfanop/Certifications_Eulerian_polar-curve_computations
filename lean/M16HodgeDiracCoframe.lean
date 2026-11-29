import M16IntrinsicBridge

/-!
M16 §9.5: exterior calculus and spin connection in the global oriented
quaternionic frame of the round unit three-sphere. Two-form coefficients
are ordered cyclically (23,31,12). The exterior derivatives use the
Koszul formula with the independently verified frame bracket. The spin
representation is the real quaternion model, with complex structure
right multiplication by the first imaginary unit. These are smooth
coordinate expressions; the closed L² domains are a separate problem.
-/

noncomputable section

open M16S3Geometry M16S3Frame M16IntrinsicBridge

namespace M16HodgeDiracCoframe

abbrev R3 := ℝ × ℝ × ℝ

def e1 : R3 := (1,0,0)
def e2 : R3 := (0,1,0)
def e3 : R3 := (0,0,1)

def imagQ (a : R3) : Q := (0,a.1,a.2.1,a.2.2)

def dotC (a b : R3) : ℝ := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

def crossC (a b : R3) : R3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,
   a.2.2*b.1-a.1*b.2.2,
   a.1*b.2.1-a.2.1*b.1)

def bracketC (a b : R3) : R3 := (2:ℝ) • crossC a b

/-- The abstract bracket on coframe coordinates is the actual ambient
bracket of the corresponding left-invariant tangent fields. -/
theorem bracket_realization (x : Q) (a b : R3) :
    frameBracket (imagQ a) (imagQ b) x = qMul x (imagQ (bracketC a b)) := by
  apply Prod.ext
  · simp [frameBracket,imagQ,bracketC,crossC,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [frameBracket,imagQ,bracketC,crossC,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [frameBracket,imagQ,bracketC,crossC,qMul,smul_eq_mul] <;> ring

theorem coframe_metric (x : S3) (a b : R3) :
    qDot (qMul x.val (imagQ a)) (qMul x.val (imagQ b)) = dotC a b := by
  rw [qMul_dot,x.property,one_mul]
  simp [qDot,imagQ,dotC]

structure TwoForm where
  coeff : Fields

def evalOne (v : Fields) (a : R3) (x : Q) : ℝ :=
  v.1 x*a.1+v.2.1 x*a.2.1+v.2.2 x*a.2.2

def evalTwo (w : TwoForm) (a b : R3) (x : Q) : ℝ :=
  evalOne w.coeff (crossC a b) x

/-- Wedge of a one-form and a two-form evaluated on the oriented frame. -/
def wedgeVolume (v : Fields) (w : TwoForm) (x : Q) : ℝ :=
  evalOne v e1 x * evalTwo w e2 e3 x +
  evalOne v e2 x * evalTwo w e3 e1 x +
  evalOne v e3 x * evalTwo w e1 e2 x

def starOne (v : Fields) : TwoForm := ⟨v⟩
def starTwo (w : TwoForm) : Fields := w.coeff

/-- The Hodge star in this orthonormal oriented frame satisfies the
defining wedge/metric pairing, not just an involution identity. -/
theorem star_wedge_metric (v w : Fields) (x : Q) :
    wedgeVolume v (starOne w) x =
      dotC (v.1 x,v.2.1 x,v.2.2 x) (w.1 x,w.2.1 x,w.2.2 x) := by
  simp [wedgeVolume,evalOne,evalTwo,starOne,crossC,dotC,e1,e2,e3]

theorem star_two_wedge_metric (v w : TwoForm) (x : Q) :
    wedgeVolume (starTwo w) v x =
      dotC (v.coeff.1 x,v.coeff.2.1 x,v.coeff.2.2 x)
        (w.coeff.1 x,w.coeff.2.1 x,w.coeff.2.2 x) := by
  simp [wedgeVolume,evalOne,evalTwo,starTwo,crossC,dotC,e1,e2,e3] <;> ring

theorem star_square_one (v : Fields) : starTwo (starOne v) = v := rfl

theorem star_square_two (w : TwoForm) : starOne (starTwo w) = w := by
  cases w
  rfl

/-- Exterior derivative on a pair of left-invariant fields, using the
Koszul expression X(alpha(Y))-Y(alpha(X))-alpha([X,Y]). -/
def dOneEval (v : Fields) (a b : R3) (x : Q) : ℝ :=
  frameDeriv (imagQ a) (evalOne v b) x -
    frameDeriv (imagQ b) (evalOne v a) x - evalOne v (bracketC a b) x

def dOne (v : Fields) : TwoForm :=
  ⟨(dOneEval v e2 e3,dOneEval v e3 e1,dOneEval v e1 e2)⟩

/-- Exterior derivative of a two-form, with all three bracket terms. -/
def dTwo (w : TwoForm) (x : Q) : ℝ :=
  frameDeriv (imagQ e1) (evalTwo w e2 e3) x +
  frameDeriv (imagQ e2) (evalTwo w e3 e1) x +
  frameDeriv (imagQ e3) (evalTwo w e1 e2) x -
  evalTwo w (bracketC e1 e2) e3 x -
  evalTwo w (bracketC e2 e3) e1 x -
  evalTwo w (bracketC e3 e1) e2 x

def dZero (f : Q → ℝ) : Fields :=
  (frameDeriv (imagQ e1) f,frameDeriv (imagQ e2) f,frameDeriv (imagQ e3) f)

theorem star_dOne_eq_curl (v : Fields) : starTwo (dOne v) = curlFrame v := by
  have h1 : evalOne v (1,0,0) = v.1 := funext fun y => by simp [evalOne]
  have h2 : evalOne v (0,1,0) = v.2.1 := funext fun y => by simp [evalOne]
  have h3 : evalOne v (0,0,1) = v.2.2 := funext fun y => by simp [evalOne]
  apply Prod.ext
  · funext x
    simp [starTwo,dOne,dOneEval,evalOne,bracketC,crossC,imagQ,e1,e2,e3,curlFrame,qi,qj,qk,smul_eq_mul,h1,h2,h3] <;> ring
  · apply Prod.ext
    · funext x
      simp [starTwo,dOne,dOneEval,evalOne,bracketC,crossC,imagQ,e1,e2,e3,curlFrame,qi,qj,qk,smul_eq_mul,h1,h2,h3] <;> ring
    · funext x
      simp [starTwo,dOne,dOneEval,evalOne,bracketC,crossC,imagQ,e1,e2,e3,curlFrame,qi,qj,qk,smul_eq_mul,h1,h2,h3] <;> ring

def deltaOne (v : Fields) (x : Q) : ℝ := -dTwo (starOne v) x

def deltaTwo (w : TwoForm) : Fields := starTwo (dOne (starTwo w))

theorem delta_one_eq_codiff (v : Fields) : deltaOne v = codiffFrame v := by
  have h1 : evalOne v (1,0,0) = v.1 := funext fun y => by simp [evalOne]
  have h2 : evalOne v (0,1,0) = v.2.1 := funext fun y => by simp [evalOne]
  have h3 : evalOne v (0,0,1) = v.2.2 := funext fun y => by simp [evalOne]
  have hT : ∀ (w : TwoForm) (a b : R3), evalTwo w a b = evalOne w.coeff (crossC a b) :=
    fun _ _ _ => rfl
  funext x
  simp [deltaOne,dTwo,starOne,evalTwo,evalOne,bracketC,crossC,imagQ,e1,e2,e3,codiffFrame,qi,qj,qk,smul_eq_mul,h1,h2,h3,hT] <;> ring

theorem d_zero_eq_grad (f : Q → ℝ) : dZero f = gradFrame f := rfl

def laplaceOne (v : Fields) : Fields :=
  dZero (deltaOne v) + deltaTwo (dOne v)

theorem laplace_one_eq_hodge (v : Fields) : laplaceOne v = hodgeFrame v := by
  unfold laplaceOne deltaTwo hodgeFrame
  rw [d_zero_eq_grad,delta_one_eq_codiff,star_dOne_eq_curl,star_dOne_eq_curl]
  exact add_comm _ _

/-- Descent of the exterior-calculus expression to the sphere for
differentiable extensions satisfying the second-order hypotheses. -/
theorem laplace_restriction (v w : Fields) (hv : Smooth1 v) (hw : Smooth1 w)
    (hc : Smooth1 (curlFrame v)) (hc' : Smooth1 (curlFrame w))
    (hd : Differentiable ℝ (codiffFrame v)) (hd' : Differentiable ℝ (codiffFrame w))
    (h : SameFields v w) : SameFields (laplaceOne v) (laplaceOne w) := by
  rw [laplace_one_eq_hodge,laplace_one_eq_hodge]
  exact hodge_restriction v w hv hw hc hc' hd hd' h

/-- Koszul's formula for the Levi-Civita connection of the left invariant
metric, with constant frame coefficients. -/
def koszulC (a b c : R3) : ℝ :=
  (dotC (bracketC a b) c - dotC (bracketC b c) a +
    dotC (bracketC c a) b) / 2

theorem koszul_half_bracket (a b c : R3) :
    koszulC a b c = dotC (crossC a b) c := by
  simp [koszulC,bracketC,dotC,crossC,smul_eq_mul] <;> ring

/-- Clifford multiplication in the quaternionic spin representation. -/
def cliff (a : R3) (s : Q) : Q := qMul (imagQ a) s

theorem clifford_anticommutator (a b : R3) (s : Q) :
    cliff a (cliff b s) + cliff b (cliff a s) = (-2 * dotC a b) • s := by
  apply Prod.ext
  · simp [cliff,imagQ,dotC,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [cliff,imagQ,dotC,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [cliff,imagQ,dotC,qMul,smul_eq_mul] <;> ring

def spinI (s : Q) : Q := qMul s qi

theorem spin_complex_structure (s : Q) : spinI (spinI s) = -s := by
  apply Prod.ext
  · simp [spinI,qMul,qi]
  · apply Prod.ext
    · simp [spinI,qMul,qi]
    · apply Prod.ext <;> simp [spinI,qMul,qi]

theorem cliff_complex_linear (a : R3) (s : Q) :
    cliff a (spinI s) = spinI (cliff a s) := by
  unfold cliff spinI
  exact (qMul_assoc _ _ _).symm

/-- Spin lift: the sum over the three cyclic skew pairs, i.e. the
usual quarter-sum over all ordered indices of the connection. -/
def spinConnection (a : R3) (s : Q) : Q :=
  (koszulC a e2 e3 / 2) • cliff e2 (cliff e3 s) +
  (koszulC a e3 e1 / 2) • cliff e3 (cliff e1 s) +
  (koszulC a e1 e2 / 2) • cliff e1 (cliff e2 s)

theorem spin_connection_half_cliff (a : R3) (s : Q) :
    spinConnection a s = (1/2:ℝ) • cliff a s := by
  simp only [spinConnection,koszul_half_bracket]
  apply Prod.ext
  · simp [dotC,crossC,e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [dotC,crossC,e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [dotC,crossC,e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring

/-- Dirac operator with actual spin connection, evaluated on the
spinor and its three directional derivatives. -/
def diracAt (s a b c : Q) : Q :=
  cliff e1 (a + spinConnection e1 s) +
  cliff e2 (b + spinConnection e2 s) +
  cliff e3 (c + spinConnection e3 s)

theorem dirac_connection_shift (s a b c : Q) :
    diracAt s a b c =
      cliff e1 a + cliff e2 b + cliff e3 c - (3/2:ℝ) • s := by
  simp only [diracAt,spin_connection_half_cliff]
  apply Prod.ext
  · simp [e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [e1,e2,e3,cliff,imagQ,qMul,smul_eq_mul] <;> ring

def spinDeriv (j : Q) (f : Q → Q) (x : Q) : Q :=
  (frameDeriv j (fun y => (f y).1) x,
   frameDeriv j (fun y => (f y).2.1) x,
   frameDeriv j (fun y => (f y).2.2.1) x,
   frameDeriv j (fun y => (f y).2.2.2) x)

def diracFrame (f : Q → Q) (x : Q) : Q :=
  diracAt (f x) (spinDeriv qi f x) (spinDeriv qj f x) (spinDeriv qk f x)

def SmoothSpinor (f : Q → Q) : Prop :=
  Differentiable ℝ (fun y => (f y).1) ∧
  Differentiable ℝ (fun y => (f y).2.1) ∧
  Differentiable ℝ (fun y => (f y).2.2.1) ∧
  Differentiable ℝ (fun y => (f y).2.2.2)

theorem dirac_restriction (f g : Q → Q) (hf : SmoothSpinor f) (hg : SmoothSpinor g)
    (h : ∀ x : S3, f x.val = g x.val) (x : S3) :
    diracFrame f x.val = diracFrame g x.val := by
  obtain ⟨h11,h12,h13⟩ := frameDeriv_restriction_three x _ _ hf.1 hg.1
    (fun y => congrArg Prod.fst (h y))
  obtain ⟨h21,h22,h23⟩ := frameDeriv_restriction_three x _ _ hf.2.1 hg.2.1
    (fun y => congrArg (fun z : Q => z.2.1) (h y))
  obtain ⟨h31,h32,h33⟩ := frameDeriv_restriction_three x _ _ hf.2.2.1 hg.2.2.1
    (fun y => congrArg (fun z : Q => z.2.2.1) (h y))
  obtain ⟨h41,h42,h43⟩ := frameDeriv_restriction_three x _ _ hf.2.2.2 hg.2.2.2
    (fun y => congrArg (fun z : Q => z.2.2.2) (h y))
  simp only [diracFrame,spinDeriv,h x,h11,h12,h13,h21,h22,h23,h31,h32,h33,h41,h42,h43]

#print axioms bracket_realization
#print axioms coframe_metric
#print axioms star_wedge_metric
#print axioms star_two_wedge_metric
#print axioms star_square_one
#print axioms star_square_two
#print axioms star_dOne_eq_curl
#print axioms delta_one_eq_codiff
#print axioms d_zero_eq_grad
#print axioms laplace_one_eq_hodge
#print axioms laplace_restriction
#print axioms koszul_half_bracket
#print axioms clifford_anticommutator
#print axioms spin_complex_structure
#print axioms cliff_complex_linear
#print axioms spin_connection_half_cliff
#print axioms dirac_connection_shift
#print axioms dirac_restriction

end M16HodgeDiracCoframe
