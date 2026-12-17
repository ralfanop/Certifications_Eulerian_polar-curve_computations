import M16GaussianResonance

/-! Exact finite specialization audit of the M16 Gaussian resonance model.
The parameter t is symbolic; these are indexed regression declarations,
not independent general theorems. -/
noncomputable section
open M16GaussianResonance Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16ShiftedMaxwellAudit

theorem level_00 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨0,⟨2,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨0,⟨-4,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -32+lam*Real.exp (-4*t) ∧
    shiftedEigen t lam k = -32+lam*Real.exp (-4*t) := by
  dsimp only
  have he : -t * ((((0:ℕ):ℝ)+2)^2) = -4*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_01 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨1,⟨3,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨1,⟨-6,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -72+lam*Real.exp (-9*t) ∧
    shiftedEigen t lam k = -72+lam*Real.exp (-9*t) := by
  dsimp only
  have he : -t * ((((1:ℕ):ℝ)+2)^2) = -9*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_02 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨2,⟨4,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨2,⟨-8,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -128+lam*Real.exp (-16*t) ∧
    shiftedEigen t lam k = -128+lam*Real.exp (-16*t) := by
  dsimp only
  have he : -t * ((((2:ℕ):ℝ)+2)^2) = -16*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_03 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨3,⟨5,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨3,⟨-10,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -200+lam*Real.exp (-25*t) ∧
    shiftedEigen t lam k = -200+lam*Real.exp (-25*t) := by
  dsimp only
  have he : -t * ((((3:ℕ):ℝ)+2)^2) = -25*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_04 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨4,⟨6,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨4,⟨-12,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -288+lam*Real.exp (-36*t) ∧
    shiftedEigen t lam k = -288+lam*Real.exp (-36*t) := by
  dsimp only
  have he : -t * ((((4:ℕ):ℝ)+2)^2) = -36*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_05 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨5,⟨7,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨5,⟨-14,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -392+lam*Real.exp (-49*t) ∧
    shiftedEigen t lam k = -392+lam*Real.exp (-49*t) := by
  dsimp only
  have he : -t * ((((5:ℕ):ℝ)+2)^2) = -49*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_06 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨6,⟨8,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨6,⟨-16,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -512+lam*Real.exp (-64*t) ∧
    shiftedEigen t lam k = -512+lam*Real.exp (-64*t) := by
  dsimp only
  have he : -t * ((((6:ℕ):ℝ)+2)^2) = -64*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_07 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨7,⟨9,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨7,⟨-18,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -648+lam*Real.exp (-81*t) ∧
    shiftedEigen t lam k = -648+lam*Real.exp (-81*t) := by
  dsimp only
  have he : -t * ((((7:ℕ):ℝ)+2)^2) = -81*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_08 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨8,⟨10,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨8,⟨-20,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -800+lam*Real.exp (-100*t) ∧
    shiftedEigen t lam k = -800+lam*Real.exp (-100*t) := by
  dsimp only
  have he : -t * ((((8:ℕ):ℝ)+2)^2) = -100*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_09 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨9,⟨11,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨9,⟨-22,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -968+lam*Real.exp (-121*t) ∧
    shiftedEigen t lam k = -968+lam*Real.exp (-121*t) := by
  dsimp only
  have he : -t * ((((9:ℕ):ℝ)+2)^2) = -121*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_10 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨10,⟨12,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨10,⟨-24,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -1152+lam*Real.exp (-144*t) ∧
    shiftedEigen t lam k = -1152+lam*Real.exp (-144*t) := by
  dsimp only
  have he : -t * ((((10:ℕ):ℝ)+2)^2) = -144*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_11 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨11,⟨13,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨11,⟨-26,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -1352+lam*Real.exp (-169*t) ∧
    shiftedEigen t lam k = -1352+lam*Real.exp (-169*t) := by
  dsimp only
  have he : -t * ((((11:ℕ):ℝ)+2)^2) = -169*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_12 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨12,⟨14,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨12,⟨-28,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -1568+lam*Real.exp (-196*t) ∧
    shiftedEigen t lam k = -1568+lam*Real.exp (-196*t) := by
  dsimp only
  have he : -t * ((((12:ℕ):ℝ)+2)^2) = -196*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_13 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨13,⟨15,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨13,⟨-30,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -1800+lam*Real.exp (-225*t) ∧
    shiftedEigen t lam k = -1800+lam*Real.exp (-225*t) := by
  dsimp only
  have he : -t * ((((13:ℕ):ℝ)+2)^2) = -225*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_14 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨14,⟨16,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨14,⟨-32,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -2048+lam*Real.exp (-256*t) ∧
    shiftedEigen t lam k = -2048+lam*Real.exp (-256*t) := by
  dsimp only
  have he : -t * ((((14:ℕ):ℝ)+2)^2) = -256*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_15 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨15,⟨17,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨15,⟨-34,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -2312+lam*Real.exp (-289*t) ∧
    shiftedEigen t lam k = -2312+lam*Real.exp (-289*t) := by
  dsimp only
  have he : -t * ((((15:ℕ):ℝ)+2)^2) = -289*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_16 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨16,⟨18,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨16,⟨-36,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -2592+lam*Real.exp (-324*t) ∧
    shiftedEigen t lam k = -2592+lam*Real.exp (-324*t) := by
  dsimp only
  have he : -t * ((((16:ℕ):ℝ)+2)^2) = -324*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_17 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨17,⟨19,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨17,⟨-38,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -2888+lam*Real.exp (-361*t) ∧
    shiftedEigen t lam k = -2888+lam*Real.exp (-361*t) := by
  dsimp only
  have he : -t * ((((17:ℕ):ℝ)+2)^2) = -361*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_18 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨18,⟨20,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨18,⟨-40,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -3200+lam*Real.exp (-400*t) ∧
    shiftedEigen t lam k = -3200+lam*Real.exp (-400*t) := by
  dsimp only
  have he : -t * ((((18:ℕ):ℝ)+2)^2) = -400*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_19 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨19,⟨21,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨19,⟨-42,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -3528+lam*Real.exp (-441*t) ∧
    shiftedEigen t lam k = -3528+lam*Real.exp (-441*t) := by
  dsimp only
  have he : -t * ((((19:ℕ):ℝ)+2)^2) = -441*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_20 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨20,⟨22,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨20,⟨-44,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -3872+lam*Real.exp (-484*t) ∧
    shiftedEigen t lam k = -3872+lam*Real.exp (-484*t) := by
  dsimp only
  have he : -t * ((((20:ℕ):ℝ)+2)^2) = -484*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_21 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨21,⟨23,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨21,⟨-46,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -4232+lam*Real.exp (-529*t) ∧
    shiftedEigen t lam k = -4232+lam*Real.exp (-529*t) := by
  dsimp only
  have he : -t * ((((21:ℕ):ℝ)+2)^2) = -529*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_22 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨22,⟨24,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨22,⟨-48,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -4608+lam*Real.exp (-576*t) ∧
    shiftedEigen t lam k = -4608+lam*Real.exp (-576*t) := by
  dsimp only
  have he : -t * ((((22:ℕ):ℝ)+2)^2) = -576*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_23 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨23,⟨25,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨23,⟨-50,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -5000+lam*Real.exp (-625*t) ∧
    shiftedEigen t lam k = -5000+lam*Real.exp (-625*t) := by
  dsimp only
  have he : -t * ((((23:ℕ):ℝ)+2)^2) = -625*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_24 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨24,⟨26,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨24,⟨-52,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -5408+lam*Real.exp (-676*t) ∧
    shiftedEigen t lam k = -5408+lam*Real.exp (-676*t) := by
  dsimp only
  have he : -t * ((((24:ℕ):ℝ)+2)^2) = -676*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_25 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨25,⟨27,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨25,⟨-54,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -5832+lam*Real.exp (-729*t) ∧
    shiftedEigen t lam k = -5832+lam*Real.exp (-729*t) := by
  dsimp only
  have he : -t * ((((25:ℕ):ℝ)+2)^2) = -729*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_26 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨26,⟨28,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨26,⟨-56,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -6272+lam*Real.exp (-784*t) ∧
    shiftedEigen t lam k = -6272+lam*Real.exp (-784*t) := by
  dsimp only
  have he : -t * ((((26:ℕ):ℝ)+2)^2) = -784*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_27 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨27,⟨29,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨27,⟨-58,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -6728+lam*Real.exp (-841*t) ∧
    shiftedEigen t lam k = -6728+lam*Real.exp (-841*t) := by
  dsimp only
  have he : -t * ((((27:ℕ):ℝ)+2)^2) = -841*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_28 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨28,⟨30,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨28,⟨-60,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -7200+lam*Real.exp (-900*t) ∧
    shiftedEigen t lam k = -7200+lam*Real.exp (-900*t) := by
  dsimp only
  have he : -t * ((((28:ℕ):ℝ)+2)^2) = -900*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_29 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨29,⟨31,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨29,⟨-62,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -7688+lam*Real.exp (-961*t) ∧
    shiftedEigen t lam k = -7688+lam*Real.exp (-961*t) := by
  dsimp only
  have he : -t * ((((29:ℕ):ℝ)+2)^2) = -961*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_30 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨30,⟨32,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨30,⟨-64,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -8192+lam*Real.exp (-1024*t) ∧
    shiftedEigen t lam k = -8192+lam*Real.exp (-1024*t) := by
  dsimp only
  have he : -t * ((((30:ℕ):ℝ)+2)^2) = -1024*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_31 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨31,⟨33,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨31,⟨-66,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -8712+lam*Real.exp (-1089*t) ∧
    shiftedEigen t lam k = -8712+lam*Real.exp (-1089*t) := by
  dsimp only
  have he : -t * ((((31:ℕ):ℝ)+2)^2) = -1089*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_32 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨32,⟨34,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨32,⟨-68,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -9248+lam*Real.exp (-1156*t) ∧
    shiftedEigen t lam k = -9248+lam*Real.exp (-1156*t) := by
  dsimp only
  have he : -t * ((((32:ℕ):ℝ)+2)^2) = -1156*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_33 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨33,⟨35,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨33,⟨-70,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -9800+lam*Real.exp (-1225*t) ∧
    shiftedEigen t lam k = -9800+lam*Real.exp (-1225*t) := by
  dsimp only
  have he : -t * ((((33:ℕ):ℝ)+2)^2) = -1225*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_34 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨34,⟨36,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨34,⟨-72,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -10368+lam*Real.exp (-1296*t) ∧
    shiftedEigen t lam k = -10368+lam*Real.exp (-1296*t) := by
  dsimp only
  have he : -t * ((((34:ℕ):ℝ)+2)^2) = -1296*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_35 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨35,⟨37,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨35,⟨-74,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -10952+lam*Real.exp (-1369*t) ∧
    shiftedEigen t lam k = -10952+lam*Real.exp (-1369*t) := by
  dsimp only
  have he : -t * ((((35:ℕ):ℝ)+2)^2) = -1369*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_36 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨36,⟨38,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨36,⟨-76,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -11552+lam*Real.exp (-1444*t) ∧
    shiftedEigen t lam k = -11552+lam*Real.exp (-1444*t) := by
  dsimp only
  have he : -t * ((((36:ℕ):ℝ)+2)^2) = -1444*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_37 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨37,⟨39,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨37,⟨-78,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -12168+lam*Real.exp (-1521*t) ∧
    shiftedEigen t lam k = -12168+lam*Real.exp (-1521*t) := by
  dsimp only
  have he : -t * ((((37:ℕ):ℝ)+2)^2) = -1521*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_38 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨38,⟨40,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨38,⟨-80,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -12800+lam*Real.exp (-1600*t) ∧
    shiftedEigen t lam k = -12800+lam*Real.exp (-1600*t) := by
  dsimp only
  have he : -t * ((((38:ℕ):ℝ)+2)^2) = -1600*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

theorem level_39 (t lam : ℝ) :
    let j : MaxwellIndex := ⟨39,⟨41,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨39,⟨-82,by decide⟩,⟨0,by decide⟩⟩
    shiftedEigen t lam j = -13448+lam*Real.exp (-1681*t) ∧
    shiftedEigen t lam k = -13448+lam*Real.exp (-1681*t) := by
  dsimp only
  have he : -t * ((((39:ℕ):ℝ)+2)^2) = -1681*t := by push_cast <;> ring
  constructor <;> simp only [shiftedEigen,gaussian,he] <;> norm_num [maxwellEigen]

#print axioms level_00
#print axioms level_01
#print axioms level_02
#print axioms level_03
#print axioms level_04
#print axioms level_05
#print axioms level_06
#print axioms level_07
#print axioms level_08
#print axioms level_09
#print axioms level_10
#print axioms level_11
#print axioms level_12
#print axioms level_13
#print axioms level_14
#print axioms level_15
#print axioms level_16
#print axioms level_17
#print axioms level_18
#print axioms level_19
#print axioms level_20
#print axioms level_21
#print axioms level_22
#print axioms level_23
#print axioms level_24
#print axioms level_25
#print axioms level_26
#print axioms level_27
#print axioms level_28
#print axioms level_29
#print axioms level_30
#print axioms level_31
#print axioms level_32
#print axioms level_33
#print axioms level_34
#print axioms level_35
#print axioms level_36
#print axioms level_37
#print axioms level_38
#print axioms level_39
end M16ShiftedMaxwellAudit
