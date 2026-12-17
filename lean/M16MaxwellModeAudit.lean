import M16KreinGraphGap

/-! Exact finite regression certificates for the first forty Maxwell levels
of the M16 coefficient model. These are computed specializations, not
forty independent general spectral theorems. -/
noncomputable section
open M16KreinGraphGap Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16MaxwellModeAudit

theorem level_00 : let j : MaxwellIndex := ⟨0,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨0,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 4 ∧ maxwellEigen k = -12 ∧
      maxwellWeight j = (1:ℝ)/4 ∧ maxwellWeight k = -(1:ℝ)/12 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_01 : let j : MaxwellIndex := ⟨1,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨1,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 8 ∧ maxwellEigen k = -16 ∧
      maxwellWeight j = (1:ℝ)/8 ∧ maxwellWeight k = -(1:ℝ)/16 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_02 : let j : MaxwellIndex := ⟨2,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨2,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 12 ∧ maxwellEigen k = -20 ∧
      maxwellWeight j = (1:ℝ)/12 ∧ maxwellWeight k = -(1:ℝ)/20 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_03 : let j : MaxwellIndex := ⟨3,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨3,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 16 ∧ maxwellEigen k = -24 ∧
      maxwellWeight j = (1:ℝ)/16 ∧ maxwellWeight k = -(1:ℝ)/24 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_04 : let j : MaxwellIndex := ⟨4,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨4,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 20 ∧ maxwellEigen k = -28 ∧
      maxwellWeight j = (1:ℝ)/20 ∧ maxwellWeight k = -(1:ℝ)/28 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_05 : let j : MaxwellIndex := ⟨5,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨5,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 24 ∧ maxwellEigen k = -32 ∧
      maxwellWeight j = (1:ℝ)/24 ∧ maxwellWeight k = -(1:ℝ)/32 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_06 : let j : MaxwellIndex := ⟨6,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨6,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 28 ∧ maxwellEigen k = -36 ∧
      maxwellWeight j = (1:ℝ)/28 ∧ maxwellWeight k = -(1:ℝ)/36 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_07 : let j : MaxwellIndex := ⟨7,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨7,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 32 ∧ maxwellEigen k = -40 ∧
      maxwellWeight j = (1:ℝ)/32 ∧ maxwellWeight k = -(1:ℝ)/40 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_08 : let j : MaxwellIndex := ⟨8,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨8,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 36 ∧ maxwellEigen k = -44 ∧
      maxwellWeight j = (1:ℝ)/36 ∧ maxwellWeight k = -(1:ℝ)/44 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_09 : let j : MaxwellIndex := ⟨9,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨9,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 40 ∧ maxwellEigen k = -48 ∧
      maxwellWeight j = (1:ℝ)/40 ∧ maxwellWeight k = -(1:ℝ)/48 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_10 : let j : MaxwellIndex := ⟨10,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨10,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 44 ∧ maxwellEigen k = -52 ∧
      maxwellWeight j = (1:ℝ)/44 ∧ maxwellWeight k = -(1:ℝ)/52 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_11 : let j : MaxwellIndex := ⟨11,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨11,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 48 ∧ maxwellEigen k = -56 ∧
      maxwellWeight j = (1:ℝ)/48 ∧ maxwellWeight k = -(1:ℝ)/56 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_12 : let j : MaxwellIndex := ⟨12,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨12,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 52 ∧ maxwellEigen k = -60 ∧
      maxwellWeight j = (1:ℝ)/52 ∧ maxwellWeight k = -(1:ℝ)/60 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_13 : let j : MaxwellIndex := ⟨13,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨13,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 56 ∧ maxwellEigen k = -64 ∧
      maxwellWeight j = (1:ℝ)/56 ∧ maxwellWeight k = -(1:ℝ)/64 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_14 : let j : MaxwellIndex := ⟨14,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨14,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 60 ∧ maxwellEigen k = -68 ∧
      maxwellWeight j = (1:ℝ)/60 ∧ maxwellWeight k = -(1:ℝ)/68 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_15 : let j : MaxwellIndex := ⟨15,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨15,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 64 ∧ maxwellEigen k = -72 ∧
      maxwellWeight j = (1:ℝ)/64 ∧ maxwellWeight k = -(1:ℝ)/72 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_16 : let j : MaxwellIndex := ⟨16,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨16,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 68 ∧ maxwellEigen k = -76 ∧
      maxwellWeight j = (1:ℝ)/68 ∧ maxwellWeight k = -(1:ℝ)/76 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_17 : let j : MaxwellIndex := ⟨17,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨17,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 72 ∧ maxwellEigen k = -80 ∧
      maxwellWeight j = (1:ℝ)/72 ∧ maxwellWeight k = -(1:ℝ)/80 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_18 : let j : MaxwellIndex := ⟨18,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨18,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 76 ∧ maxwellEigen k = -84 ∧
      maxwellWeight j = (1:ℝ)/76 ∧ maxwellWeight k = -(1:ℝ)/84 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_19 : let j : MaxwellIndex := ⟨19,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨19,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 80 ∧ maxwellEigen k = -88 ∧
      maxwellWeight j = (1:ℝ)/80 ∧ maxwellWeight k = -(1:ℝ)/88 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_20 : let j : MaxwellIndex := ⟨20,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨20,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 84 ∧ maxwellEigen k = -92 ∧
      maxwellWeight j = (1:ℝ)/84 ∧ maxwellWeight k = -(1:ℝ)/92 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_21 : let j : MaxwellIndex := ⟨21,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨21,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 88 ∧ maxwellEigen k = -96 ∧
      maxwellWeight j = (1:ℝ)/88 ∧ maxwellWeight k = -(1:ℝ)/96 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_22 : let j : MaxwellIndex := ⟨22,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨22,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 92 ∧ maxwellEigen k = -100 ∧
      maxwellWeight j = (1:ℝ)/92 ∧ maxwellWeight k = -(1:ℝ)/100 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_23 : let j : MaxwellIndex := ⟨23,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨23,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 96 ∧ maxwellEigen k = -104 ∧
      maxwellWeight j = (1:ℝ)/96 ∧ maxwellWeight k = -(1:ℝ)/104 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_24 : let j : MaxwellIndex := ⟨24,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨24,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 100 ∧ maxwellEigen k = -108 ∧
      maxwellWeight j = (1:ℝ)/100 ∧ maxwellWeight k = -(1:ℝ)/108 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_25 : let j : MaxwellIndex := ⟨25,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨25,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 104 ∧ maxwellEigen k = -112 ∧
      maxwellWeight j = (1:ℝ)/104 ∧ maxwellWeight k = -(1:ℝ)/112 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_26 : let j : MaxwellIndex := ⟨26,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨26,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 108 ∧ maxwellEigen k = -116 ∧
      maxwellWeight j = (1:ℝ)/108 ∧ maxwellWeight k = -(1:ℝ)/116 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_27 : let j : MaxwellIndex := ⟨27,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨27,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 112 ∧ maxwellEigen k = -120 ∧
      maxwellWeight j = (1:ℝ)/112 ∧ maxwellWeight k = -(1:ℝ)/120 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_28 : let j : MaxwellIndex := ⟨28,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨28,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 116 ∧ maxwellEigen k = -124 ∧
      maxwellWeight j = (1:ℝ)/116 ∧ maxwellWeight k = -(1:ℝ)/124 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_29 : let j : MaxwellIndex := ⟨29,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨29,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 120 ∧ maxwellEigen k = -128 ∧
      maxwellWeight j = (1:ℝ)/120 ∧ maxwellWeight k = -(1:ℝ)/128 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_30 : let j : MaxwellIndex := ⟨30,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨30,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 124 ∧ maxwellEigen k = -132 ∧
      maxwellWeight j = (1:ℝ)/124 ∧ maxwellWeight k = -(1:ℝ)/132 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_31 : let j : MaxwellIndex := ⟨31,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨31,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 128 ∧ maxwellEigen k = -136 ∧
      maxwellWeight j = (1:ℝ)/128 ∧ maxwellWeight k = -(1:ℝ)/136 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_32 : let j : MaxwellIndex := ⟨32,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨32,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 132 ∧ maxwellEigen k = -140 ∧
      maxwellWeight j = (1:ℝ)/132 ∧ maxwellWeight k = -(1:ℝ)/140 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_33 : let j : MaxwellIndex := ⟨33,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨33,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 136 ∧ maxwellEigen k = -144 ∧
      maxwellWeight j = (1:ℝ)/136 ∧ maxwellWeight k = -(1:ℝ)/144 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_34 : let j : MaxwellIndex := ⟨34,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨34,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 140 ∧ maxwellEigen k = -148 ∧
      maxwellWeight j = (1:ℝ)/140 ∧ maxwellWeight k = -(1:ℝ)/148 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_35 : let j : MaxwellIndex := ⟨35,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨35,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 144 ∧ maxwellEigen k = -152 ∧
      maxwellWeight j = (1:ℝ)/144 ∧ maxwellWeight k = -(1:ℝ)/152 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_36 : let j : MaxwellIndex := ⟨36,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨36,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 148 ∧ maxwellEigen k = -156 ∧
      maxwellWeight j = (1:ℝ)/148 ∧ maxwellWeight k = -(1:ℝ)/156 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_37 : let j : MaxwellIndex := ⟨37,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨37,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 152 ∧ maxwellEigen k = -160 ∧
      maxwellWeight j = (1:ℝ)/152 ∧ maxwellWeight k = -(1:ℝ)/160 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_38 : let j : MaxwellIndex := ⟨38,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨38,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 156 ∧ maxwellEigen k = -164 ∧
      maxwellWeight j = (1:ℝ)/156 ∧ maxwellWeight k = -(1:ℝ)/164 := by
  norm_num [maxwellEigen,maxwellWeight]

theorem level_39 : let j : MaxwellIndex := ⟨39,⟨-1,by decide⟩,⟨0,by decide⟩⟩
    let k : MaxwellIndex := ⟨39,⟨1,by decide⟩,⟨0,by decide⟩⟩
    maxwellEigen j = 160 ∧ maxwellEigen k = -168 ∧
      maxwellWeight j = (1:ℝ)/160 ∧ maxwellWeight k = -(1:ℝ)/168 := by
  norm_num [maxwellEigen,maxwellWeight]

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
end M16MaxwellModeAudit
