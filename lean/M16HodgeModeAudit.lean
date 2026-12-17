import M16KreinGraphGap

/-! Exact finite regression certificates for the first forty Hodge levels
of the M16 coefficient model. These are computed specializations, not
forty independent general spectral theorems. -/
noncomputable section
open M16KreinGraphGap Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16HodgeModeAudit

theorem level_00 : let j : HodgeIndex := ⟨0,⟨0,by decide⟩⟩
    hodgeEigen j = 4 ∧ 2*((0+2:ℕ)^2-1) = 6 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/4 := by
  norm_num [hodgeEigen]

theorem level_01 : let j : HodgeIndex := ⟨1,⟨0,by decide⟩⟩
    hodgeEigen j = 9 ∧ 2*((1+2:ℕ)^2-1) = 16 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/9 := by
  norm_num [hodgeEigen]

theorem level_02 : let j : HodgeIndex := ⟨2,⟨0,by decide⟩⟩
    hodgeEigen j = 16 ∧ 2*((2+2:ℕ)^2-1) = 30 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/16 := by
  norm_num [hodgeEigen]

theorem level_03 : let j : HodgeIndex := ⟨3,⟨0,by decide⟩⟩
    hodgeEigen j = 25 ∧ 2*((3+2:ℕ)^2-1) = 48 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/25 := by
  norm_num [hodgeEigen]

theorem level_04 : let j : HodgeIndex := ⟨4,⟨0,by decide⟩⟩
    hodgeEigen j = 36 ∧ 2*((4+2:ℕ)^2-1) = 70 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/36 := by
  norm_num [hodgeEigen]

theorem level_05 : let j : HodgeIndex := ⟨5,⟨0,by decide⟩⟩
    hodgeEigen j = 49 ∧ 2*((5+2:ℕ)^2-1) = 96 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/49 := by
  norm_num [hodgeEigen]

theorem level_06 : let j : HodgeIndex := ⟨6,⟨0,by decide⟩⟩
    hodgeEigen j = 64 ∧ 2*((6+2:ℕ)^2-1) = 126 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/64 := by
  norm_num [hodgeEigen]

theorem level_07 : let j : HodgeIndex := ⟨7,⟨0,by decide⟩⟩
    hodgeEigen j = 81 ∧ 2*((7+2:ℕ)^2-1) = 160 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/81 := by
  norm_num [hodgeEigen]

theorem level_08 : let j : HodgeIndex := ⟨8,⟨0,by decide⟩⟩
    hodgeEigen j = 100 ∧ 2*((8+2:ℕ)^2-1) = 198 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/100 := by
  norm_num [hodgeEigen]

theorem level_09 : let j : HodgeIndex := ⟨9,⟨0,by decide⟩⟩
    hodgeEigen j = 121 ∧ 2*((9+2:ℕ)^2-1) = 240 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/121 := by
  norm_num [hodgeEigen]

theorem level_10 : let j : HodgeIndex := ⟨10,⟨0,by decide⟩⟩
    hodgeEigen j = 144 ∧ 2*((10+2:ℕ)^2-1) = 286 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/144 := by
  norm_num [hodgeEigen]

theorem level_11 : let j : HodgeIndex := ⟨11,⟨0,by decide⟩⟩
    hodgeEigen j = 169 ∧ 2*((11+2:ℕ)^2-1) = 336 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/169 := by
  norm_num [hodgeEigen]

theorem level_12 : let j : HodgeIndex := ⟨12,⟨0,by decide⟩⟩
    hodgeEigen j = 196 ∧ 2*((12+2:ℕ)^2-1) = 390 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/196 := by
  norm_num [hodgeEigen]

theorem level_13 : let j : HodgeIndex := ⟨13,⟨0,by decide⟩⟩
    hodgeEigen j = 225 ∧ 2*((13+2:ℕ)^2-1) = 448 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/225 := by
  norm_num [hodgeEigen]

theorem level_14 : let j : HodgeIndex := ⟨14,⟨0,by decide⟩⟩
    hodgeEigen j = 256 ∧ 2*((14+2:ℕ)^2-1) = 510 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/256 := by
  norm_num [hodgeEigen]

theorem level_15 : let j : HodgeIndex := ⟨15,⟨0,by decide⟩⟩
    hodgeEigen j = 289 ∧ 2*((15+2:ℕ)^2-1) = 576 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/289 := by
  norm_num [hodgeEigen]

theorem level_16 : let j : HodgeIndex := ⟨16,⟨0,by decide⟩⟩
    hodgeEigen j = 324 ∧ 2*((16+2:ℕ)^2-1) = 646 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/324 := by
  norm_num [hodgeEigen]

theorem level_17 : let j : HodgeIndex := ⟨17,⟨0,by decide⟩⟩
    hodgeEigen j = 361 ∧ 2*((17+2:ℕ)^2-1) = 720 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/361 := by
  norm_num [hodgeEigen]

theorem level_18 : let j : HodgeIndex := ⟨18,⟨0,by decide⟩⟩
    hodgeEigen j = 400 ∧ 2*((18+2:ℕ)^2-1) = 798 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/400 := by
  norm_num [hodgeEigen]

theorem level_19 : let j : HodgeIndex := ⟨19,⟨0,by decide⟩⟩
    hodgeEigen j = 441 ∧ 2*((19+2:ℕ)^2-1) = 880 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/441 := by
  norm_num [hodgeEigen]

theorem level_20 : let j : HodgeIndex := ⟨20,⟨0,by decide⟩⟩
    hodgeEigen j = 484 ∧ 2*((20+2:ℕ)^2-1) = 966 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/484 := by
  norm_num [hodgeEigen]

theorem level_21 : let j : HodgeIndex := ⟨21,⟨0,by decide⟩⟩
    hodgeEigen j = 529 ∧ 2*((21+2:ℕ)^2-1) = 1056 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/529 := by
  norm_num [hodgeEigen]

theorem level_22 : let j : HodgeIndex := ⟨22,⟨0,by decide⟩⟩
    hodgeEigen j = 576 ∧ 2*((22+2:ℕ)^2-1) = 1150 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/576 := by
  norm_num [hodgeEigen]

theorem level_23 : let j : HodgeIndex := ⟨23,⟨0,by decide⟩⟩
    hodgeEigen j = 625 ∧ 2*((23+2:ℕ)^2-1) = 1248 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/625 := by
  norm_num [hodgeEigen]

theorem level_24 : let j : HodgeIndex := ⟨24,⟨0,by decide⟩⟩
    hodgeEigen j = 676 ∧ 2*((24+2:ℕ)^2-1) = 1350 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/676 := by
  norm_num [hodgeEigen]

theorem level_25 : let j : HodgeIndex := ⟨25,⟨0,by decide⟩⟩
    hodgeEigen j = 729 ∧ 2*((25+2:ℕ)^2-1) = 1456 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/729 := by
  norm_num [hodgeEigen]

theorem level_26 : let j : HodgeIndex := ⟨26,⟨0,by decide⟩⟩
    hodgeEigen j = 784 ∧ 2*((26+2:ℕ)^2-1) = 1566 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/784 := by
  norm_num [hodgeEigen]

theorem level_27 : let j : HodgeIndex := ⟨27,⟨0,by decide⟩⟩
    hodgeEigen j = 841 ∧ 2*((27+2:ℕ)^2-1) = 1680 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/841 := by
  norm_num [hodgeEigen]

theorem level_28 : let j : HodgeIndex := ⟨28,⟨0,by decide⟩⟩
    hodgeEigen j = 900 ∧ 2*((28+2:ℕ)^2-1) = 1798 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/900 := by
  norm_num [hodgeEigen]

theorem level_29 : let j : HodgeIndex := ⟨29,⟨0,by decide⟩⟩
    hodgeEigen j = 961 ∧ 2*((29+2:ℕ)^2-1) = 1920 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/961 := by
  norm_num [hodgeEigen]

theorem level_30 : let j : HodgeIndex := ⟨30,⟨0,by decide⟩⟩
    hodgeEigen j = 1024 ∧ 2*((30+2:ℕ)^2-1) = 2046 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1024 := by
  norm_num [hodgeEigen]

theorem level_31 : let j : HodgeIndex := ⟨31,⟨0,by decide⟩⟩
    hodgeEigen j = 1089 ∧ 2*((31+2:ℕ)^2-1) = 2176 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1089 := by
  norm_num [hodgeEigen]

theorem level_32 : let j : HodgeIndex := ⟨32,⟨0,by decide⟩⟩
    hodgeEigen j = 1156 ∧ 2*((32+2:ℕ)^2-1) = 2310 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1156 := by
  norm_num [hodgeEigen]

theorem level_33 : let j : HodgeIndex := ⟨33,⟨0,by decide⟩⟩
    hodgeEigen j = 1225 ∧ 2*((33+2:ℕ)^2-1) = 2448 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1225 := by
  norm_num [hodgeEigen]

theorem level_34 : let j : HodgeIndex := ⟨34,⟨0,by decide⟩⟩
    hodgeEigen j = 1296 ∧ 2*((34+2:ℕ)^2-1) = 2590 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1296 := by
  norm_num [hodgeEigen]

theorem level_35 : let j : HodgeIndex := ⟨35,⟨0,by decide⟩⟩
    hodgeEigen j = 1369 ∧ 2*((35+2:ℕ)^2-1) = 2736 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1369 := by
  norm_num [hodgeEigen]

theorem level_36 : let j : HodgeIndex := ⟨36,⟨0,by decide⟩⟩
    hodgeEigen j = 1444 ∧ 2*((36+2:ℕ)^2-1) = 2886 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1444 := by
  norm_num [hodgeEigen]

theorem level_37 : let j : HodgeIndex := ⟨37,⟨0,by decide⟩⟩
    hodgeEigen j = 1521 ∧ 2*((37+2:ℕ)^2-1) = 3040 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1521 := by
  norm_num [hodgeEigen]

theorem level_38 : let j : HodgeIndex := ⟨38,⟨0,by decide⟩⟩
    hodgeEigen j = 1600 ∧ 2*((38+2:ℕ)^2-1) = 3198 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1600 := by
  norm_num [hodgeEigen]

theorem level_39 : let j : HodgeIndex := ⟨39,⟨0,by decide⟩⟩
    hodgeEigen j = 1681 ∧ 2*((39+2:ℕ)^2-1) = 3360 ∧ (hodgeEigen j)⁻¹ = (1:ℝ)/1681 := by
  norm_num [hodgeEigen]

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
end M16HodgeModeAudit
