import M16KreinGraphGap

/-! Exact finite regression certificates for the first forty Dirac levels
of the M16 coefficient model. These are computed specializations, not
forty independent general spectral theorems. -/
noncomputable section
open M16KreinGraphGap Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16DiracModeAudit

theorem level_00 : let j : DiracIndex := ⟨0,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨0,false,⟨0,by decide⟩⟩
    diracEigen j = (3:ℝ)/2 ∧ diracEigen k = -(3:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/3 ∧ diracWeight k = -(2:ℝ)/3 ∧
      (0+1:ℕ)*(0+2) = 2 := by
  norm_num [diracEigen,diracWeight]

theorem level_01 : let j : DiracIndex := ⟨1,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨1,false,⟨0,by decide⟩⟩
    diracEigen j = (5:ℝ)/2 ∧ diracEigen k = -(5:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/5 ∧ diracWeight k = -(2:ℝ)/5 ∧
      (1+1:ℕ)*(1+2) = 6 := by
  norm_num [diracEigen,diracWeight]

theorem level_02 : let j : DiracIndex := ⟨2,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨2,false,⟨0,by decide⟩⟩
    diracEigen j = (7:ℝ)/2 ∧ diracEigen k = -(7:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/7 ∧ diracWeight k = -(2:ℝ)/7 ∧
      (2+1:ℕ)*(2+2) = 12 := by
  norm_num [diracEigen,diracWeight]

theorem level_03 : let j : DiracIndex := ⟨3,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨3,false,⟨0,by decide⟩⟩
    diracEigen j = (9:ℝ)/2 ∧ diracEigen k = -(9:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/9 ∧ diracWeight k = -(2:ℝ)/9 ∧
      (3+1:ℕ)*(3+2) = 20 := by
  norm_num [diracEigen,diracWeight]

theorem level_04 : let j : DiracIndex := ⟨4,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨4,false,⟨0,by decide⟩⟩
    diracEigen j = (11:ℝ)/2 ∧ diracEigen k = -(11:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/11 ∧ diracWeight k = -(2:ℝ)/11 ∧
      (4+1:ℕ)*(4+2) = 30 := by
  norm_num [diracEigen,diracWeight]

theorem level_05 : let j : DiracIndex := ⟨5,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨5,false,⟨0,by decide⟩⟩
    diracEigen j = (13:ℝ)/2 ∧ diracEigen k = -(13:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/13 ∧ diracWeight k = -(2:ℝ)/13 ∧
      (5+1:ℕ)*(5+2) = 42 := by
  norm_num [diracEigen,diracWeight]

theorem level_06 : let j : DiracIndex := ⟨6,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨6,false,⟨0,by decide⟩⟩
    diracEigen j = (15:ℝ)/2 ∧ diracEigen k = -(15:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/15 ∧ diracWeight k = -(2:ℝ)/15 ∧
      (6+1:ℕ)*(6+2) = 56 := by
  norm_num [diracEigen,diracWeight]

theorem level_07 : let j : DiracIndex := ⟨7,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨7,false,⟨0,by decide⟩⟩
    diracEigen j = (17:ℝ)/2 ∧ diracEigen k = -(17:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/17 ∧ diracWeight k = -(2:ℝ)/17 ∧
      (7+1:ℕ)*(7+2) = 72 := by
  norm_num [diracEigen,diracWeight]

theorem level_08 : let j : DiracIndex := ⟨8,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨8,false,⟨0,by decide⟩⟩
    diracEigen j = (19:ℝ)/2 ∧ diracEigen k = -(19:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/19 ∧ diracWeight k = -(2:ℝ)/19 ∧
      (8+1:ℕ)*(8+2) = 90 := by
  norm_num [diracEigen,diracWeight]

theorem level_09 : let j : DiracIndex := ⟨9,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨9,false,⟨0,by decide⟩⟩
    diracEigen j = (21:ℝ)/2 ∧ diracEigen k = -(21:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/21 ∧ diracWeight k = -(2:ℝ)/21 ∧
      (9+1:ℕ)*(9+2) = 110 := by
  norm_num [diracEigen,diracWeight]

theorem level_10 : let j : DiracIndex := ⟨10,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨10,false,⟨0,by decide⟩⟩
    diracEigen j = (23:ℝ)/2 ∧ diracEigen k = -(23:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/23 ∧ diracWeight k = -(2:ℝ)/23 ∧
      (10+1:ℕ)*(10+2) = 132 := by
  norm_num [diracEigen,diracWeight]

theorem level_11 : let j : DiracIndex := ⟨11,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨11,false,⟨0,by decide⟩⟩
    diracEigen j = (25:ℝ)/2 ∧ diracEigen k = -(25:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/25 ∧ diracWeight k = -(2:ℝ)/25 ∧
      (11+1:ℕ)*(11+2) = 156 := by
  norm_num [diracEigen,diracWeight]

theorem level_12 : let j : DiracIndex := ⟨12,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨12,false,⟨0,by decide⟩⟩
    diracEigen j = (27:ℝ)/2 ∧ diracEigen k = -(27:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/27 ∧ diracWeight k = -(2:ℝ)/27 ∧
      (12+1:ℕ)*(12+2) = 182 := by
  norm_num [diracEigen,diracWeight]

theorem level_13 : let j : DiracIndex := ⟨13,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨13,false,⟨0,by decide⟩⟩
    diracEigen j = (29:ℝ)/2 ∧ diracEigen k = -(29:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/29 ∧ diracWeight k = -(2:ℝ)/29 ∧
      (13+1:ℕ)*(13+2) = 210 := by
  norm_num [diracEigen,diracWeight]

theorem level_14 : let j : DiracIndex := ⟨14,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨14,false,⟨0,by decide⟩⟩
    diracEigen j = (31:ℝ)/2 ∧ diracEigen k = -(31:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/31 ∧ diracWeight k = -(2:ℝ)/31 ∧
      (14+1:ℕ)*(14+2) = 240 := by
  norm_num [diracEigen,diracWeight]

theorem level_15 : let j : DiracIndex := ⟨15,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨15,false,⟨0,by decide⟩⟩
    diracEigen j = (33:ℝ)/2 ∧ diracEigen k = -(33:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/33 ∧ diracWeight k = -(2:ℝ)/33 ∧
      (15+1:ℕ)*(15+2) = 272 := by
  norm_num [diracEigen,diracWeight]

theorem level_16 : let j : DiracIndex := ⟨16,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨16,false,⟨0,by decide⟩⟩
    diracEigen j = (35:ℝ)/2 ∧ diracEigen k = -(35:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/35 ∧ diracWeight k = -(2:ℝ)/35 ∧
      (16+1:ℕ)*(16+2) = 306 := by
  norm_num [diracEigen,diracWeight]

theorem level_17 : let j : DiracIndex := ⟨17,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨17,false,⟨0,by decide⟩⟩
    diracEigen j = (37:ℝ)/2 ∧ diracEigen k = -(37:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/37 ∧ diracWeight k = -(2:ℝ)/37 ∧
      (17+1:ℕ)*(17+2) = 342 := by
  norm_num [diracEigen,diracWeight]

theorem level_18 : let j : DiracIndex := ⟨18,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨18,false,⟨0,by decide⟩⟩
    diracEigen j = (39:ℝ)/2 ∧ diracEigen k = -(39:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/39 ∧ diracWeight k = -(2:ℝ)/39 ∧
      (18+1:ℕ)*(18+2) = 380 := by
  norm_num [diracEigen,diracWeight]

theorem level_19 : let j : DiracIndex := ⟨19,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨19,false,⟨0,by decide⟩⟩
    diracEigen j = (41:ℝ)/2 ∧ diracEigen k = -(41:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/41 ∧ diracWeight k = -(2:ℝ)/41 ∧
      (19+1:ℕ)*(19+2) = 420 := by
  norm_num [diracEigen,diracWeight]

theorem level_20 : let j : DiracIndex := ⟨20,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨20,false,⟨0,by decide⟩⟩
    diracEigen j = (43:ℝ)/2 ∧ diracEigen k = -(43:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/43 ∧ diracWeight k = -(2:ℝ)/43 ∧
      (20+1:ℕ)*(20+2) = 462 := by
  norm_num [diracEigen,diracWeight]

theorem level_21 : let j : DiracIndex := ⟨21,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨21,false,⟨0,by decide⟩⟩
    diracEigen j = (45:ℝ)/2 ∧ diracEigen k = -(45:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/45 ∧ diracWeight k = -(2:ℝ)/45 ∧
      (21+1:ℕ)*(21+2) = 506 := by
  norm_num [diracEigen,diracWeight]

theorem level_22 : let j : DiracIndex := ⟨22,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨22,false,⟨0,by decide⟩⟩
    diracEigen j = (47:ℝ)/2 ∧ diracEigen k = -(47:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/47 ∧ diracWeight k = -(2:ℝ)/47 ∧
      (22+1:ℕ)*(22+2) = 552 := by
  norm_num [diracEigen,diracWeight]

theorem level_23 : let j : DiracIndex := ⟨23,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨23,false,⟨0,by decide⟩⟩
    diracEigen j = (49:ℝ)/2 ∧ diracEigen k = -(49:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/49 ∧ diracWeight k = -(2:ℝ)/49 ∧
      (23+1:ℕ)*(23+2) = 600 := by
  norm_num [diracEigen,diracWeight]

theorem level_24 : let j : DiracIndex := ⟨24,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨24,false,⟨0,by decide⟩⟩
    diracEigen j = (51:ℝ)/2 ∧ diracEigen k = -(51:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/51 ∧ diracWeight k = -(2:ℝ)/51 ∧
      (24+1:ℕ)*(24+2) = 650 := by
  norm_num [diracEigen,diracWeight]

theorem level_25 : let j : DiracIndex := ⟨25,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨25,false,⟨0,by decide⟩⟩
    diracEigen j = (53:ℝ)/2 ∧ diracEigen k = -(53:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/53 ∧ diracWeight k = -(2:ℝ)/53 ∧
      (25+1:ℕ)*(25+2) = 702 := by
  norm_num [diracEigen,diracWeight]

theorem level_26 : let j : DiracIndex := ⟨26,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨26,false,⟨0,by decide⟩⟩
    diracEigen j = (55:ℝ)/2 ∧ diracEigen k = -(55:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/55 ∧ diracWeight k = -(2:ℝ)/55 ∧
      (26+1:ℕ)*(26+2) = 756 := by
  norm_num [diracEigen,diracWeight]

theorem level_27 : let j : DiracIndex := ⟨27,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨27,false,⟨0,by decide⟩⟩
    diracEigen j = (57:ℝ)/2 ∧ diracEigen k = -(57:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/57 ∧ diracWeight k = -(2:ℝ)/57 ∧
      (27+1:ℕ)*(27+2) = 812 := by
  norm_num [diracEigen,diracWeight]

theorem level_28 : let j : DiracIndex := ⟨28,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨28,false,⟨0,by decide⟩⟩
    diracEigen j = (59:ℝ)/2 ∧ diracEigen k = -(59:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/59 ∧ diracWeight k = -(2:ℝ)/59 ∧
      (28+1:ℕ)*(28+2) = 870 := by
  norm_num [diracEigen,diracWeight]

theorem level_29 : let j : DiracIndex := ⟨29,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨29,false,⟨0,by decide⟩⟩
    diracEigen j = (61:ℝ)/2 ∧ diracEigen k = -(61:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/61 ∧ diracWeight k = -(2:ℝ)/61 ∧
      (29+1:ℕ)*(29+2) = 930 := by
  norm_num [diracEigen,diracWeight]

theorem level_30 : let j : DiracIndex := ⟨30,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨30,false,⟨0,by decide⟩⟩
    diracEigen j = (63:ℝ)/2 ∧ diracEigen k = -(63:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/63 ∧ diracWeight k = -(2:ℝ)/63 ∧
      (30+1:ℕ)*(30+2) = 992 := by
  norm_num [diracEigen,diracWeight]

theorem level_31 : let j : DiracIndex := ⟨31,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨31,false,⟨0,by decide⟩⟩
    diracEigen j = (65:ℝ)/2 ∧ diracEigen k = -(65:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/65 ∧ diracWeight k = -(2:ℝ)/65 ∧
      (31+1:ℕ)*(31+2) = 1056 := by
  norm_num [diracEigen,diracWeight]

theorem level_32 : let j : DiracIndex := ⟨32,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨32,false,⟨0,by decide⟩⟩
    diracEigen j = (67:ℝ)/2 ∧ diracEigen k = -(67:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/67 ∧ diracWeight k = -(2:ℝ)/67 ∧
      (32+1:ℕ)*(32+2) = 1122 := by
  norm_num [diracEigen,diracWeight]

theorem level_33 : let j : DiracIndex := ⟨33,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨33,false,⟨0,by decide⟩⟩
    diracEigen j = (69:ℝ)/2 ∧ diracEigen k = -(69:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/69 ∧ diracWeight k = -(2:ℝ)/69 ∧
      (33+1:ℕ)*(33+2) = 1190 := by
  norm_num [diracEigen,diracWeight]

theorem level_34 : let j : DiracIndex := ⟨34,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨34,false,⟨0,by decide⟩⟩
    diracEigen j = (71:ℝ)/2 ∧ diracEigen k = -(71:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/71 ∧ diracWeight k = -(2:ℝ)/71 ∧
      (34+1:ℕ)*(34+2) = 1260 := by
  norm_num [diracEigen,diracWeight]

theorem level_35 : let j : DiracIndex := ⟨35,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨35,false,⟨0,by decide⟩⟩
    diracEigen j = (73:ℝ)/2 ∧ diracEigen k = -(73:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/73 ∧ diracWeight k = -(2:ℝ)/73 ∧
      (35+1:ℕ)*(35+2) = 1332 := by
  norm_num [diracEigen,diracWeight]

theorem level_36 : let j : DiracIndex := ⟨36,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨36,false,⟨0,by decide⟩⟩
    diracEigen j = (75:ℝ)/2 ∧ diracEigen k = -(75:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/75 ∧ diracWeight k = -(2:ℝ)/75 ∧
      (36+1:ℕ)*(36+2) = 1406 := by
  norm_num [diracEigen,diracWeight]

theorem level_37 : let j : DiracIndex := ⟨37,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨37,false,⟨0,by decide⟩⟩
    diracEigen j = (77:ℝ)/2 ∧ diracEigen k = -(77:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/77 ∧ diracWeight k = -(2:ℝ)/77 ∧
      (37+1:ℕ)*(37+2) = 1482 := by
  norm_num [diracEigen,diracWeight]

theorem level_38 : let j : DiracIndex := ⟨38,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨38,false,⟨0,by decide⟩⟩
    diracEigen j = (79:ℝ)/2 ∧ diracEigen k = -(79:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/79 ∧ diracWeight k = -(2:ℝ)/79 ∧
      (38+1:ℕ)*(38+2) = 1560 := by
  norm_num [diracEigen,diracWeight]

theorem level_39 : let j : DiracIndex := ⟨39,true,⟨0,by decide⟩⟩
    let k : DiracIndex := ⟨39,false,⟨0,by decide⟩⟩
    diracEigen j = (81:ℝ)/2 ∧ diracEigen k = -(81:ℝ)/2 ∧
      diracWeight j = (2:ℝ)/81 ∧ diracWeight k = -(2:ℝ)/81 ∧
      (39+1:ℕ)*(39+2) = 1640 := by
  norm_num [diracEigen,diracWeight]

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
end M16DiracModeAudit
