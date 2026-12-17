import M16RobinQuantitative

/-! Exact finite parameter certificates for the quantitative Robin identities. -/
noncomputable section
open InnerProductSpace Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletPole M16RobinQuantitative
namespace M16RobinOverlapAudit

theorem sample_01 : ‖inner ℂ (eigVec 2) (eigVec 1)‖^2 = (8:ℝ)/9 ∧
    ‖eigProj 2 (eigVec 1)‖^2 = (8:ℝ)/9 := by
  rw [overlap_inner_sq 2 1 (by norm_num) (by norm_num),overlap_projection_norm_sq 2 1 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_02 : ‖inner ℂ (eigVec 3) (eigVec 2)‖^2 = (24:ℝ)/25 ∧
    ‖eigProj 3 (eigVec 2)‖^2 = (24:ℝ)/25 := by
  rw [overlap_inner_sq 3 2 (by norm_num) (by norm_num),overlap_projection_norm_sq 3 2 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_03 : ‖inner ℂ (eigVec 4) (eigVec 3)‖^2 = (48:ℝ)/49 ∧
    ‖eigProj 4 (eigVec 3)‖^2 = (48:ℝ)/49 := by
  rw [overlap_inner_sq 4 3 (by norm_num) (by norm_num),overlap_projection_norm_sq 4 3 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_04 : ‖inner ℂ (eigVec 5) (eigVec 4)‖^2 = (80:ℝ)/81 ∧
    ‖eigProj 5 (eigVec 4)‖^2 = (80:ℝ)/81 := by
  rw [overlap_inner_sq 5 4 (by norm_num) (by norm_num),overlap_projection_norm_sq 5 4 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_05 : ‖inner ℂ (eigVec 6) (eigVec 5)‖^2 = (120:ℝ)/121 ∧
    ‖eigProj 6 (eigVec 5)‖^2 = (120:ℝ)/121 := by
  rw [overlap_inner_sq 6 5 (by norm_num) (by norm_num),overlap_projection_norm_sq 6 5 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_06 : ‖inner ℂ (eigVec 7) (eigVec 6)‖^2 = (168:ℝ)/169 ∧
    ‖eigProj 7 (eigVec 6)‖^2 = (168:ℝ)/169 := by
  rw [overlap_inner_sq 7 6 (by norm_num) (by norm_num),overlap_projection_norm_sq 7 6 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_07 : ‖inner ℂ (eigVec 8) (eigVec 7)‖^2 = (224:ℝ)/225 ∧
    ‖eigProj 8 (eigVec 7)‖^2 = (224:ℝ)/225 := by
  rw [overlap_inner_sq 8 7 (by norm_num) (by norm_num),overlap_projection_norm_sq 8 7 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_08 : ‖inner ℂ (eigVec 9) (eigVec 8)‖^2 = (288:ℝ)/289 ∧
    ‖eigProj 9 (eigVec 8)‖^2 = (288:ℝ)/289 := by
  rw [overlap_inner_sq 9 8 (by norm_num) (by norm_num),overlap_projection_norm_sq 9 8 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_09 : ‖inner ℂ (eigVec 10) (eigVec 9)‖^2 = (360:ℝ)/361 ∧
    ‖eigProj 10 (eigVec 9)‖^2 = (360:ℝ)/361 := by
  rw [overlap_inner_sq 10 9 (by norm_num) (by norm_num),overlap_projection_norm_sq 10 9 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_10 : ‖inner ℂ (eigVec 11) (eigVec 10)‖^2 = (440:ℝ)/441 ∧
    ‖eigProj 11 (eigVec 10)‖^2 = (440:ℝ)/441 := by
  rw [overlap_inner_sq 11 10 (by norm_num) (by norm_num),overlap_projection_norm_sq 11 10 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_11 : ‖inner ℂ (eigVec 12) (eigVec 11)‖^2 = (528:ℝ)/529 ∧
    ‖eigProj 12 (eigVec 11)‖^2 = (528:ℝ)/529 := by
  rw [overlap_inner_sq 12 11 (by norm_num) (by norm_num),overlap_projection_norm_sq 12 11 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_12 : ‖inner ℂ (eigVec 13) (eigVec 12)‖^2 = (624:ℝ)/625 ∧
    ‖eigProj 13 (eigVec 12)‖^2 = (624:ℝ)/625 := by
  rw [overlap_inner_sq 13 12 (by norm_num) (by norm_num),overlap_projection_norm_sq 13 12 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_13 : ‖inner ℂ (eigVec 14) (eigVec 13)‖^2 = (728:ℝ)/729 ∧
    ‖eigProj 14 (eigVec 13)‖^2 = (728:ℝ)/729 := by
  rw [overlap_inner_sq 14 13 (by norm_num) (by norm_num),overlap_projection_norm_sq 14 13 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_14 : ‖inner ℂ (eigVec 15) (eigVec 14)‖^2 = (840:ℝ)/841 ∧
    ‖eigProj 15 (eigVec 14)‖^2 = (840:ℝ)/841 := by
  rw [overlap_inner_sq 15 14 (by norm_num) (by norm_num),overlap_projection_norm_sq 15 14 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_15 : ‖inner ℂ (eigVec 16) (eigVec 15)‖^2 = (960:ℝ)/961 ∧
    ‖eigProj 16 (eigVec 15)‖^2 = (960:ℝ)/961 := by
  rw [overlap_inner_sq 16 15 (by norm_num) (by norm_num),overlap_projection_norm_sq 16 15 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_16 : ‖inner ℂ (eigVec 17) (eigVec 16)‖^2 = (1088:ℝ)/1089 ∧
    ‖eigProj 17 (eigVec 16)‖^2 = (1088:ℝ)/1089 := by
  rw [overlap_inner_sq 17 16 (by norm_num) (by norm_num),overlap_projection_norm_sq 17 16 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_17 : ‖inner ℂ (eigVec 18) (eigVec 17)‖^2 = (1224:ℝ)/1225 ∧
    ‖eigProj 18 (eigVec 17)‖^2 = (1224:ℝ)/1225 := by
  rw [overlap_inner_sq 18 17 (by norm_num) (by norm_num),overlap_projection_norm_sq 18 17 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_18 : ‖inner ℂ (eigVec 19) (eigVec 18)‖^2 = (1368:ℝ)/1369 ∧
    ‖eigProj 19 (eigVec 18)‖^2 = (1368:ℝ)/1369 := by
  rw [overlap_inner_sq 19 18 (by norm_num) (by norm_num),overlap_projection_norm_sq 19 18 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_19 : ‖inner ℂ (eigVec 20) (eigVec 19)‖^2 = (1520:ℝ)/1521 ∧
    ‖eigProj 20 (eigVec 19)‖^2 = (1520:ℝ)/1521 := by
  rw [overlap_inner_sq 20 19 (by norm_num) (by norm_num),overlap_projection_norm_sq 20 19 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_20 : ‖inner ℂ (eigVec 21) (eigVec 20)‖^2 = (1680:ℝ)/1681 ∧
    ‖eigProj 21 (eigVec 20)‖^2 = (1680:ℝ)/1681 := by
  rw [overlap_inner_sq 21 20 (by norm_num) (by norm_num),overlap_projection_norm_sq 21 20 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_21 : ‖inner ℂ (eigVec 22) (eigVec 21)‖^2 = (1848:ℝ)/1849 ∧
    ‖eigProj 22 (eigVec 21)‖^2 = (1848:ℝ)/1849 := by
  rw [overlap_inner_sq 22 21 (by norm_num) (by norm_num),overlap_projection_norm_sq 22 21 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_22 : ‖inner ℂ (eigVec 23) (eigVec 22)‖^2 = (2024:ℝ)/2025 ∧
    ‖eigProj 23 (eigVec 22)‖^2 = (2024:ℝ)/2025 := by
  rw [overlap_inner_sq 23 22 (by norm_num) (by norm_num),overlap_projection_norm_sq 23 22 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_23 : ‖inner ℂ (eigVec 24) (eigVec 23)‖^2 = (2208:ℝ)/2209 ∧
    ‖eigProj 24 (eigVec 23)‖^2 = (2208:ℝ)/2209 := by
  rw [overlap_inner_sq 24 23 (by norm_num) (by norm_num),overlap_projection_norm_sq 24 23 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_24 : ‖inner ℂ (eigVec 25) (eigVec 24)‖^2 = (2400:ℝ)/2401 ∧
    ‖eigProj 25 (eigVec 24)‖^2 = (2400:ℝ)/2401 := by
  rw [overlap_inner_sq 25 24 (by norm_num) (by norm_num),overlap_projection_norm_sq 25 24 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_25 : ‖inner ℂ (eigVec 26) (eigVec 25)‖^2 = (2600:ℝ)/2601 ∧
    ‖eigProj 26 (eigVec 25)‖^2 = (2600:ℝ)/2601 := by
  rw [overlap_inner_sq 26 25 (by norm_num) (by norm_num),overlap_projection_norm_sq 26 25 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_26 : ‖inner ℂ (eigVec 27) (eigVec 26)‖^2 = (2808:ℝ)/2809 ∧
    ‖eigProj 27 (eigVec 26)‖^2 = (2808:ℝ)/2809 := by
  rw [overlap_inner_sq 27 26 (by norm_num) (by norm_num),overlap_projection_norm_sq 27 26 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_27 : ‖inner ℂ (eigVec 28) (eigVec 27)‖^2 = (3024:ℝ)/3025 ∧
    ‖eigProj 28 (eigVec 27)‖^2 = (3024:ℝ)/3025 := by
  rw [overlap_inner_sq 28 27 (by norm_num) (by norm_num),overlap_projection_norm_sq 28 27 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_28 : ‖inner ℂ (eigVec 29) (eigVec 28)‖^2 = (3248:ℝ)/3249 ∧
    ‖eigProj 29 (eigVec 28)‖^2 = (3248:ℝ)/3249 := by
  rw [overlap_inner_sq 29 28 (by norm_num) (by norm_num),overlap_projection_norm_sq 29 28 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_29 : ‖inner ℂ (eigVec 30) (eigVec 29)‖^2 = (3480:ℝ)/3481 ∧
    ‖eigProj 30 (eigVec 29)‖^2 = (3480:ℝ)/3481 := by
  rw [overlap_inner_sq 30 29 (by norm_num) (by norm_num),overlap_projection_norm_sq 30 29 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_30 : ‖inner ℂ (eigVec 31) (eigVec 30)‖^2 = (3720:ℝ)/3721 ∧
    ‖eigProj 31 (eigVec 30)‖^2 = (3720:ℝ)/3721 := by
  rw [overlap_inner_sq 31 30 (by norm_num) (by norm_num),overlap_projection_norm_sq 31 30 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_31 : ‖inner ℂ (eigVec 32) (eigVec 31)‖^2 = (3968:ℝ)/3969 ∧
    ‖eigProj 32 (eigVec 31)‖^2 = (3968:ℝ)/3969 := by
  rw [overlap_inner_sq 32 31 (by norm_num) (by norm_num),overlap_projection_norm_sq 32 31 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_32 : ‖inner ℂ (eigVec 33) (eigVec 32)‖^2 = (4224:ℝ)/4225 ∧
    ‖eigProj 33 (eigVec 32)‖^2 = (4224:ℝ)/4225 := by
  rw [overlap_inner_sq 33 32 (by norm_num) (by norm_num),overlap_projection_norm_sq 33 32 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_33 : ‖inner ℂ (eigVec 34) (eigVec 33)‖^2 = (4488:ℝ)/4489 ∧
    ‖eigProj 34 (eigVec 33)‖^2 = (4488:ℝ)/4489 := by
  rw [overlap_inner_sq 34 33 (by norm_num) (by norm_num),overlap_projection_norm_sq 34 33 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_34 : ‖inner ℂ (eigVec 35) (eigVec 34)‖^2 = (4760:ℝ)/4761 ∧
    ‖eigProj 35 (eigVec 34)‖^2 = (4760:ℝ)/4761 := by
  rw [overlap_inner_sq 35 34 (by norm_num) (by norm_num),overlap_projection_norm_sq 35 34 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_35 : ‖inner ℂ (eigVec 36) (eigVec 35)‖^2 = (5040:ℝ)/5041 ∧
    ‖eigProj 36 (eigVec 35)‖^2 = (5040:ℝ)/5041 := by
  rw [overlap_inner_sq 36 35 (by norm_num) (by norm_num),overlap_projection_norm_sq 36 35 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_36 : ‖inner ℂ (eigVec 37) (eigVec 36)‖^2 = (5328:ℝ)/5329 ∧
    ‖eigProj 37 (eigVec 36)‖^2 = (5328:ℝ)/5329 := by
  rw [overlap_inner_sq 37 36 (by norm_num) (by norm_num),overlap_projection_norm_sq 37 36 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_37 : ‖inner ℂ (eigVec 38) (eigVec 37)‖^2 = (5624:ℝ)/5625 ∧
    ‖eigProj 38 (eigVec 37)‖^2 = (5624:ℝ)/5625 := by
  rw [overlap_inner_sq 38 37 (by norm_num) (by norm_num),overlap_projection_norm_sq 38 37 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_38 : ‖inner ℂ (eigVec 39) (eigVec 38)‖^2 = (5928:ℝ)/5929 ∧
    ‖eigProj 39 (eigVec 38)‖^2 = (5928:ℝ)/5929 := by
  rw [overlap_inner_sq 39 38 (by norm_num) (by norm_num),overlap_projection_norm_sq 39 38 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_39 : ‖inner ℂ (eigVec 40) (eigVec 39)‖^2 = (6240:ℝ)/6241 ∧
    ‖eigProj 40 (eigVec 39)‖^2 = (6240:ℝ)/6241 := by
  rw [overlap_inner_sq 40 39 (by norm_num) (by norm_num),overlap_projection_norm_sq 40 39 (by norm_num) (by norm_num)]
  norm_num [overlap]

theorem sample_40 : ‖inner ℂ (eigVec 41) (eigVec 40)‖^2 = (6560:ℝ)/6561 ∧
    ‖eigProj 41 (eigVec 40)‖^2 = (6560:ℝ)/6561 := by
  rw [overlap_inner_sq 41 40 (by norm_num) (by norm_num),overlap_projection_norm_sq 41 40 (by norm_num) (by norm_num)]
  norm_num [overlap]

#print axioms sample_01
#print axioms sample_02
#print axioms sample_03
#print axioms sample_04
#print axioms sample_05
#print axioms sample_06
#print axioms sample_07
#print axioms sample_08
#print axioms sample_09
#print axioms sample_10
#print axioms sample_11
#print axioms sample_12
#print axioms sample_13
#print axioms sample_14
#print axioms sample_15
#print axioms sample_16
#print axioms sample_17
#print axioms sample_18
#print axioms sample_19
#print axioms sample_20
#print axioms sample_21
#print axioms sample_22
#print axioms sample_23
#print axioms sample_24
#print axioms sample_25
#print axioms sample_26
#print axioms sample_27
#print axioms sample_28
#print axioms sample_29
#print axioms sample_30
#print axioms sample_31
#print axioms sample_32
#print axioms sample_33
#print axioms sample_34
#print axioms sample_35
#print axioms sample_36
#print axioms sample_37
#print axioms sample_38
#print axioms sample_39
#print axioms sample_40
end M16RobinOverlapAudit
