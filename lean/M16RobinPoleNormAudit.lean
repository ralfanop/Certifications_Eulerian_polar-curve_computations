import M16RobinQuantitative

/-! Exact finite parameter certificates for the quantitative Robin identities. -/
noncomputable section
open InnerProductSpace Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletPole M16RobinQuantitative
namespace M16RobinPoleNormAudit

theorem sample_01 : ‖robinDiffT 2 1‖ = (1:ℝ)/4 ∧
    ((2:ℝ)^2-1^2)*‖robinDiffT 2 1‖ = (3:ℝ)/4 ∧
    rho 2 1 = 3 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<2) (by norm_num : (1:ℝ)<2)]
  norm_num [rho]

theorem sample_02 : ‖robinDiffT 3 2‖ = (1:ℝ)/6 ∧
    ((3:ℝ)^2-2^2)*‖robinDiffT 3 2‖ = (5:ℝ)/6 ∧
    rho 3 2 = 5 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<3) (by norm_num : (2:ℝ)<3)]
  norm_num [rho]

theorem sample_03 : ‖robinDiffT 4 3‖ = (1:ℝ)/8 ∧
    ((4:ℝ)^2-3^2)*‖robinDiffT 4 3‖ = (7:ℝ)/8 ∧
    rho 4 3 = 7 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<4) (by norm_num : (3:ℝ)<4)]
  norm_num [rho]

theorem sample_04 : ‖robinDiffT 5 4‖ = (1:ℝ)/10 ∧
    ((5:ℝ)^2-4^2)*‖robinDiffT 5 4‖ = (9:ℝ)/10 ∧
    rho 5 4 = 9 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<5) (by norm_num : (4:ℝ)<5)]
  norm_num [rho]

theorem sample_05 : ‖robinDiffT 6 5‖ = (1:ℝ)/12 ∧
    ((6:ℝ)^2-5^2)*‖robinDiffT 6 5‖ = (11:ℝ)/12 ∧
    rho 6 5 = 11 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<6) (by norm_num : (5:ℝ)<6)]
  norm_num [rho]

theorem sample_06 : ‖robinDiffT 7 6‖ = (1:ℝ)/14 ∧
    ((7:ℝ)^2-6^2)*‖robinDiffT 7 6‖ = (13:ℝ)/14 ∧
    rho 7 6 = 13 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<7) (by norm_num : (6:ℝ)<7)]
  norm_num [rho]

theorem sample_07 : ‖robinDiffT 8 7‖ = (1:ℝ)/16 ∧
    ((8:ℝ)^2-7^2)*‖robinDiffT 8 7‖ = (15:ℝ)/16 ∧
    rho 8 7 = 15 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<8) (by norm_num : (7:ℝ)<8)]
  norm_num [rho]

theorem sample_08 : ‖robinDiffT 9 8‖ = (1:ℝ)/18 ∧
    ((9:ℝ)^2-8^2)*‖robinDiffT 9 8‖ = (17:ℝ)/18 ∧
    rho 9 8 = 17 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<9) (by norm_num : (8:ℝ)<9)]
  norm_num [rho]

theorem sample_09 : ‖robinDiffT 10 9‖ = (1:ℝ)/20 ∧
    ((10:ℝ)^2-9^2)*‖robinDiffT 10 9‖ = (19:ℝ)/20 ∧
    rho 10 9 = 19 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<10) (by norm_num : (9:ℝ)<10)]
  norm_num [rho]

theorem sample_10 : ‖robinDiffT 11 10‖ = (1:ℝ)/22 ∧
    ((11:ℝ)^2-10^2)*‖robinDiffT 11 10‖ = (21:ℝ)/22 ∧
    rho 11 10 = 21 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<11) (by norm_num : (10:ℝ)<11)]
  norm_num [rho]

theorem sample_11 : ‖robinDiffT 12 11‖ = (1:ℝ)/24 ∧
    ((12:ℝ)^2-11^2)*‖robinDiffT 12 11‖ = (23:ℝ)/24 ∧
    rho 12 11 = 23 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<12) (by norm_num : (11:ℝ)<12)]
  norm_num [rho]

theorem sample_12 : ‖robinDiffT 13 12‖ = (1:ℝ)/26 ∧
    ((13:ℝ)^2-12^2)*‖robinDiffT 13 12‖ = (25:ℝ)/26 ∧
    rho 13 12 = 25 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<13) (by norm_num : (12:ℝ)<13)]
  norm_num [rho]

theorem sample_13 : ‖robinDiffT 14 13‖ = (1:ℝ)/28 ∧
    ((14:ℝ)^2-13^2)*‖robinDiffT 14 13‖ = (27:ℝ)/28 ∧
    rho 14 13 = 27 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<14) (by norm_num : (13:ℝ)<14)]
  norm_num [rho]

theorem sample_14 : ‖robinDiffT 15 14‖ = (1:ℝ)/30 ∧
    ((15:ℝ)^2-14^2)*‖robinDiffT 15 14‖ = (29:ℝ)/30 ∧
    rho 15 14 = 29 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<15) (by norm_num : (14:ℝ)<15)]
  norm_num [rho]

theorem sample_15 : ‖robinDiffT 16 15‖ = (1:ℝ)/32 ∧
    ((16:ℝ)^2-15^2)*‖robinDiffT 16 15‖ = (31:ℝ)/32 ∧
    rho 16 15 = 31 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<16) (by norm_num : (15:ℝ)<16)]
  norm_num [rho]

theorem sample_16 : ‖robinDiffT 17 16‖ = (1:ℝ)/34 ∧
    ((17:ℝ)^2-16^2)*‖robinDiffT 17 16‖ = (33:ℝ)/34 ∧
    rho 17 16 = 33 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<17) (by norm_num : (16:ℝ)<17)]
  norm_num [rho]

theorem sample_17 : ‖robinDiffT 18 17‖ = (1:ℝ)/36 ∧
    ((18:ℝ)^2-17^2)*‖robinDiffT 18 17‖ = (35:ℝ)/36 ∧
    rho 18 17 = 35 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<18) (by norm_num : (17:ℝ)<18)]
  norm_num [rho]

theorem sample_18 : ‖robinDiffT 19 18‖ = (1:ℝ)/38 ∧
    ((19:ℝ)^2-18^2)*‖robinDiffT 19 18‖ = (37:ℝ)/38 ∧
    rho 19 18 = 37 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<19) (by norm_num : (18:ℝ)<19)]
  norm_num [rho]

theorem sample_19 : ‖robinDiffT 20 19‖ = (1:ℝ)/40 ∧
    ((20:ℝ)^2-19^2)*‖robinDiffT 20 19‖ = (39:ℝ)/40 ∧
    rho 20 19 = 39 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<20) (by norm_num : (19:ℝ)<20)]
  norm_num [rho]

theorem sample_20 : ‖robinDiffT 21 20‖ = (1:ℝ)/42 ∧
    ((21:ℝ)^2-20^2)*‖robinDiffT 21 20‖ = (41:ℝ)/42 ∧
    rho 21 20 = 41 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<21) (by norm_num : (20:ℝ)<21)]
  norm_num [rho]

theorem sample_21 : ‖robinDiffT 22 21‖ = (1:ℝ)/44 ∧
    ((22:ℝ)^2-21^2)*‖robinDiffT 22 21‖ = (43:ℝ)/44 ∧
    rho 22 21 = 43 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<22) (by norm_num : (21:ℝ)<22)]
  norm_num [rho]

theorem sample_22 : ‖robinDiffT 23 22‖ = (1:ℝ)/46 ∧
    ((23:ℝ)^2-22^2)*‖robinDiffT 23 22‖ = (45:ℝ)/46 ∧
    rho 23 22 = 45 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<23) (by norm_num : (22:ℝ)<23)]
  norm_num [rho]

theorem sample_23 : ‖robinDiffT 24 23‖ = (1:ℝ)/48 ∧
    ((24:ℝ)^2-23^2)*‖robinDiffT 24 23‖ = (47:ℝ)/48 ∧
    rho 24 23 = 47 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<24) (by norm_num : (23:ℝ)<24)]
  norm_num [rho]

theorem sample_24 : ‖robinDiffT 25 24‖ = (1:ℝ)/50 ∧
    ((25:ℝ)^2-24^2)*‖robinDiffT 25 24‖ = (49:ℝ)/50 ∧
    rho 25 24 = 49 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<25) (by norm_num : (24:ℝ)<25)]
  norm_num [rho]

theorem sample_25 : ‖robinDiffT 26 25‖ = (1:ℝ)/52 ∧
    ((26:ℝ)^2-25^2)*‖robinDiffT 26 25‖ = (51:ℝ)/52 ∧
    rho 26 25 = 51 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<26) (by norm_num : (25:ℝ)<26)]
  norm_num [rho]

theorem sample_26 : ‖robinDiffT 27 26‖ = (1:ℝ)/54 ∧
    ((27:ℝ)^2-26^2)*‖robinDiffT 27 26‖ = (53:ℝ)/54 ∧
    rho 27 26 = 53 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<27) (by norm_num : (26:ℝ)<27)]
  norm_num [rho]

theorem sample_27 : ‖robinDiffT 28 27‖ = (1:ℝ)/56 ∧
    ((28:ℝ)^2-27^2)*‖robinDiffT 28 27‖ = (55:ℝ)/56 ∧
    rho 28 27 = 55 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<28) (by norm_num : (27:ℝ)<28)]
  norm_num [rho]

theorem sample_28 : ‖robinDiffT 29 28‖ = (1:ℝ)/58 ∧
    ((29:ℝ)^2-28^2)*‖robinDiffT 29 28‖ = (57:ℝ)/58 ∧
    rho 29 28 = 57 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<29) (by norm_num : (28:ℝ)<29)]
  norm_num [rho]

theorem sample_29 : ‖robinDiffT 30 29‖ = (1:ℝ)/60 ∧
    ((30:ℝ)^2-29^2)*‖robinDiffT 30 29‖ = (59:ℝ)/60 ∧
    rho 30 29 = 59 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<30) (by norm_num : (29:ℝ)<30)]
  norm_num [rho]

theorem sample_30 : ‖robinDiffT 31 30‖ = (1:ℝ)/62 ∧
    ((31:ℝ)^2-30^2)*‖robinDiffT 31 30‖ = (61:ℝ)/62 ∧
    rho 31 30 = 61 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<31) (by norm_num : (30:ℝ)<31)]
  norm_num [rho]

theorem sample_31 : ‖robinDiffT 32 31‖ = (1:ℝ)/64 ∧
    ((32:ℝ)^2-31^2)*‖robinDiffT 32 31‖ = (63:ℝ)/64 ∧
    rho 32 31 = 63 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<32) (by norm_num : (31:ℝ)<32)]
  norm_num [rho]

theorem sample_32 : ‖robinDiffT 33 32‖ = (1:ℝ)/66 ∧
    ((33:ℝ)^2-32^2)*‖robinDiffT 33 32‖ = (65:ℝ)/66 ∧
    rho 33 32 = 65 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<33) (by norm_num : (32:ℝ)<33)]
  norm_num [rho]

theorem sample_33 : ‖robinDiffT 34 33‖ = (1:ℝ)/68 ∧
    ((34:ℝ)^2-33^2)*‖robinDiffT 34 33‖ = (67:ℝ)/68 ∧
    rho 34 33 = 67 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<34) (by norm_num : (33:ℝ)<34)]
  norm_num [rho]

theorem sample_34 : ‖robinDiffT 35 34‖ = (1:ℝ)/70 ∧
    ((35:ℝ)^2-34^2)*‖robinDiffT 35 34‖ = (69:ℝ)/70 ∧
    rho 35 34 = 69 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<35) (by norm_num : (34:ℝ)<35)]
  norm_num [rho]

theorem sample_35 : ‖robinDiffT 36 35‖ = (1:ℝ)/72 ∧
    ((36:ℝ)^2-35^2)*‖robinDiffT 36 35‖ = (71:ℝ)/72 ∧
    rho 36 35 = 71 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<36) (by norm_num : (35:ℝ)<36)]
  norm_num [rho]

theorem sample_36 : ‖robinDiffT 37 36‖ = (1:ℝ)/74 ∧
    ((37:ℝ)^2-36^2)*‖robinDiffT 37 36‖ = (73:ℝ)/74 ∧
    rho 37 36 = 73 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<37) (by norm_num : (36:ℝ)<37)]
  norm_num [rho]

theorem sample_37 : ‖robinDiffT 38 37‖ = (1:ℝ)/76 ∧
    ((38:ℝ)^2-37^2)*‖robinDiffT 38 37‖ = (75:ℝ)/76 ∧
    rho 38 37 = 75 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<38) (by norm_num : (37:ℝ)<38)]
  norm_num [rho]

theorem sample_38 : ‖robinDiffT 39 38‖ = (1:ℝ)/78 ∧
    ((39:ℝ)^2-38^2)*‖robinDiffT 39 38‖ = (77:ℝ)/78 ∧
    rho 39 38 = 77 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<39) (by norm_num : (38:ℝ)<39)]
  norm_num [rho]

theorem sample_39 : ‖robinDiffT 40 39‖ = (1:ℝ)/80 ∧
    ((40:ℝ)^2-39^2)*‖robinDiffT 40 39‖ = (79:ℝ)/80 ∧
    rho 40 39 = 79 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<40) (by norm_num : (39:ℝ)<40)]
  norm_num [rho]

theorem sample_40 : ‖robinDiffT 41 40‖ = (1:ℝ)/82 ∧
    ((41:ℝ)^2-40^2)*‖robinDiffT 41 40‖ = (81:ℝ)/82 ∧
    rho 41 40 = 81 := by
  rw [norm_robinDiffT (by norm_num : (0:ℝ)<41) (by norm_num : (40:ℝ)<41)]
  norm_num [rho]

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
end M16RobinPoleNormAudit
