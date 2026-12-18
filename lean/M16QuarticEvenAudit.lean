import M16QuarticMomentRecurrence

/-! Exact indexed consequences of the actual normalized quartic moment recurrence. -/
noncomputable section
open M16QuarticMomentRecurrence
namespace M16QuarticEvenAudit

theorem level_01 : evenMoment 2 0 = (10:ℝ) := by
  rw [show (2:ℕ) = 2*(0+1) by decide,zero_even_step]
  rw [show evenMoment (2*0) 0 = 1 by exact even_moment_zero 0]
  norm_num

theorem level_02 : evenMoment 4 0 = (500:ℝ) := by
  rw [show (4:ℕ) = 2*(1+1) by decide,zero_even_step]
  rw [level_01]
  norm_num

theorem level_03 : evenMoment 6 0 = (45000:ℝ) := by
  rw [show (6:ℕ) = 2*(2+1) by decide,zero_even_step]
  rw [level_02]
  norm_num

theorem level_04 : evenMoment 8 0 = (5850000:ℝ) := by
  rw [show (8:ℕ) = 2*(3+1) by decide,zero_even_step]
  rw [level_03]
  norm_num

theorem level_05 : evenMoment 10 0 = (994500000:ℝ) := by
  rw [show (10:ℕ) = 2*(4+1) by decide,zero_even_step]
  rw [level_04]
  norm_num

theorem level_06 : evenMoment 12 0 = (208845000000:ℝ) := by
  rw [show (12:ℕ) = 2*(5+1) by decide,zero_even_step]
  rw [level_05]
  norm_num

theorem level_07 : evenMoment 14 0 = (52211250000000:ℝ) := by
  rw [show (14:ℕ) = 2*(6+1) by decide,zero_even_step]
  rw [level_06]
  norm_num

theorem level_08 : evenMoment 16 0 = (15141262500000000:ℝ) := by
  rw [show (16:ℕ) = 2*(7+1) by decide,zero_even_step]
  rw [level_07]
  norm_num

theorem level_09 : evenMoment 18 0 = (4996616625000000000:ℝ) := by
  rw [show (18:ℕ) = 2*(8+1) by decide,zero_even_step]
  rw [level_08]
  norm_num

theorem level_10 : evenMoment 20 0 = (1848748151250000000000:ℝ) := by
  rw [show (20:ℕ) = 2*(9+1) by decide,zero_even_step]
  rw [level_09]
  norm_num

theorem level_11 : evenMoment 22 0 = (757986742012500000000000:ℝ) := by
  rw [show (22:ℕ) = 2*(10+1) by decide,zero_even_step]
  rw [level_10]
  norm_num

theorem level_12 : evenMoment 24 0 = (341094033905625000000000000:ℝ) := by
  rw [show (24:ℕ) = 2*(11+1) by decide,zero_even_step]
  rw [level_11]
  norm_num

theorem level_13 : evenMoment 26 0 = (167136076613756250000000000000:ℝ) := by
  rw [show (26:ℕ) = 2*(12+1) by decide,zero_even_step]
  rw [level_12]
  norm_num

theorem level_14 : evenMoment 28 0 = (88582120605290812500000000000000:ℝ) := by
  rw [show (28:ℕ) = 2*(13+1) by decide,zero_even_step]
  rw [level_13]
  norm_num

theorem level_15 : evenMoment 30 0 = (50491808745015763125000000000000000:ℝ) := by
  rw [show (30:ℕ) = 2*(14+1) by decide,zero_even_step]
  rw [level_14]
  norm_num

theorem level_16 : evenMoment 32 0 = (30800003334459615506250000000000000000:ℝ) := by
  rw [show (32:ℕ) = 2*(15+1) by decide,zero_even_step]
  rw [level_15]
  norm_num

theorem level_17 : evenMoment 34 0 = (20020002167398750079062500000000000000000:ℝ) := by
  rw [show (34:ℕ) = 2*(16+1) by decide,zero_even_step]
  rw [level_16]
  norm_num

theorem level_18 : evenMoment 36 0 = (13813801495505137554553125000000000000000000:ℝ) := by
  rw [show (36:ℕ) = 2*(17+1) by decide,zero_even_step]
  rw [level_17]
  norm_num

theorem level_19 : evenMoment 38 0 = (10084075091718750414823781250000000000000000000:ℝ) := by
  rw [show (38:ℕ) = 2*(18+1) by decide,zero_even_step]
  rw [level_18]
  norm_num

theorem level_20 : evenMoment 40 0 = (7764737820623437819414311562500000000000000000000:ℝ) := by
  rw [show (40:ℕ) = 2*(19+1) by decide,zero_even_step]
  rw [level_19]
  norm_num

theorem level_21 : evenMoment 42 0 = (6289437634704984633725592365625000000000000000000000:ℝ) := by
  rw [show (42:ℕ) = 2*(20+1) by decide,zero_even_step]
  rw [level_20]
  norm_num

theorem level_22 : evenMoment 44 0 = (5346021989499236938666753510781250000000000000000000000:ℝ) := by
  rw [show (44:ℕ) = 2*(21+1) by decide,zero_even_step]
  rw [level_21]
  norm_num

theorem level_23 : evenMoment 46 0 = (4757959570654320875413410624595312500000000000000000000000:ℝ) := by
  rw [show (46:ℕ) = 2*(22+1) by decide,zero_even_step]
  rw [level_22]
  norm_num

theorem level_24 : evenMoment 48 0 = (4424902400708518414134471880873640625000000000000000000000000:ℝ) := by
  rw [show (48:ℕ) = 2*(23+1) by decide,zero_even_step]
  rw [level_23]
  norm_num

theorem level_25 : evenMoment 50 0 = (4292155328687262861710437724447431406250000000000000000000000000:ℝ) := by
  rw [show (50:ℕ) = 2*(24+1) by decide,zero_even_step]
  rw [level_24]
  norm_num

theorem level_26 : evenMoment 52 0 = (4335076881974135490327542101691905720312500000000000000000000000000:ℝ) := by
  rw [show (52:ℕ) = 2*(25+1) by decide,zero_even_step]
  rw [level_25]
  norm_num

theorem level_27 : evenMoment 54 0 = (4551830726072842264843919206776501006328125000000000000000000000000000:ℝ) := by
  rw [show (54:ℕ) = 2*(26+1) by decide,zero_even_step]
  rw [level_26]
  norm_num

theorem level_28 : evenMoment 56 0 = (4961495491419398068679871935386386096897656250000000000000000000000000000:ℝ) := by
  rw [show (56:ℕ) = 2*(27+1) by decide,zero_even_step]
  rw [level_27]
  norm_num

theorem level_29 : evenMoment 58 0 = (5606489905303919817608255286986616289494351562500000000000000000000000000000:ℝ) := by
  rw [show (58:ℕ) = 2*(28+1) by decide,zero_even_step]
  rw [level_28]
  norm_num

theorem level_30 : evenMoment 60 0 = (6559593189205586186601658685774341058708391328125000000000000000000000000000000:ℝ) := by
  rw [show (60:ℕ) = 2*(29+1) by decide,zero_even_step]
  rw [level_29]
  norm_num

theorem level_31 : evenMoment 62 0 = (7937107758938759285788007009786952681037153507031250000000000000000000000000000000:ℝ) := by
  rw [show (62:ℕ) = 2*(30+1) by decide,zero_even_step]
  rw [level_30]
  norm_num

theorem level_32 : evenMoment 64 0 = (9921384698673449107235008762233690851296441883789062500000000000000000000000000000000:ℝ) := by
  rw [show (64:ℕ) = 2*(31+1) by decide,zero_even_step]
  rw [level_31]
  norm_num

theorem level_33 : evenMoment 66 0 = (12798586261288749348333161303281461198172410030087890625000000000000000000000000000000000:ℝ) := by
  rw [show (66:ℕ) = 2*(32+1) by decide,zero_even_step]
  rw [level_32]
  norm_num

theorem level_34 : evenMoment 68 0 = (17022119727514036633283104533364343393569305340016894531250000000000000000000000000000000000:ℝ) := by
  rw [show (68:ℕ) = 2*(33+1) by decide,zero_even_step]
  rw [level_33]
  norm_num

theorem level_35 : evenMoment 70 0 = (23320304026694230187597853210709150449189948315823145507812500000000000000000000000000000000000:ℝ) := by
  rw [show (70:ℕ) = 2*(34+1) by decide,zero_even_step]
  rw [level_34]
  norm_num

theorem level_36 : evenMoment 72 0 = (32881628677638864564512973027099902133357827125310635166015625000000000000000000000000000000000000:ℝ) := by
  rw [show (72:ℕ) = 2*(35+1) by decide,zero_even_step]
  rw [level_35]
  norm_num

theorem level_37 : evenMoment 74 0 = (47678361582576353618543810889294858093368849331700420990722656250000000000000000000000000000000000000:ℝ) := by
  rw [show (74:ℕ) = 2*(36+1) by decide,zero_even_step]
  rw [level_36]
  norm_num

theorem level_38 : evenMoment 76 0 = (71040758758038766891630278225049338559119585504233627276176757812500000000000000000000000000000000000000:ℝ) := by
  rw [show (76:ℕ) = 2*(37+1) by decide,zero_even_step]
  rw [level_37]
  norm_num

theorem level_39 : evenMoment 78 0 = (108692360899799313344194325684325487995452965821477449732550439453125000000000000000000000000000000000000000:ℝ) := by
  rw [show (78:ℕ) = 2*(38+1) by decide,zero_even_step]
  rw [level_38]
  norm_num

theorem level_40 : evenMoment 80 0 = (170647006612684921950385091324391016152861156339719596080104189941406250000000000000000000000000000000000000000:ℝ) := by
  rw [show (80:ℕ) = 2*(39+1) by decide,zero_even_step]
  rw [level_39]
  norm_num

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
#print axioms level_40
end M16QuarticEvenAudit
