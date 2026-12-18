import M16QuarticEvenAudit
import M16QuarticOddAudit

/-! Exact indexed consequences of the actual normalized quartic moment recurrence. -/
noncomputable section
open M16QuarticMomentRecurrence
namespace M16QuarticDerivativeAudit

theorem level_01 : HasDerivAt (evenMoment 2) (-(120:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 2 0
  rw [M16QuarticEvenAudit.level_01,M16QuarticOddAudit.level_01] at h
  convert h using 1 <;> ring

theorem level_02 : HasDerivAt (evenMoment 4) (-(9600:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 4 0
  rw [M16QuarticEvenAudit.level_02,M16QuarticOddAudit.level_02] at h
  convert h using 1 <;> ring

theorem level_03 : HasDerivAt (evenMoment 6) (-(1116000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 6 0
  rw [M16QuarticEvenAudit.level_03,M16QuarticOddAudit.level_03] at h
  convert h using 1 <;> ring

theorem level_04 : HasDerivAt (evenMoment 8) (-(172800000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 8 0
  rw [M16QuarticEvenAudit.level_04,M16QuarticOddAudit.level_04] at h
  convert h using 1 <;> ring

theorem level_05 : HasDerivAt (evenMoment 10) (-(33534000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 10 0
  rw [M16QuarticEvenAudit.level_05,M16QuarticOddAudit.level_05] at h
  convert h using 1 <;> ring

theorem level_06 : HasDerivAt (evenMoment 12) (-(7832160000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 12 0
  rw [M16QuarticEvenAudit.level_06,M16QuarticOddAudit.level_06] at h
  convert h using 1 <;> ring

theorem level_07 : HasDerivAt (evenMoment 14) (-(2139744600000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 14 0
  rw [M16QuarticEvenAudit.level_07,M16QuarticOddAudit.level_07] at h
  convert h using 1 <;> ring

theorem level_08 : HasDerivAt (evenMoment 16) (-(669586176000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 16 0
  rw [M16QuarticEvenAudit.level_08,M16QuarticOddAudit.level_08] at h
  convert h using 1 <;> ring

theorem level_09 : HasDerivAt (evenMoment 18) (-(236172113100000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 18 0
  rw [M16QuarticEvenAudit.level_09,M16QuarticOddAudit.level_09] at h
  convert h using 1 <;> ring

theorem level_10 : HasDerivAt (evenMoment 20) (-(92706718104000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 20 0
  rw [M16QuarticEvenAudit.level_10,M16QuarticOddAudit.level_10] at h
  convert h using 1 <;> ring

theorem level_11 : HasDerivAt (evenMoment 22) (-(40085738562870000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 22 0
  rw [M16QuarticEvenAudit.level_11,M16QuarticOddAudit.level_11] at h
  convert h using 1 <;> ring

theorem level_12 : HasDerivAt (evenMoment 24) (-(18931255533590400000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 24 0
  rw [M16QuarticEvenAudit.level_12,M16QuarticOddAudit.level_12] at h
  convert h using 1 <;> ring

theorem level_13 : HasDerivAt (evenMoment 26) (-(9695871606199779000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 26 0
  rw [M16QuarticEvenAudit.level_13,M16QuarticOddAudit.level_13] at h
  convert h using 1 <;> ring

theorem level_14 : HasDerivAt (evenMoment 28) (-(5352785712603529200000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 28 0
  rw [M16QuarticEvenAudit.level_14,M16QuarticOddAudit.level_14] at h
  convert h using 1 <;> ring

theorem level_15 : HasDerivAt (evenMoment 30) (-(3168773424908717125500000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 30 0
  rw [M16QuarticEvenAudit.level_15,M16QuarticOddAudit.level_15] at h
  convert h using 1 <;> ring

theorem level_16 : HasDerivAt (evenMoment 32) (-(2002386274741893680640000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 32 0
  rw [M16QuarticEvenAudit.level_16,M16QuarticOddAudit.level_16] at h
  convert h using 1 <;> ring

theorem level_17 : HasDerivAt (evenMoment 34) (-(1345294804477203919889550000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 34 0
  rw [M16QuarticEvenAudit.level_17,M16QuarticOddAudit.level_17] at h
  convert h using 1 <;> ring

theorem level_18 : HasDerivAt (evenMoment 36) (-(957561711438902633131068000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 36 0
  rw [M16QuarticEvenAudit.level_18,M16QuarticOddAudit.level_18] at h
  convert h using 1 <;> ring

theorem level_19 : HasDerivAt (evenMoment 38) (-(719828939758637591354847375000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 38 0
  rw [M16QuarticEvenAudit.level_19,M16QuarticOddAudit.level_19] at h
  convert h using 1 <;> ring

theorem level_20 : HasDerivAt (evenMoment 40) (-(569874951420329947220108280000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 40 0
  rw [M16QuarticEvenAudit.level_20,M16QuarticOddAudit.level_20] at h
  convert h using 1 <;> ring

theorem level_21 : HasDerivAt (evenMoment 42) (-(473927978217348668731019589787500000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 42 0
  rw [M16QuarticEvenAudit.level_21,M16QuarticOddAudit.level_21] at h
  convert h using 1 <;> ring

theorem level_22 : HasDerivAt (evenMoment 44) (-(413072073565257939952034114199000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 44 0
  rw [M16QuarticEvenAudit.level_22,M16QuarticOddAudit.level_22] at h
  convert h using 1 <;> ring

theorem level_23 : HasDerivAt (evenMoment 46) (-(376537109583124633788991054342383750000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 46 0
  rw [M16QuarticEvenAudit.level_23,M16QuarticOddAudit.level_23] at h
  convert h using 1 <;> ring

theorem level_24 : HasDerivAt (evenMoment 48) (-(358281209252446920604591110900216000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 48 0
  rw [M16QuarticEvenAudit.level_24,M16QuarticOddAudit.level_24] at h
  convert h using 1 <;> ring

theorem level_25 : HasDerivAt (evenMoment 50) (-(355229385448007473608241336416918676875000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 50 0
  rw [M16QuarticEvenAudit.level_25,M16QuarticOddAudit.level_25] at h
  convert h using 1 <;> ring

theorem level_26 : HasDerivAt (evenMoment 52) (-(366401325650890169359893829036359928950000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 52 0
  rw [M16QuarticEvenAudit.level_26,M16QuarticOddAudit.level_26] at h
  convert h using 1 <;> ring

theorem level_27 : HasDerivAt (evenMoment 54) (-(392569627672289377473925702121108152662937500000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 54 0
  rw [M16QuarticEvenAudit.level_27,M16QuarticOddAudit.level_27] at h
  convert h using 1 <;> ring

theorem level_28 : HasDerivAt (evenMoment 56) (-(436298506403369950067838799659243229576620000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 56 0
  rw [M16QuarticEvenAudit.level_28,M16QuarticOddAudit.level_28] at h
  convert h using 1 <;> ring

theorem level_29 : HasDerivAt (evenMoment 58) (-(502338661822845770346256204240376080344740718750000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 58 0
  rw [M16QuarticEvenAudit.level_29,M16QuarticOddAudit.level_29] at h
  convert h using 1 <;> ring

theorem level_30 : HasDerivAt (evenMoment 60) (-(598455786357822937090157873680485929564980777500000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 60 0
  rw [M16QuarticEvenAudit.level_30,M16QuarticOddAudit.level_30] at h
  convert h using 1 <;> ring

theorem level_31 : HasDerivAt (evenMoment 62) (-(736887768402826882963286383669290614291971363284375000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 62 0
  rw [M16QuarticEvenAudit.level_31,M16QuarticOddAudit.level_31] at h
  convert h using 1 <;> ring

theorem level_32 : HasDerivAt (evenMoment 64) (-(936799918802662792477668268101173514472528089792000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 64 0
  rw [M16QuarticEvenAudit.level_32,M16QuarticOddAudit.level_32] at h
  convert h using 1 <;> ring

theorem level_33 : HasDerivAt (evenMoment 66) (-(1228398459795329072038613632264005346861167370653574687500000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 66 0
  rw [M16QuarticEvenAudit.level_33,M16QuarticOddAudit.level_33] at h
  convert h using 1 <;> ring

theorem level_34 : HasDerivAt (evenMoment 68) (-(1659873751075048897173928382912800993606356639585936375000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 68 0
  rw [M16QuarticEvenAudit.level_34,M16QuarticOddAudit.level_34] at h
  convert h using 1 <;> ring

theorem level_35 : HasDerivAt (evenMoment 70) (-(2309267168361619651467754424792797102320064045665253588593750000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 70 0
  rw [M16QuarticEvenAudit.level_35,M16QuarticOddAudit.level_35] at h
  convert h using 1 <;> ring

theorem level_36 : HasDerivAt (evenMoment 72) (-(3305050487240319409221400569838984954371594379099211409150000000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 72 0
  rw [M16QuarticEvenAudit.level_36,M16QuarticOddAudit.level_36] at h
  convert h using 1 <;> ring

theorem level_37 : HasDerivAt (evenMoment 74) (-(4862370011684586195303200394426559871182246676530878047670421875000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 74 0
  rw [M16QuarticEvenAudit.level_37,M16QuarticOddAudit.level_37] at h
  convert h using 1 <;> ring

theorem level_38 : HasDerivAt (evenMoment 76) (-(7347900121033634317342057852890820788456396743481429902501223750000000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 76 0
  rw [M16QuarticEvenAudit.level_38,M16QuarticOddAudit.level_38] at h
  convert h using 1 <;> ring

theorem level_39 : HasDerivAt (evenMoment 78) (-(11397770078653097843907185305367778142734509302656724384150038023437500000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 78 0
  rw [M16QuarticEvenAudit.level_39,M16QuarticOddAudit.level_39] at h
  convert h using 1 <;> ring

theorem level_40 : HasDerivAt (evenMoment 80) (-(18135497508366401489413727954616886305507324147122769064766466510000000000000000000000000000000000000000000000000:ℝ)*evenMoment 1 0) 0 := by
  have h := even_derivative 80 0
  rw [M16QuarticEvenAudit.level_40,M16QuarticOddAudit.level_40] at h
  convert h using 1 <;> ring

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
end M16QuarticDerivativeAudit
