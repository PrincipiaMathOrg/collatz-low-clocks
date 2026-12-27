import Collatz.Community.Ledger.OriginalSparseReturnRaySupport
import Collatz.Community.Ledger.OriginalSignedWallChildSurvival
import Collatz.Community.Ledger.OriginalSignedWallIteration

/-! # An intermediate repeated crossed reduction leaves the original sparse domain

The original table has two incident rows at one residue modulo
2^16 times 3^10. Fifty-two binary factors and ten ternary factors in the
centered mass force both incident sources to drop by steps 10 and 51.
This includes middle parents and terminals of the repeated comparison.
-/
namespace CollatzConjecture.OriginalSignedWallStationaryDomain

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
open OriginalSparseReturnRaySupport (zeroRay)
open OriginalSignedWallChildSurvival (row)
open OriginalSignedWallIteration (centered)
local notation "T" => shortcutStep

private abbrev base : ℕ := 1149873363246951905381122042
private abbrev stride : ℕ := 1271949555254253506135064576
private abbrev Q : ℕ := 282429536481
private abbrev A : ℕ := 274877906944
private abbrev P : ℕ := 3397252502854
private abbrev supportBase : ℕ := 1295908858
private abbrev supportStride : ℕ := 3869835264
private abbrev terminalBase : ℕ := 110680403424668090362
private abbrev terminalStride : ℕ := 265933054396600418304

/-- An incoming and an outgoing copy constrain opposite prime-power
coordinates of the middle parent. Fourteen binary places at the first
parent suffice. -/
theorem coordinates {C D E : ℕ} (deep : 2^14∣C+6)
    (enter : 3^24*D+3397252502854=2^38*(C+6))
    (leave : 3^24*E+3397252502854=2^38*(D+6)) :
    ∃ t, D=1149873363246951905381122042+1271949555254253506135064576*t := by
  obtain ⟨k,hk⟩:=deep
  change Q*D+P=A*(C+6) at enter
  change Q*E+P=A*(D+6) at leave
  have inZero : Q*D+P ≡ 0 [MOD 2^52] := Nat.modEq_zero_iff_dvd.mpr ⟨k,by rw [enter,hk,←Nat.mul_assoc];rfl⟩
  have inEq := inZero.trans (by decide +kernel : 0 ≡ Q*base+P [MOD 2^52])
  have binary : D ≡ base [MOD 2^52] := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^52).Coprime Q)
    (Nat.ModEq.add_right_cancel' P inEq)
  have outEq : A*(D+6) ≡ P [MOD Q] := by rw [←leave];simp [Nat.ModEq,Nat.add_mod]
  have ternary : D ≡ base [MOD Q] := Nat.ModEq.add_right_cancel' 6
    (Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Q.Coprime A)
      (outEq.trans (by decide +kernel : P ≡ A*(base+6) [MOD Q])))
  have whole : D ≡ base [MOD stride] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : (2^52).Coprime Q)).mp ⟨binary,ternary⟩
  change D%stride=base%stride at whole
  have rem : D%stride=base := whole.trans (by decide +kernel)
  have repr:=Nat.mod_add_div D stride
  rw [rem] at repr
  exact ⟨D/stride,repr.symm⟩

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private def allows (r : RequestRay) :=
  let g:=r.parentStride.gcd supportStride
  decide (r=zeroRay ∨ r=row ∨ r.parentBase%g≠supportBase%g)

private instance : Inhabited PackedChunk := ⟨⟨0,0,0,0⟩⟩
private def rowsOf (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def chunkCheck (p : PackedChunk) := (rowsOf p).all allows
private def groupCheck (g : List PackedChunk) := g.all chunkCheck

private theorem from_entries (g : List PackedChunk) (n : ℕ) (len : g.length=n)
    (every : ∀ i : Fin n, chunkCheck (g[i.val]!) = true) : groupCheck g=true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have check := every ⟨j,len ▸ hj⟩
  change chunkCheck (g[j]!) = true at check
  rw [getElem!_pos g j hj,eq] at check
  exact check

/- Each theorem checks one block of at most 64 paper rows. -/
private theorem chunk000 : chunkCheck (numericGroup00[0]!) = true := by decide +kernel
private theorem chunk001 : chunkCheck (numericGroup00[1]!) = true := by decide +kernel
private theorem chunk002 : chunkCheck (numericGroup00[2]!) = true := by decide +kernel
private theorem chunk003 : chunkCheck (numericGroup00[3]!) = true := by decide +kernel
private theorem chunk004 : chunkCheck (numericGroup00[4]!) = true := by decide +kernel
private theorem chunk005 : chunkCheck (numericGroup00[5]!) = true := by decide +kernel
private theorem chunk006 : chunkCheck (numericGroup00[6]!) = true := by decide +kernel
private theorem chunk007 : chunkCheck (numericGroup00[7]!) = true := by decide +kernel
private theorem chunk008 : chunkCheck (numericGroup00[8]!) = true := by decide +kernel
private theorem chunk009 : chunkCheck (numericGroup00[9]!) = true := by decide +kernel
private theorem chunk010 : chunkCheck (numericGroup00[10]!) = true := by decide +kernel
private theorem chunk011 : chunkCheck (numericGroup00[11]!) = true := by decide +kernel
private theorem chunk012 : chunkCheck (numericGroup00[12]!) = true := by decide +kernel
private theorem chunk013 : chunkCheck (numericGroup00[13]!) = true := by decide +kernel
private theorem chunk014 : chunkCheck (numericGroup00[14]!) = true := by decide +kernel
private theorem chunk015 : chunkCheck (numericGroup00[15]!) = true := by decide +kernel

private theorem checked00 : groupCheck numericGroup00 = true := by
  apply from_entries numericGroup00 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk000
  · exact chunk001
  · exact chunk002
  · exact chunk003
  · exact chunk004
  · exact chunk005
  · exact chunk006
  · exact chunk007
  · exact chunk008
  · exact chunk009
  · exact chunk010
  · exact chunk011
  · exact chunk012
  · exact chunk013
  · exact chunk014
  · exact chunk015

private theorem chunk016 : chunkCheck (numericGroup01[0]!) = true := by decide +kernel
private theorem chunk017 : chunkCheck (numericGroup01[1]!) = true := by decide +kernel
private theorem chunk018 : chunkCheck (numericGroup01[2]!) = true := by decide +kernel
private theorem chunk019 : chunkCheck (numericGroup01[3]!) = true := by decide +kernel
private theorem chunk020 : chunkCheck (numericGroup01[4]!) = true := by decide +kernel
private theorem chunk021 : chunkCheck (numericGroup01[5]!) = true := by decide +kernel
private theorem chunk022 : chunkCheck (numericGroup01[6]!) = true := by decide +kernel
private theorem chunk023 : chunkCheck (numericGroup01[7]!) = true := by decide +kernel
private theorem chunk024 : chunkCheck (numericGroup01[8]!) = true := by decide +kernel
private theorem chunk025 : chunkCheck (numericGroup01[9]!) = true := by decide +kernel
private theorem chunk026 : chunkCheck (numericGroup01[10]!) = true := by decide +kernel
private theorem chunk027 : chunkCheck (numericGroup01[11]!) = true := by decide +kernel
private theorem chunk028 : chunkCheck (numericGroup01[12]!) = true := by decide +kernel
private theorem chunk029 : chunkCheck (numericGroup01[13]!) = true := by decide +kernel
private theorem chunk030 : chunkCheck (numericGroup01[14]!) = true := by decide +kernel
private theorem chunk031 : chunkCheck (numericGroup01[15]!) = true := by decide +kernel

private theorem checked01 : groupCheck numericGroup01 = true := by
  apply from_entries numericGroup01 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk016
  · exact chunk017
  · exact chunk018
  · exact chunk019
  · exact chunk020
  · exact chunk021
  · exact chunk022
  · exact chunk023
  · exact chunk024
  · exact chunk025
  · exact chunk026
  · exact chunk027
  · exact chunk028
  · exact chunk029
  · exact chunk030
  · exact chunk031

private theorem chunk032 : chunkCheck (numericGroup02[0]!) = true := by decide +kernel
private theorem chunk033 : chunkCheck (numericGroup02[1]!) = true := by decide +kernel
private theorem chunk034 : chunkCheck (numericGroup02[2]!) = true := by decide +kernel
private theorem chunk035 : chunkCheck (numericGroup02[3]!) = true := by decide +kernel
private theorem chunk036 : chunkCheck (numericGroup02[4]!) = true := by decide +kernel
private theorem chunk037 : chunkCheck (numericGroup02[5]!) = true := by decide +kernel
private theorem chunk038 : chunkCheck (numericGroup02[6]!) = true := by decide +kernel
private theorem chunk039 : chunkCheck (numericGroup02[7]!) = true := by decide +kernel
private theorem chunk040 : chunkCheck (numericGroup02[8]!) = true := by decide +kernel
private theorem chunk041 : chunkCheck (numericGroup02[9]!) = true := by decide +kernel
private theorem chunk042 : chunkCheck (numericGroup02[10]!) = true := by decide +kernel
private theorem chunk043 : chunkCheck (numericGroup02[11]!) = true := by decide +kernel
private theorem chunk044 : chunkCheck (numericGroup02[12]!) = true := by decide +kernel
private theorem chunk045 : chunkCheck (numericGroup02[13]!) = true := by decide +kernel
private theorem chunk046 : chunkCheck (numericGroup02[14]!) = true := by decide +kernel
private theorem chunk047 : chunkCheck (numericGroup02[15]!) = true := by decide +kernel

private theorem checked02 : groupCheck numericGroup02 = true := by
  apply from_entries numericGroup02 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk032
  · exact chunk033
  · exact chunk034
  · exact chunk035
  · exact chunk036
  · exact chunk037
  · exact chunk038
  · exact chunk039
  · exact chunk040
  · exact chunk041
  · exact chunk042
  · exact chunk043
  · exact chunk044
  · exact chunk045
  · exact chunk046
  · exact chunk047

private theorem chunk048 : chunkCheck (numericGroup03[0]!) = true := by decide +kernel
private theorem chunk049 : chunkCheck (numericGroup03[1]!) = true := by decide +kernel
private theorem chunk050 : chunkCheck (numericGroup03[2]!) = true := by decide +kernel
private theorem chunk051 : chunkCheck (numericGroup03[3]!) = true := by decide +kernel
private theorem chunk052 : chunkCheck (numericGroup03[4]!) = true := by decide +kernel
private theorem chunk053 : chunkCheck (numericGroup03[5]!) = true := by decide +kernel
private theorem chunk054 : chunkCheck (numericGroup03[6]!) = true := by decide +kernel
private theorem chunk055 : chunkCheck (numericGroup03[7]!) = true := by decide +kernel
private theorem chunk056 : chunkCheck (numericGroup03[8]!) = true := by decide +kernel
private theorem chunk057 : chunkCheck (numericGroup03[9]!) = true := by decide +kernel
private theorem chunk058 : chunkCheck (numericGroup03[10]!) = true := by decide +kernel
private theorem chunk059 : chunkCheck (numericGroup03[11]!) = true := by decide +kernel
private theorem chunk060 : chunkCheck (numericGroup03[12]!) = true := by decide +kernel
private theorem chunk061 : chunkCheck (numericGroup03[13]!) = true := by decide +kernel
private theorem chunk062 : chunkCheck (numericGroup03[14]!) = true := by decide +kernel
private theorem chunk063 : chunkCheck (numericGroup03[15]!) = true := by decide +kernel

private theorem checked03 : groupCheck numericGroup03 = true := by
  apply from_entries numericGroup03 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk048
  · exact chunk049
  · exact chunk050
  · exact chunk051
  · exact chunk052
  · exact chunk053
  · exact chunk054
  · exact chunk055
  · exact chunk056
  · exact chunk057
  · exact chunk058
  · exact chunk059
  · exact chunk060
  · exact chunk061
  · exact chunk062
  · exact chunk063

private theorem chunk064 : chunkCheck (numericGroup04[0]!) = true := by decide +kernel
private theorem chunk065 : chunkCheck (numericGroup04[1]!) = true := by decide +kernel
private theorem chunk066 : chunkCheck (numericGroup04[2]!) = true := by decide +kernel
private theorem chunk067 : chunkCheck (numericGroup04[3]!) = true := by decide +kernel
private theorem chunk068 : chunkCheck (numericGroup04[4]!) = true := by decide +kernel
private theorem chunk069 : chunkCheck (numericGroup04[5]!) = true := by decide +kernel
private theorem chunk070 : chunkCheck (numericGroup04[6]!) = true := by decide +kernel
private theorem chunk071 : chunkCheck (numericGroup04[7]!) = true := by decide +kernel
private theorem chunk072 : chunkCheck (numericGroup04[8]!) = true := by decide +kernel
private theorem chunk073 : chunkCheck (numericGroup04[9]!) = true := by decide +kernel
private theorem chunk074 : chunkCheck (numericGroup04[10]!) = true := by decide +kernel
private theorem chunk075 : chunkCheck (numericGroup04[11]!) = true := by decide +kernel
private theorem chunk076 : chunkCheck (numericGroup04[12]!) = true := by decide +kernel
private theorem chunk077 : chunkCheck (numericGroup04[13]!) = true := by decide +kernel
private theorem chunk078 : chunkCheck (numericGroup04[14]!) = true := by decide +kernel
private theorem chunk079 : chunkCheck (numericGroup04[15]!) = true := by decide +kernel

private theorem checked04 : groupCheck numericGroup04 = true := by
  apply from_entries numericGroup04 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk064
  · exact chunk065
  · exact chunk066
  · exact chunk067
  · exact chunk068
  · exact chunk069
  · exact chunk070
  · exact chunk071
  · exact chunk072
  · exact chunk073
  · exact chunk074
  · exact chunk075
  · exact chunk076
  · exact chunk077
  · exact chunk078
  · exact chunk079

private theorem chunk080 : chunkCheck (numericGroup05[0]!) = true := by decide +kernel
private theorem chunk081 : chunkCheck (numericGroup05[1]!) = true := by decide +kernel
private theorem chunk082 : chunkCheck (numericGroup05[2]!) = true := by decide +kernel
private theorem chunk083 : chunkCheck (numericGroup05[3]!) = true := by decide +kernel
private theorem chunk084 : chunkCheck (numericGroup05[4]!) = true := by decide +kernel
private theorem chunk085 : chunkCheck (numericGroup05[5]!) = true := by decide +kernel
private theorem chunk086 : chunkCheck (numericGroup05[6]!) = true := by decide +kernel
private theorem chunk087 : chunkCheck (numericGroup05[7]!) = true := by decide +kernel
private theorem chunk088 : chunkCheck (numericGroup05[8]!) = true := by decide +kernel
private theorem chunk089 : chunkCheck (numericGroup05[9]!) = true := by decide +kernel
private theorem chunk090 : chunkCheck (numericGroup05[10]!) = true := by decide +kernel
private theorem chunk091 : chunkCheck (numericGroup05[11]!) = true := by decide +kernel
private theorem chunk092 : chunkCheck (numericGroup05[12]!) = true := by decide +kernel
private theorem chunk093 : chunkCheck (numericGroup05[13]!) = true := by decide +kernel
private theorem chunk094 : chunkCheck (numericGroup05[14]!) = true := by decide +kernel
private theorem chunk095 : chunkCheck (numericGroup05[15]!) = true := by decide +kernel

private theorem checked05 : groupCheck numericGroup05 = true := by
  apply from_entries numericGroup05 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk080
  · exact chunk081
  · exact chunk082
  · exact chunk083
  · exact chunk084
  · exact chunk085
  · exact chunk086
  · exact chunk087
  · exact chunk088
  · exact chunk089
  · exact chunk090
  · exact chunk091
  · exact chunk092
  · exact chunk093
  · exact chunk094
  · exact chunk095

private theorem chunk096 : chunkCheck (numericGroup06[0]!) = true := by decide +kernel
private theorem chunk097 : chunkCheck (numericGroup06[1]!) = true := by decide +kernel
private theorem chunk098 : chunkCheck (numericGroup06[2]!) = true := by decide +kernel
private theorem chunk099 : chunkCheck (numericGroup06[3]!) = true := by decide +kernel
private theorem chunk100 : chunkCheck (numericGroup06[4]!) = true := by decide +kernel
private theorem chunk101 : chunkCheck (numericGroup06[5]!) = true := by decide +kernel
private theorem chunk102 : chunkCheck (numericGroup06[6]!) = true := by decide +kernel
private theorem chunk103 : chunkCheck (numericGroup06[7]!) = true := by decide +kernel
private theorem chunk104 : chunkCheck (numericGroup06[8]!) = true := by decide +kernel
private theorem chunk105 : chunkCheck (numericGroup06[9]!) = true := by decide +kernel
private theorem chunk106 : chunkCheck (numericGroup06[10]!) = true := by decide +kernel
private theorem chunk107 : chunkCheck (numericGroup06[11]!) = true := by decide +kernel
private theorem chunk108 : chunkCheck (numericGroup06[12]!) = true := by decide +kernel
private theorem chunk109 : chunkCheck (numericGroup06[13]!) = true := by decide +kernel
private theorem chunk110 : chunkCheck (numericGroup06[14]!) = true := by decide +kernel
private theorem chunk111 : chunkCheck (numericGroup06[15]!) = true := by decide +kernel

private theorem checked06 : groupCheck numericGroup06 = true := by
  apply from_entries numericGroup06 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk096
  · exact chunk097
  · exact chunk098
  · exact chunk099
  · exact chunk100
  · exact chunk101
  · exact chunk102
  · exact chunk103
  · exact chunk104
  · exact chunk105
  · exact chunk106
  · exact chunk107
  · exact chunk108
  · exact chunk109
  · exact chunk110
  · exact chunk111

private theorem chunk112 : chunkCheck (numericGroup07[0]!) = true := by decide +kernel
private theorem chunk113 : chunkCheck (numericGroup07[1]!) = true := by decide +kernel
private theorem chunk114 : chunkCheck (numericGroup07[2]!) = true := by decide +kernel
private theorem chunk115 : chunkCheck (numericGroup07[3]!) = true := by decide +kernel
private theorem chunk116 : chunkCheck (numericGroup07[4]!) = true := by decide +kernel
private theorem chunk117 : chunkCheck (numericGroup07[5]!) = true := by decide +kernel
private theorem chunk118 : chunkCheck (numericGroup07[6]!) = true := by decide +kernel
private theorem chunk119 : chunkCheck (numericGroup07[7]!) = true := by decide +kernel
private theorem chunk120 : chunkCheck (numericGroup07[8]!) = true := by decide +kernel
private theorem chunk121 : chunkCheck (numericGroup07[9]!) = true := by decide +kernel
private theorem chunk122 : chunkCheck (numericGroup07[10]!) = true := by decide +kernel
private theorem chunk123 : chunkCheck (numericGroup07[11]!) = true := by decide +kernel
private theorem chunk124 : chunkCheck (numericGroup07[12]!) = true := by decide +kernel
private theorem chunk125 : chunkCheck (numericGroup07[13]!) = true := by decide +kernel
private theorem chunk126 : chunkCheck (numericGroup07[14]!) = true := by decide +kernel
private theorem chunk127 : chunkCheck (numericGroup07[15]!) = true := by decide +kernel

private theorem checked07 : groupCheck numericGroup07 = true := by
  apply from_entries numericGroup07 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk112
  · exact chunk113
  · exact chunk114
  · exact chunk115
  · exact chunk116
  · exact chunk117
  · exact chunk118
  · exact chunk119
  · exact chunk120
  · exact chunk121
  · exact chunk122
  · exact chunk123
  · exact chunk124
  · exact chunk125
  · exact chunk126
  · exact chunk127

private theorem chunk128 : chunkCheck (numericGroup08[0]!) = true := by decide +kernel
private theorem chunk129 : chunkCheck (numericGroup08[1]!) = true := by decide +kernel
private theorem chunk130 : chunkCheck (numericGroup08[2]!) = true := by decide +kernel
private theorem chunk131 : chunkCheck (numericGroup08[3]!) = true := by decide +kernel
private theorem chunk132 : chunkCheck (numericGroup08[4]!) = true := by decide +kernel
private theorem chunk133 : chunkCheck (numericGroup08[5]!) = true := by decide +kernel
private theorem chunk134 : chunkCheck (numericGroup08[6]!) = true := by decide +kernel
private theorem chunk135 : chunkCheck (numericGroup08[7]!) = true := by decide +kernel
private theorem chunk136 : chunkCheck (numericGroup08[8]!) = true := by decide +kernel
private theorem chunk137 : chunkCheck (numericGroup08[9]!) = true := by decide +kernel
private theorem chunk138 : chunkCheck (numericGroup08[10]!) = true := by decide +kernel
private theorem chunk139 : chunkCheck (numericGroup08[11]!) = true := by decide +kernel
private theorem chunk140 : chunkCheck (numericGroup08[12]!) = true := by decide +kernel
private theorem chunk141 : chunkCheck (numericGroup08[13]!) = true := by decide +kernel
private theorem chunk142 : chunkCheck (numericGroup08[14]!) = true := by decide +kernel
private theorem chunk143 : chunkCheck (numericGroup08[15]!) = true := by decide +kernel

private theorem checked08 : groupCheck numericGroup08 = true := by
  apply from_entries numericGroup08 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk128
  · exact chunk129
  · exact chunk130
  · exact chunk131
  · exact chunk132
  · exact chunk133
  · exact chunk134
  · exact chunk135
  · exact chunk136
  · exact chunk137
  · exact chunk138
  · exact chunk139
  · exact chunk140
  · exact chunk141
  · exact chunk142
  · exact chunk143

private theorem chunk144 : chunkCheck (numericGroup09[0]!) = true := by decide +kernel
private theorem chunk145 : chunkCheck (numericGroup09[1]!) = true := by decide +kernel
private theorem chunk146 : chunkCheck (numericGroup09[2]!) = true := by decide +kernel
private theorem chunk147 : chunkCheck (numericGroup09[3]!) = true := by decide +kernel
private theorem chunk148 : chunkCheck (numericGroup09[4]!) = true := by decide +kernel
private theorem chunk149 : chunkCheck (numericGroup09[5]!) = true := by decide +kernel
private theorem chunk150 : chunkCheck (numericGroup09[6]!) = true := by decide +kernel
private theorem chunk151 : chunkCheck (numericGroup09[7]!) = true := by decide +kernel
private theorem chunk152 : chunkCheck (numericGroup09[8]!) = true := by decide +kernel
private theorem chunk153 : chunkCheck (numericGroup09[9]!) = true := by decide +kernel
private theorem chunk154 : chunkCheck (numericGroup09[10]!) = true := by decide +kernel
private theorem chunk155 : chunkCheck (numericGroup09[11]!) = true := by decide +kernel
private theorem chunk156 : chunkCheck (numericGroup09[12]!) = true := by decide +kernel
private theorem chunk157 : chunkCheck (numericGroup09[13]!) = true := by decide +kernel
private theorem chunk158 : chunkCheck (numericGroup09[14]!) = true := by decide +kernel
private theorem chunk159 : chunkCheck (numericGroup09[15]!) = true := by decide +kernel

private theorem checked09 : groupCheck numericGroup09 = true := by
  apply from_entries numericGroup09 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk144
  · exact chunk145
  · exact chunk146
  · exact chunk147
  · exact chunk148
  · exact chunk149
  · exact chunk150
  · exact chunk151
  · exact chunk152
  · exact chunk153
  · exact chunk154
  · exact chunk155
  · exact chunk156
  · exact chunk157
  · exact chunk158
  · exact chunk159

private theorem chunk160 : chunkCheck (numericGroup10[0]!) = true := by decide +kernel
private theorem chunk161 : chunkCheck (numericGroup10[1]!) = true := by decide +kernel
private theorem chunk162 : chunkCheck (numericGroup10[2]!) = true := by decide +kernel
private theorem chunk163 : chunkCheck (numericGroup10[3]!) = true := by decide +kernel
private theorem chunk164 : chunkCheck (numericGroup10[4]!) = true := by decide +kernel
private theorem chunk165 : chunkCheck (numericGroup10[5]!) = true := by decide +kernel
private theorem chunk166 : chunkCheck (numericGroup10[6]!) = true := by decide +kernel
private theorem chunk167 : chunkCheck (numericGroup10[7]!) = true := by decide +kernel
private theorem chunk168 : chunkCheck (numericGroup10[8]!) = true := by decide +kernel
private theorem chunk169 : chunkCheck (numericGroup10[9]!) = true := by decide +kernel
private theorem chunk170 : chunkCheck (numericGroup10[10]!) = true := by decide +kernel
private theorem chunk171 : chunkCheck (numericGroup10[11]!) = true := by decide +kernel
private theorem chunk172 : chunkCheck (numericGroup10[12]!) = true := by decide +kernel
private theorem chunk173 : chunkCheck (numericGroup10[13]!) = true := by decide +kernel
private theorem chunk174 : chunkCheck (numericGroup10[14]!) = true := by decide +kernel
private theorem chunk175 : chunkCheck (numericGroup10[15]!) = true := by decide +kernel

private theorem checked10 : groupCheck numericGroup10 = true := by
  apply from_entries numericGroup10 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk160
  · exact chunk161
  · exact chunk162
  · exact chunk163
  · exact chunk164
  · exact chunk165
  · exact chunk166
  · exact chunk167
  · exact chunk168
  · exact chunk169
  · exact chunk170
  · exact chunk171
  · exact chunk172
  · exact chunk173
  · exact chunk174
  · exact chunk175

private theorem chunk176 : chunkCheck (numericGroup11[0]!) = true := by decide +kernel
private theorem chunk177 : chunkCheck (numericGroup11[1]!) = true := by decide +kernel
private theorem chunk178 : chunkCheck (numericGroup11[2]!) = true := by decide +kernel
private theorem chunk179 : chunkCheck (numericGroup11[3]!) = true := by decide +kernel
private theorem chunk180 : chunkCheck (numericGroup11[4]!) = true := by decide +kernel
private theorem chunk181 : chunkCheck (numericGroup11[5]!) = true := by decide +kernel
private theorem chunk182 : chunkCheck (numericGroup11[6]!) = true := by decide +kernel
private theorem chunk183 : chunkCheck (numericGroup11[7]!) = true := by decide +kernel
private theorem chunk184 : chunkCheck (numericGroup11[8]!) = true := by decide +kernel
private theorem chunk185 : chunkCheck (numericGroup11[9]!) = true := by decide +kernel
private theorem chunk186 : chunkCheck (numericGroup11[10]!) = true := by decide +kernel
private theorem chunk187 : chunkCheck (numericGroup11[11]!) = true := by decide +kernel
private theorem chunk188 : chunkCheck (numericGroup11[12]!) = true := by decide +kernel
private theorem chunk189 : chunkCheck (numericGroup11[13]!) = true := by decide +kernel
private theorem chunk190 : chunkCheck (numericGroup11[14]!) = true := by decide +kernel
private theorem chunk191 : chunkCheck (numericGroup11[15]!) = true := by decide +kernel

private theorem checked11 : groupCheck numericGroup11 = true := by
  apply from_entries numericGroup11 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk176
  · exact chunk177
  · exact chunk178
  · exact chunk179
  · exact chunk180
  · exact chunk181
  · exact chunk182
  · exact chunk183
  · exact chunk184
  · exact chunk185
  · exact chunk186
  · exact chunk187
  · exact chunk188
  · exact chunk189
  · exact chunk190
  · exact chunk191

private theorem chunk192 : chunkCheck (numericGroup12[0]!) = true := by decide +kernel
private theorem chunk193 : chunkCheck (numericGroup12[1]!) = true := by decide +kernel
private theorem chunk194 : chunkCheck (numericGroup12[2]!) = true := by decide +kernel
private theorem chunk195 : chunkCheck (numericGroup12[3]!) = true := by decide +kernel
private theorem chunk196 : chunkCheck (numericGroup12[4]!) = true := by decide +kernel
private theorem chunk197 : chunkCheck (numericGroup12[5]!) = true := by decide +kernel
private theorem chunk198 : chunkCheck (numericGroup12[6]!) = true := by decide +kernel
private theorem chunk199 : chunkCheck (numericGroup12[7]!) = true := by decide +kernel
private theorem chunk200 : chunkCheck (numericGroup12[8]!) = true := by decide +kernel
private theorem chunk201 : chunkCheck (numericGroup12[9]!) = true := by decide +kernel
private theorem chunk202 : chunkCheck (numericGroup12[10]!) = true := by decide +kernel
private theorem chunk203 : chunkCheck (numericGroup12[11]!) = true := by decide +kernel
private theorem chunk204 : chunkCheck (numericGroup12[12]!) = true := by decide +kernel
private theorem chunk205 : chunkCheck (numericGroup12[13]!) = true := by decide +kernel
private theorem chunk206 : chunkCheck (numericGroup12[14]!) = true := by decide +kernel
private theorem chunk207 : chunkCheck (numericGroup12[15]!) = true := by decide +kernel

private theorem checked12 : groupCheck numericGroup12 = true := by
  apply from_entries numericGroup12 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk192
  · exact chunk193
  · exact chunk194
  · exact chunk195
  · exact chunk196
  · exact chunk197
  · exact chunk198
  · exact chunk199
  · exact chunk200
  · exact chunk201
  · exact chunk202
  · exact chunk203
  · exact chunk204
  · exact chunk205
  · exact chunk206
  · exact chunk207

private theorem chunk208 : chunkCheck (numericGroup13[0]!) = true := by decide +kernel
private theorem chunk209 : chunkCheck (numericGroup13[1]!) = true := by decide +kernel
private theorem chunk210 : chunkCheck (numericGroup13[2]!) = true := by decide +kernel
private theorem chunk211 : chunkCheck (numericGroup13[3]!) = true := by decide +kernel
private theorem chunk212 : chunkCheck (numericGroup13[4]!) = true := by decide +kernel
private theorem chunk213 : chunkCheck (numericGroup13[5]!) = true := by decide +kernel
private theorem chunk214 : chunkCheck (numericGroup13[6]!) = true := by decide +kernel
private theorem chunk215 : chunkCheck (numericGroup13[7]!) = true := by decide +kernel
private theorem chunk216 : chunkCheck (numericGroup13[8]!) = true := by decide +kernel
private theorem chunk217 : chunkCheck (numericGroup13[9]!) = true := by decide +kernel
private theorem chunk218 : chunkCheck (numericGroup13[10]!) = true := by decide +kernel
private theorem chunk219 : chunkCheck (numericGroup13[11]!) = true := by decide +kernel
private theorem chunk220 : chunkCheck (numericGroup13[12]!) = true := by decide +kernel
private theorem chunk221 : chunkCheck (numericGroup13[13]!) = true := by decide +kernel
private theorem chunk222 : chunkCheck (numericGroup13[14]!) = true := by decide +kernel
private theorem chunk223 : chunkCheck (numericGroup13[15]!) = true := by decide +kernel

private theorem checked13 : groupCheck numericGroup13 = true := by
  apply from_entries numericGroup13 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk208
  · exact chunk209
  · exact chunk210
  · exact chunk211
  · exact chunk212
  · exact chunk213
  · exact chunk214
  · exact chunk215
  · exact chunk216
  · exact chunk217
  · exact chunk218
  · exact chunk219
  · exact chunk220
  · exact chunk221
  · exact chunk222
  · exact chunk223

private theorem chunk224 : chunkCheck (numericGroup14[0]!) = true := by decide +kernel
private theorem chunk225 : chunkCheck (numericGroup14[1]!) = true := by decide +kernel
private theorem chunk226 : chunkCheck (numericGroup14[2]!) = true := by decide +kernel
private theorem chunk227 : chunkCheck (numericGroup14[3]!) = true := by decide +kernel
private theorem chunk228 : chunkCheck (numericGroup14[4]!) = true := by decide +kernel
private theorem chunk229 : chunkCheck (numericGroup14[5]!) = true := by decide +kernel
private theorem chunk230 : chunkCheck (numericGroup14[6]!) = true := by decide +kernel
private theorem chunk231 : chunkCheck (numericGroup14[7]!) = true := by decide +kernel
private theorem chunk232 : chunkCheck (numericGroup14[8]!) = true := by decide +kernel
private theorem chunk233 : chunkCheck (numericGroup14[9]!) = true := by decide +kernel
private theorem chunk234 : chunkCheck (numericGroup14[10]!) = true := by decide +kernel
private theorem chunk235 : chunkCheck (numericGroup14[11]!) = true := by decide +kernel
private theorem chunk236 : chunkCheck (numericGroup14[12]!) = true := by decide +kernel
private theorem chunk237 : chunkCheck (numericGroup14[13]!) = true := by decide +kernel
private theorem chunk238 : chunkCheck (numericGroup14[14]!) = true := by decide +kernel
private theorem chunk239 : chunkCheck (numericGroup14[15]!) = true := by decide +kernel

private theorem checked14 : groupCheck numericGroup14 = true := by
  apply from_entries numericGroup14 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk224
  · exact chunk225
  · exact chunk226
  · exact chunk227
  · exact chunk228
  · exact chunk229
  · exact chunk230
  · exact chunk231
  · exact chunk232
  · exact chunk233
  · exact chunk234
  · exact chunk235
  · exact chunk236
  · exact chunk237
  · exact chunk238
  · exact chunk239

private theorem chunk240 : chunkCheck (numericGroup15[0]!) = true := by decide +kernel
private theorem chunk241 : chunkCheck (numericGroup15[1]!) = true := by decide +kernel
private theorem chunk242 : chunkCheck (numericGroup15[2]!) = true := by decide +kernel
private theorem chunk243 : chunkCheck (numericGroup15[3]!) = true := by decide +kernel
private theorem chunk244 : chunkCheck (numericGroup15[4]!) = true := by decide +kernel
private theorem chunk245 : chunkCheck (numericGroup15[5]!) = true := by decide +kernel
private theorem chunk246 : chunkCheck (numericGroup15[6]!) = true := by decide +kernel
private theorem chunk247 : chunkCheck (numericGroup15[7]!) = true := by decide +kernel
private theorem chunk248 : chunkCheck (numericGroup15[8]!) = true := by decide +kernel
private theorem chunk249 : chunkCheck (numericGroup15[9]!) = true := by decide +kernel
private theorem chunk250 : chunkCheck (numericGroup15[10]!) = true := by decide +kernel
private theorem chunk251 : chunkCheck (numericGroup15[11]!) = true := by decide +kernel
private theorem chunk252 : chunkCheck (numericGroup15[12]!) = true := by decide +kernel
private theorem chunk253 : chunkCheck (numericGroup15[13]!) = true := by decide +kernel
private theorem chunk254 : chunkCheck (numericGroup15[14]!) = true := by decide +kernel
private theorem chunk255 : chunkCheck (numericGroup15[15]!) = true := by decide +kernel

private theorem checked15 : groupCheck numericGroup15 = true := by
  apply from_entries numericGroup15 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk240
  · exact chunk241
  · exact chunk242
  · exact chunk243
  · exact chunk244
  · exact chunk245
  · exact chunk246
  · exact chunk247
  · exact chunk248
  · exact chunk249
  · exact chunk250
  · exact chunk251
  · exact chunk252
  · exact chunk253
  · exact chunk254
  · exact chunk255

private theorem chunk256 : chunkCheck (numericGroup16[0]!) = true := by decide +kernel
private theorem chunk257 : chunkCheck (numericGroup16[1]!) = true := by decide +kernel
private theorem chunk258 : chunkCheck (numericGroup16[2]!) = true := by decide +kernel
private theorem chunk259 : chunkCheck (numericGroup16[3]!) = true := by decide +kernel
private theorem chunk260 : chunkCheck (numericGroup16[4]!) = true := by decide +kernel
private theorem chunk261 : chunkCheck (numericGroup16[5]!) = true := by decide +kernel
private theorem chunk262 : chunkCheck (numericGroup16[6]!) = true := by decide +kernel
private theorem chunk263 : chunkCheck (numericGroup16[7]!) = true := by decide +kernel
private theorem chunk264 : chunkCheck (numericGroup16[8]!) = true := by decide +kernel
private theorem chunk265 : chunkCheck (numericGroup16[9]!) = true := by decide +kernel
private theorem chunk266 : chunkCheck (numericGroup16[10]!) = true := by decide +kernel
private theorem chunk267 : chunkCheck (numericGroup16[11]!) = true := by decide +kernel
private theorem chunk268 : chunkCheck (numericGroup16[12]!) = true := by decide +kernel
private theorem chunk269 : chunkCheck (numericGroup16[13]!) = true := by decide +kernel
private theorem chunk270 : chunkCheck (numericGroup16[14]!) = true := by decide +kernel
private theorem chunk271 : chunkCheck (numericGroup16[15]!) = true := by decide +kernel

private theorem checked16 : groupCheck numericGroup16 = true := by
  apply from_entries numericGroup16 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk256
  · exact chunk257
  · exact chunk258
  · exact chunk259
  · exact chunk260
  · exact chunk261
  · exact chunk262
  · exact chunk263
  · exact chunk264
  · exact chunk265
  · exact chunk266
  · exact chunk267
  · exact chunk268
  · exact chunk269
  · exact chunk270
  · exact chunk271

private theorem chunk272 : chunkCheck (numericGroup17[0]!) = true := by decide +kernel
private theorem chunk273 : chunkCheck (numericGroup17[1]!) = true := by decide +kernel
private theorem chunk274 : chunkCheck (numericGroup17[2]!) = true := by decide +kernel
private theorem chunk275 : chunkCheck (numericGroup17[3]!) = true := by decide +kernel
private theorem chunk276 : chunkCheck (numericGroup17[4]!) = true := by decide +kernel
private theorem chunk277 : chunkCheck (numericGroup17[5]!) = true := by decide +kernel
private theorem chunk278 : chunkCheck (numericGroup17[6]!) = true := by decide +kernel
private theorem chunk279 : chunkCheck (numericGroup17[7]!) = true := by decide +kernel
private theorem chunk280 : chunkCheck (numericGroup17[8]!) = true := by decide +kernel
private theorem chunk281 : chunkCheck (numericGroup17[9]!) = true := by decide +kernel
private theorem chunk282 : chunkCheck (numericGroup17[10]!) = true := by decide +kernel
private theorem chunk283 : chunkCheck (numericGroup17[11]!) = true := by decide +kernel
private theorem chunk284 : chunkCheck (numericGroup17[12]!) = true := by decide +kernel
private theorem chunk285 : chunkCheck (numericGroup17[13]!) = true := by decide +kernel
private theorem chunk286 : chunkCheck (numericGroup17[14]!) = true := by decide +kernel
private theorem chunk287 : chunkCheck (numericGroup17[15]!) = true := by decide +kernel

private theorem checked17 : groupCheck numericGroup17 = true := by
  apply from_entries numericGroup17 16 (by rfl)
  intro i
  fin_cases i
  · exact chunk272
  · exact chunk273
  · exact chunk274
  · exact chunk275
  · exact chunk276
  · exact chunk277
  · exact chunk278
  · exact chunk279
  · exact chunk280
  · exact chunk281
  · exact chunk282
  · exact chunk283
  · exact chunk284
  · exact chunk285
  · exact chunk286
  · exact chunk287

private theorem chunk288 : chunkCheck (numericGroup18[0]!) = true := by decide +kernel
private theorem chunk289 : chunkCheck (numericGroup18[1]!) = true := by decide +kernel
private theorem chunk290 : chunkCheck (numericGroup18[2]!) = true := by decide +kernel
private theorem chunk291 : chunkCheck (numericGroup18[3]!) = true := by decide +kernel
private theorem chunk292 : chunkCheck (numericGroup18[4]!) = true := by decide +kernel
private theorem chunk293 : chunkCheck (numericGroup18[5]!) = true := by decide +kernel
private theorem chunk294 : chunkCheck (numericGroup18[6]!) = true := by decide +kernel

private theorem checked18 : groupCheck numericGroup18 = true := by
  apply from_entries numericGroup18 7 (by rfl)
  intro i
  fin_cases i
  · exact chunk288
  · exact chunk289
  · exact chunk290
  · exact chunk291
  · exact chunk292
  · exact chunk293
  · exact chunk294

private theorem certified : paperRequests.all allows=true := by
  have allGroups : verifiedPackedGroups.all groupCheck=true := by
    change [numericGroup00,numericGroup01,numericGroup02,numericGroup03,numericGroup04,numericGroup05,
      numericGroup06,numericGroup07,numericGroup08,numericGroup09,numericGroup10,numericGroup11,
      numericGroup12,numericGroup13,numericGroup14,numericGroup15,numericGroup16,numericGroup17,
      numericGroup18].all groupCheck=true
    simp only [List.all_cons,List.all_nil,checked00,checked01,checked02,checked03,
      checked04,checked05,checked06,checked07,checked08,checked09,checked10,checked11,checked12,
      checked13,checked14,checked15,checked16,checked17,checked18,Bool.true_and]
  have init : initialRequests.all allows=true := by decide +kernel
  apply List.all_eq_true.mpr
  intro r hr
  rw [original_numeric_rows] at hr
  rcases List.mem_append.mp hr with h | h
  · exact List.all_eq_true.mp init r h
  · obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,hc⟩ := List.mem_flatten.mp hc
    have valid : (g.flatMap rowsOf).all allows=true := by
      rw [List.all_flatMap];exact List.all_eq_true.mp allGroups g hg
    exact List.all_eq_true.mp valid r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)

private theorem base_mod {a d t n : ℕ} (div : n∣d) : (a+d*t)%n=a%n := by
  obtain ⟨k,rfl⟩:=div
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- All sources over the weaker residue modulo 2^16 times 3^10
belong to the two stated paper rows. -/
theorem incident_residue {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (eq : parent r v ≡ 1295908858 [MOD 3869835264]) :
    r=zeroRay ∨ r=row := by
  let g:=r.parentStride.gcd supportStride
  have h : r=zeroRay ∨ r=row ∨ r.parentBase%g≠supportBase%g :=
    of_decide_eq_true (List.all_eq_true.mp certified r mem)
  have rem:=eq.of_dvd (Nat.gcd_dvd_right r.parentStride supportStride)
  change (r.parentBase+r.parentStride*v)%g=supportBase%g at rem
  rw [base_mod (Nat.gcd_dvd_left ..)] at rem
  rcases h with a|b|bad
  · exact .inl a
  · exact .inr b
  · exact (bad rem).elim

/-- Only two paper rows can even request a middle parent. -/
theorem incident {r : RequestRay} {t v : ℕ} (mem : r∈paperRequests) (eq : parent r v=base+stride*t) :
    r=zeroRay ∨ r=row := by
  apply incident_residue mem
  rw [eq]
  change (base+stride*t)%supportStride=supportBase%supportStride
  rw [base_mod (by decide +kernel : supportStride∣stride)]
  decide +kernel

/-- The two divisibilities of the centered mass specify the input on
one literal arithmetic progression. -/
theorem terminal_coordinates {X : ℕ} (binary : 2^52∣centered X) (ternary : 3^10∣centered X) :
    ∃ t, X=110680403424668090362+265933054396600418304*t := by
  have multiple:=(by decide +kernel : (2^52).Coprime (3^10)).mul_dvd_of_dvd_of_dvd binary ternary
  rw [show (2^52:ℕ)*3^10=terminalStride by decide +kernel] at multiple
  have zero : centered X ≡ 0 [MOD terminalStride] := Nat.modEq_zero_iff_dvd.mpr multiple
  have pair:=zero.trans (by decide +kernel : 0 ≡ centered terminalBase [MOD terminalStride])
  change 7551629537*X+1747985061190 ≡ 7551629537*terminalBase+1747985061190 [MOD terminalStride] at pair
  have residue:=Nat.ModEq.cancel_left_of_coprime (by decide +kernel : terminalStride.Coprime 7551629537)
    (Nat.ModEq.add_right_cancel' 1747985061190 pair)
  change X%terminalStride=terminalBase%terminalStride at residue
  have rem : X%terminalStride=terminalBase := residue.trans (by decide +kernel)
  have repr:=Nat.mod_add_div X terminalStride
  rw [rem] at repr
  exact ⟨X/terminalStride,repr.symm⟩

private theorem forced_drop {x a k : ℕ} (ph : x%2^k=a) (small : T^[k] a < a)
    (gain : shortcutSlope k a ≤ 2^k) (pos : 0 < T^[k] a) (room : k ≤ x.size) :
    drops x x.size x=true := by
  have form:=Nat.mod_add_div x (2^k)
  rw [ph] at form
  have path:=shortcutIterate_add_pow k a (x/2^k)
  rw [form] at path
  have bound:=Nat.mul_le_mul_right (x/2^k) gain
  apply (OneFamilySparseNeverDrops.drops_iff ..).mpr
  exact ⟨k,room,by omega,by omega⟩

/-- Both paper sources on the terminal progression drop inside their
original inclusive observation windows. -/
theorem terminal_progression (t : ℕ) : ¬S (terminalBase+terminalStride*t) := by
  intro yes
  obtain ⟨r,mem,v,_,addr,_,survive⟩:=TriplingOneFamilySparseRequests.sparse_iff.mp yes
  have residue : parent r v ≡ supportBase [MOD supportStride] := by
    rw [addr]
    change (terminalBase+terminalStride*t)%supportStride=supportBase%supportStride
    rw [base_mod (by decide +kernel : supportStride∣terminalStride)]
    decide +kernel
  rcases incident_residue mem residue with rfl|rfl
  · change 154+144*v=110680403424668090362+265933054396600418304*t at addr
    let x:=source zeroRay v
    have lin : x=442721613698672361447+1063732217586401673216*t := by
      change 615+576*v=_;omega
    have eq:=forced_drop (x:=x) (k:=10) (a:=999) (by rw [lin];omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.lt_size.mpr (by rw [lin];omega))
    change drops x x.size x=false at survive
    simp [survive] at eq
  · change 32837626+26873856*v=110680403424668090362+265933054396600418304*t at addr
    let x:=source row v
    have lin : x=2049637100456816487+4924686192529637376*t := by
      change 608103+497664*v=_;omega
    have eq:=forced_drop (x:=x) (k:=51) (a:=499270003240807) (by rw [lin];omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.lt_size.mpr (by rw [lin];omega))
    change drops x x.size x=false at survive
    simp [survive] at eq

/-- Fifty-two binary factors and ten ternary factors in the centered
mass rule out membership in the complete original sparse table. -/
theorem terminal_nonsparse {X : ℕ} (binary : 2^52∣centered X) (ternary : 3^10∣centered X) :
    ¬S X := by
  obtain ⟨t,rfl⟩:=terminal_coordinates binary ternary
  exact terminal_progression t

/-- The same obstruction stated in the exact grades returned by the
ordinary chain certificates. -/
theorem terminal_of_valuations {X : ℕ} (binary : 52≤(centered X).factorization 2)
    (ternary : 10≤OriginalSignedWallIteration.grade X) : ¬S X := by
  have pos : centered X≠0 := by unfold centered;omega
  exact terminal_nonsparse ((Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr binary)
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization pos |>.mpr ternary)

/-- Every incident row fails in the original inclusive window. -/
theorem stationary (t : ℕ) : ¬S (base+stride*t) := by
  have sub : base+stride*t=terminalBase+terminalStride*(4323920+4782969*t) := by
    dsimp only [base,stride,terminalBase,terminalStride];ring
  rw [sub]
  exact terminal_progression _

/-- Any middle parent of consecutive crossed affine reductions is
nonsparse when the first parent has fourteen available binary digits. -/
theorem middle {C D E : ℕ} (deep : 2^14∣C+6)
    (enter : 3^24*D+3397252502854=2^38*(C+6))
    (leave : 3^24*E+3397252502854=2^38*(D+6)) : ¬S D := by
  obtain ⟨t,rfl⟩:=coordinates deep enter leave
  exact stationary t

#print axioms middle
#print axioms terminal_nonsparse
end CollatzConjecture.OriginalSignedWallStationaryDomain
