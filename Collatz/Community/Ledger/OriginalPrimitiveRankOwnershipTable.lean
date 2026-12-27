import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! # Unique paper request row on the primitive and wide congruence classes

The full packed request table has 18,822 rows. For every row other than
row zero, its parent base disagrees with each of the four specified
residues modulo the gcd of the paper stride and the corresponding modulus.
The certificate therefore applies to every parameter of every incident
row, independently of the source survival window.
-/
namespace CollatzConjecture.OriginalPrimitiveRankOwnership

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus

abbrev modulus : ℕ := 573308928
abbrev zeroRay : RequestRay := ⟨615,576,154,144⟩

def Class (B : ℕ) : Prop := B ≡ 55659178 [MOD modulus] ∨
  B ≡ 529485850 [MOD modulus] ∨ B ≡ 63819802 [MOD modulus]

def Wide (B : ℕ) : Prop := B ≡ 4753450 [MOD 26873856]

def Supported (B : ℕ) : Prop := Class B ∨ Wide B

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private def allows (r : RequestRay) :=
  let g := r.parentStride.gcd modulus
  let b := r.parentBase % g
  let w := r.parentStride.gcd 26873856
  decide (r=zeroRay ∨ b≠55659178%g ∧ b≠529485850%g ∧ b≠63819802%g ∧ r.parentBase%w≠4753450%w)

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

/-- Every paper row incident on any of the four progressions is row zero. -/
theorem incident_supported {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (phase : Supported (parent r v)) : r=zeroRay := by
  let g:=r.parentStride.gcd modulus
  let w:=r.parentStride.gcd 26873856
  have allowed : r=zeroRay ∨ r.parentBase%g≠55659178%g ∧
      r.parentBase%g≠529485850%g ∧ r.parentBase%g≠63819802%g ∧ r.parentBase%w≠4753450%w :=
    of_decide_eq_true (List.all_eq_true.mp certified r mem)
  have coordinate {a N : ℕ} (near : parent r v ≡ a [MOD N]) :
      r.parentBase%(r.parentStride.gcd N)=a%(r.parentStride.gcd N) := by
    have reduced:=near.of_dvd (Nat.gcd_dvd_right r.parentStride N)
    change (r.parentBase+r.parentStride*v)%(r.parentStride.gcd N)=a%(r.parentStride.gcd N) at reduced
    rwa [base_mod (Nat.gcd_dvd_left ..)] at reduced
  rcases allowed with owned|⟨left,middle,right,wide⟩
  · exact owned
  rcases phase with (x|x|x)|x
  · exact (left (coordinate x)).elim
  · exact (middle (coordinate x)).elim
  · exact (right (coordinate x)).elim
  · exact (wide (coordinate x)).elim

theorem incident_only_zero {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (phase : Class (parent r v)) : r=zeroRay := incident_supported mem (Or.inl phase)

theorem wide_incident_only_zero {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (phase : Wide (parent r v)) : r=zeroRay := incident_supported mem (Or.inr phase)

/-- The source of any incident row has the displayed value even before
checking its finite survival window. -/
theorem source_of_supported {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (phase : Supported (parent r v)) : source r v=4*parent r v-1 := by
  obtain rfl:=incident_supported mem phase
  change 615+576*v=4*(154+144*v)-1
  omega

theorem source_of_parent {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (phase : Class (parent r v)) : source r v=4*parent r v-1 := source_of_supported mem (Or.inl phase)

#print axioms incident_supported
#print axioms source_of_parent
end CollatzConjecture.OriginalPrimitiveRankOwnership
