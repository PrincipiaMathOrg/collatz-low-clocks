import Collatz.Community.Ledger.RegistryHistogramComposition

namespace CollatzConjecture.SuffixSafeWallet.BandGateCorridor
open TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def firstRay : RequestRay := ⟨615,576,154,144⟩
def secondRay : RequestRay := ⟨882687,497664,2353834,1327104⟩
def common (r : RequestRay) := r.parentStride.gcd 429981696

/-- Only these two rows can produce a price in the specified residue class. -/
def eligible (r : RequestRay) : Bool :=
  decide (r.parentBase % common r = 133737130 % common r → r=firstRay ∨ r=secondRay)

private def checked (i : ℕ) := (rowsAt i).all eligible
private theorem row000 : checked 0=true := by decide +kernel
private theorem row001 : checked 1=true := by decide +kernel
private theorem row002 : checked 2=true := by decide +kernel
private theorem row003 : checked 3=true := by decide +kernel
private theorem row004 : checked 4=true := by decide +kernel
private theorem row005 : checked 5=true := by decide +kernel
private theorem row006 : checked 6=true := by decide +kernel
private theorem row007 : checked 7=true := by decide +kernel
private theorem row008 : checked 8=true := by decide +kernel
private theorem row009 : checked 9=true := by decide +kernel
private theorem row010 : checked 10=true := by decide +kernel
private theorem row011 : checked 11=true := by decide +kernel
private theorem row012 : checked 12=true := by decide +kernel
private theorem row013 : checked 13=true := by decide +kernel
private theorem row014 : checked 14=true := by decide +kernel
private theorem row015 : checked 15=true := by decide +kernel
private theorem row016 : checked 16=true := by decide +kernel
private theorem row017 : checked 17=true := by decide +kernel
private theorem row018 : checked 18=true := by decide +kernel
private theorem row019 : checked 19=true := by decide +kernel
private theorem row020 : checked 20=true := by decide +kernel
private theorem row021 : checked 21=true := by decide +kernel
private theorem row022 : checked 22=true := by decide +kernel
private theorem row023 : checked 23=true := by decide +kernel
private theorem row024 : checked 24=true := by decide +kernel
private theorem row025 : checked 25=true := by decide +kernel
private theorem row026 : checked 26=true := by decide +kernel
private theorem row027 : checked 27=true := by decide +kernel
private theorem row028 : checked 28=true := by decide +kernel
private theorem row029 : checked 29=true := by decide +kernel
private theorem row030 : checked 30=true := by decide +kernel
private theorem row031 : checked 31=true := by decide +kernel
private theorem row032 : checked 32=true := by decide +kernel
private theorem row033 : checked 33=true := by decide +kernel
private theorem row034 : checked 34=true := by decide +kernel
private theorem row035 : checked 35=true := by decide +kernel
private theorem row036 : checked 36=true := by decide +kernel
private theorem row037 : checked 37=true := by decide +kernel
private theorem row038 : checked 38=true := by decide +kernel
private theorem row039 : checked 39=true := by decide +kernel
private theorem row040 : checked 40=true := by decide +kernel
private theorem row041 : checked 41=true := by decide +kernel
private theorem row042 : checked 42=true := by decide +kernel
private theorem row043 : checked 43=true := by decide +kernel
private theorem row044 : checked 44=true := by decide +kernel
private theorem row045 : checked 45=true := by decide +kernel
private theorem row046 : checked 46=true := by decide +kernel
private theorem row047 : checked 47=true := by decide +kernel
private theorem row048 : checked 48=true := by decide +kernel
private theorem row049 : checked 49=true := by decide +kernel
private theorem row050 : checked 50=true := by decide +kernel
private theorem row051 : checked 51=true := by decide +kernel
private theorem row052 : checked 52=true := by decide +kernel
private theorem row053 : checked 53=true := by decide +kernel
private theorem row054 : checked 54=true := by decide +kernel
private theorem row055 : checked 55=true := by decide +kernel
private theorem row056 : checked 56=true := by decide +kernel
private theorem row057 : checked 57=true := by decide +kernel
private theorem row058 : checked 58=true := by decide +kernel
private theorem row059 : checked 59=true := by decide +kernel
private theorem row060 : checked 60=true := by decide +kernel
private theorem row061 : checked 61=true := by decide +kernel
private theorem row062 : checked 62=true := by decide +kernel
private theorem row063 : checked 63=true := by decide +kernel
private theorem row064 : checked 64=true := by decide +kernel
private theorem row065 : checked 65=true := by decide +kernel
private theorem row066 : checked 66=true := by decide +kernel
private theorem row067 : checked 67=true := by decide +kernel
private theorem row068 : checked 68=true := by decide +kernel
private theorem row069 : checked 69=true := by decide +kernel
private theorem row070 : checked 70=true := by decide +kernel
private theorem row071 : checked 71=true := by decide +kernel
private theorem row072 : checked 72=true := by decide +kernel
private theorem row073 : checked 73=true := by decide +kernel
private theorem row074 : checked 74=true := by decide +kernel
private theorem row075 : checked 75=true := by decide +kernel
private theorem row076 : checked 76=true := by decide +kernel
private theorem row077 : checked 77=true := by decide +kernel
private theorem row078 : checked 78=true := by decide +kernel
private theorem row079 : checked 79=true := by decide +kernel
private theorem row080 : checked 80=true := by decide +kernel
private theorem row081 : checked 81=true := by decide +kernel
private theorem row082 : checked 82=true := by decide +kernel
private theorem row083 : checked 83=true := by decide +kernel
private theorem row084 : checked 84=true := by decide +kernel
private theorem row085 : checked 85=true := by decide +kernel
private theorem row086 : checked 86=true := by decide +kernel
private theorem row087 : checked 87=true := by decide +kernel
private theorem row088 : checked 88=true := by decide +kernel
private theorem row089 : checked 89=true := by decide +kernel
private theorem row090 : checked 90=true := by decide +kernel
private theorem row091 : checked 91=true := by decide +kernel
private theorem row092 : checked 92=true := by decide +kernel
private theorem row093 : checked 93=true := by decide +kernel
private theorem row094 : checked 94=true := by decide +kernel
private theorem row095 : checked 95=true := by decide +kernel
private theorem row096 : checked 96=true := by decide +kernel
private theorem row097 : checked 97=true := by decide +kernel
private theorem row098 : checked 98=true := by decide +kernel
private theorem row099 : checked 99=true := by decide +kernel
private theorem row100 : checked 100=true := by decide +kernel
private theorem row101 : checked 101=true := by decide +kernel
private theorem row102 : checked 102=true := by decide +kernel
private theorem row103 : checked 103=true := by decide +kernel
private theorem row104 : checked 104=true := by decide +kernel
private theorem row105 : checked 105=true := by decide +kernel
private theorem row106 : checked 106=true := by decide +kernel
private theorem row107 : checked 107=true := by decide +kernel
private theorem row108 : checked 108=true := by decide +kernel
private theorem row109 : checked 109=true := by decide +kernel
private theorem row110 : checked 110=true := by decide +kernel
private theorem row111 : checked 111=true := by decide +kernel
private theorem row112 : checked 112=true := by decide +kernel
private theorem row113 : checked 113=true := by decide +kernel
private theorem row114 : checked 114=true := by decide +kernel
private theorem row115 : checked 115=true := by decide +kernel
private theorem row116 : checked 116=true := by decide +kernel
private theorem row117 : checked 117=true := by decide +kernel
private theorem row118 : checked 118=true := by decide +kernel
private theorem row119 : checked 119=true := by decide +kernel
private theorem row120 : checked 120=true := by decide +kernel
private theorem row121 : checked 121=true := by decide +kernel
private theorem row122 : checked 122=true := by decide +kernel
private theorem row123 : checked 123=true := by decide +kernel
private theorem row124 : checked 124=true := by decide +kernel
private theorem row125 : checked 125=true := by decide +kernel
private theorem row126 : checked 126=true := by decide +kernel
private theorem row127 : checked 127=true := by decide +kernel
private theorem row128 : checked 128=true := by decide +kernel
private theorem row129 : checked 129=true := by decide +kernel
private theorem row130 : checked 130=true := by decide +kernel
private theorem row131 : checked 131=true := by decide +kernel
private theorem row132 : checked 132=true := by decide +kernel
private theorem row133 : checked 133=true := by decide +kernel
private theorem row134 : checked 134=true := by decide +kernel
private theorem row135 : checked 135=true := by decide +kernel
private theorem row136 : checked 136=true := by decide +kernel
private theorem row137 : checked 137=true := by decide +kernel
private theorem row138 : checked 138=true := by decide +kernel
private theorem row139 : checked 139=true := by decide +kernel
private theorem row140 : checked 140=true := by decide +kernel
private theorem row141 : checked 141=true := by decide +kernel
private theorem row142 : checked 142=true := by decide +kernel
private theorem row143 : checked 143=true := by decide +kernel
private theorem row144 : checked 144=true := by decide +kernel
private theorem row145 : checked 145=true := by decide +kernel
private theorem row146 : checked 146=true := by decide +kernel
private theorem row147 : checked 147=true := by decide +kernel
private theorem row148 : checked 148=true := by decide +kernel
private theorem row149 : checked 149=true := by decide +kernel
private theorem row150 : checked 150=true := by decide +kernel
private theorem row151 : checked 151=true := by decide +kernel
private theorem row152 : checked 152=true := by decide +kernel
private theorem row153 : checked 153=true := by decide +kernel
private theorem row154 : checked 154=true := by decide +kernel
private theorem row155 : checked 155=true := by decide +kernel
private theorem row156 : checked 156=true := by decide +kernel
private theorem row157 : checked 157=true := by decide +kernel
private theorem row158 : checked 158=true := by decide +kernel
private theorem row159 : checked 159=true := by decide +kernel
private theorem row160 : checked 160=true := by decide +kernel
private theorem row161 : checked 161=true := by decide +kernel
private theorem row162 : checked 162=true := by decide +kernel
private theorem row163 : checked 163=true := by decide +kernel
private theorem row164 : checked 164=true := by decide +kernel
private theorem row165 : checked 165=true := by decide +kernel
private theorem row166 : checked 166=true := by decide +kernel
private theorem row167 : checked 167=true := by decide +kernel
private theorem row168 : checked 168=true := by decide +kernel
private theorem row169 : checked 169=true := by decide +kernel
private theorem row170 : checked 170=true := by decide +kernel
private theorem row171 : checked 171=true := by decide +kernel
private theorem row172 : checked 172=true := by decide +kernel
private theorem row173 : checked 173=true := by decide +kernel
private theorem row174 : checked 174=true := by decide +kernel
private theorem row175 : checked 175=true := by decide +kernel
private theorem row176 : checked 176=true := by decide +kernel
private theorem row177 : checked 177=true := by decide +kernel
private theorem row178 : checked 178=true := by decide +kernel
private theorem row179 : checked 179=true := by decide +kernel
private theorem row180 : checked 180=true := by decide +kernel
private theorem row181 : checked 181=true := by decide +kernel
private theorem row182 : checked 182=true := by decide +kernel
private theorem row183 : checked 183=true := by decide +kernel
private theorem row184 : checked 184=true := by decide +kernel
private theorem row185 : checked 185=true := by decide +kernel
private theorem row186 : checked 186=true := by decide +kernel
private theorem row187 : checked 187=true := by decide +kernel
private theorem row188 : checked 188=true := by decide +kernel
private theorem row189 : checked 189=true := by decide +kernel
private theorem row190 : checked 190=true := by decide +kernel
private theorem row191 : checked 191=true := by decide +kernel
private theorem row192 : checked 192=true := by decide +kernel
private theorem row193 : checked 193=true := by decide +kernel
private theorem row194 : checked 194=true := by decide +kernel
private theorem row195 : checked 195=true := by decide +kernel
private theorem row196 : checked 196=true := by decide +kernel
private theorem row197 : checked 197=true := by decide +kernel
private theorem row198 : checked 198=true := by decide +kernel
private theorem row199 : checked 199=true := by decide +kernel
private theorem row200 : checked 200=true := by decide +kernel
private theorem row201 : checked 201=true := by decide +kernel
private theorem row202 : checked 202=true := by decide +kernel
private theorem row203 : checked 203=true := by decide +kernel
private theorem row204 : checked 204=true := by decide +kernel
private theorem row205 : checked 205=true := by decide +kernel
private theorem row206 : checked 206=true := by decide +kernel
private theorem row207 : checked 207=true := by decide +kernel
private theorem row208 : checked 208=true := by decide +kernel
private theorem row209 : checked 209=true := by decide +kernel
private theorem row210 : checked 210=true := by decide +kernel
private theorem row211 : checked 211=true := by decide +kernel
private theorem row212 : checked 212=true := by decide +kernel
private theorem row213 : checked 213=true := by decide +kernel
private theorem row214 : checked 214=true := by decide +kernel
private theorem row215 : checked 215=true := by decide +kernel
private theorem row216 : checked 216=true := by decide +kernel
private theorem row217 : checked 217=true := by decide +kernel
private theorem row218 : checked 218=true := by decide +kernel
private theorem row219 : checked 219=true := by decide +kernel
private theorem row220 : checked 220=true := by decide +kernel
private theorem row221 : checked 221=true := by decide +kernel
private theorem row222 : checked 222=true := by decide +kernel
private theorem row223 : checked 223=true := by decide +kernel
private theorem row224 : checked 224=true := by decide +kernel
private theorem row225 : checked 225=true := by decide +kernel
private theorem row226 : checked 226=true := by decide +kernel
private theorem row227 : checked 227=true := by decide +kernel
private theorem row228 : checked 228=true := by decide +kernel
private theorem row229 : checked 229=true := by decide +kernel
private theorem row230 : checked 230=true := by decide +kernel
private theorem row231 : checked 231=true := by decide +kernel
private theorem row232 : checked 232=true := by decide +kernel
private theorem row233 : checked 233=true := by decide +kernel
private theorem row234 : checked 234=true := by decide +kernel
private theorem row235 : checked 235=true := by decide +kernel
private theorem row236 : checked 236=true := by decide +kernel
private theorem row237 : checked 237=true := by decide +kernel
private theorem row238 : checked 238=true := by decide +kernel
private theorem row239 : checked 239=true := by decide +kernel
private theorem row240 : checked 240=true := by decide +kernel
private theorem row241 : checked 241=true := by decide +kernel
private theorem row242 : checked 242=true := by decide +kernel
private theorem row243 : checked 243=true := by decide +kernel
private theorem row244 : checked 244=true := by decide +kernel
private theorem row245 : checked 245=true := by decide +kernel
private theorem row246 : checked 246=true := by decide +kernel
private theorem row247 : checked 247=true := by decide +kernel
private theorem row248 : checked 248=true := by decide +kernel
private theorem row249 : checked 249=true := by decide +kernel
private theorem row250 : checked 250=true := by decide +kernel
private theorem row251 : checked 251=true := by decide +kernel
private theorem row252 : checked 252=true := by decide +kernel
private theorem row253 : checked 253=true := by decide +kernel
private theorem row254 : checked 254=true := by decide +kernel
private theorem row255 : checked 255=true := by decide +kernel
private theorem row256 : checked 256=true := by decide +kernel
private theorem row257 : checked 257=true := by decide +kernel
private theorem row258 : checked 258=true := by decide +kernel
private theorem row259 : checked 259=true := by decide +kernel
private theorem row260 : checked 260=true := by decide +kernel
private theorem row261 : checked 261=true := by decide +kernel
private theorem row262 : checked 262=true := by decide +kernel
private theorem row263 : checked 263=true := by decide +kernel
private theorem row264 : checked 264=true := by decide +kernel
private theorem row265 : checked 265=true := by decide +kernel
private theorem row266 : checked 266=true := by decide +kernel
private theorem row267 : checked 267=true := by decide +kernel
private theorem row268 : checked 268=true := by decide +kernel
private theorem row269 : checked 269=true := by decide +kernel
private theorem row270 : checked 270=true := by decide +kernel
private theorem row271 : checked 271=true := by decide +kernel
private theorem row272 : checked 272=true := by decide +kernel
private theorem row273 : checked 273=true := by decide +kernel
private theorem row274 : checked 274=true := by decide +kernel
private theorem row275 : checked 275=true := by decide +kernel
private theorem row276 : checked 276=true := by decide +kernel
private theorem row277 : checked 277=true := by decide +kernel
private theorem row278 : checked 278=true := by decide +kernel
private theorem row279 : checked 279=true := by decide +kernel
private theorem row280 : checked 280=true := by decide +kernel
private theorem row281 : checked 281=true := by decide +kernel
private theorem row282 : checked 282=true := by decide +kernel
private theorem row283 : checked 283=true := by decide +kernel
private theorem row284 : checked 284=true := by decide +kernel
private theorem row285 : checked 285=true := by decide +kernel
private theorem row286 : checked 286=true := by decide +kernel
private theorem row287 : checked 287=true := by decide +kernel
private theorem row288 : checked 288=true := by decide +kernel
private theorem row289 : checked 289=true := by decide +kernel
private theorem row290 : checked 290=true := by decide +kernel
private theorem row291 : checked 291=true := by decide +kernel
private theorem row292 : checked 292=true := by decide +kernel
private theorem row293 : checked 293=true := by decide +kernel
private theorem row294 : checked 294=true := by decide +kernel

private theorem allChecked (i : ℕ) (hi : i < 295) : checked i=true := by
  interval_cases i
  · exact row000
  · exact row001
  · exact row002
  · exact row003
  · exact row004
  · exact row005
  · exact row006
  · exact row007
  · exact row008
  · exact row009
  · exact row010
  · exact row011
  · exact row012
  · exact row013
  · exact row014
  · exact row015
  · exact row016
  · exact row017
  · exact row018
  · exact row019
  · exact row020
  · exact row021
  · exact row022
  · exact row023
  · exact row024
  · exact row025
  · exact row026
  · exact row027
  · exact row028
  · exact row029
  · exact row030
  · exact row031
  · exact row032
  · exact row033
  · exact row034
  · exact row035
  · exact row036
  · exact row037
  · exact row038
  · exact row039
  · exact row040
  · exact row041
  · exact row042
  · exact row043
  · exact row044
  · exact row045
  · exact row046
  · exact row047
  · exact row048
  · exact row049
  · exact row050
  · exact row051
  · exact row052
  · exact row053
  · exact row054
  · exact row055
  · exact row056
  · exact row057
  · exact row058
  · exact row059
  · exact row060
  · exact row061
  · exact row062
  · exact row063
  · exact row064
  · exact row065
  · exact row066
  · exact row067
  · exact row068
  · exact row069
  · exact row070
  · exact row071
  · exact row072
  · exact row073
  · exact row074
  · exact row075
  · exact row076
  · exact row077
  · exact row078
  · exact row079
  · exact row080
  · exact row081
  · exact row082
  · exact row083
  · exact row084
  · exact row085
  · exact row086
  · exact row087
  · exact row088
  · exact row089
  · exact row090
  · exact row091
  · exact row092
  · exact row093
  · exact row094
  · exact row095
  · exact row096
  · exact row097
  · exact row098
  · exact row099
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176
  · exact row177
  · exact row178
  · exact row179
  · exact row180
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191
  · exact row192
  · exact row193
  · exact row194
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199
  · exact row200
  · exact row201
  · exact row202
  · exact row203
  · exact row204
  · exact row205
  · exact row206
  · exact row207
  · exact row208
  · exact row209
  · exact row210
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row225
  · exact row226
  · exact row227
  · exact row228
  · exact row229
  · exact row230
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255
  · exact row256
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274
  · exact row275
  · exact row276
  · exact row277
  · exact row278
  · exact row279
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294

private theorem registry : paperRequests=firstRay :: paperRequests.tail := rfl
attribute [local irreducible] paperRequests

theorem corridor {r : RequestRay} (mem : r ∈ paperRequests) :
    r.parentBase % common r = 133737130 % common r → r=firstRay ∨ r=secondRay := by
  apply of_decide_eq_true
  change eligible r=true
  rw [registry] at mem
  rcases List.mem_cons.mp mem with h | tail
  · subst r; decide +kernel
  · rw [physical_tail] at tail
    rcases List.mem_cons.mp tail with h | rest
    · subst r; decide +kernel
    · obtain ⟨i,ih,rm⟩ := List.mem_flatMap.mp rest
      exact List.all_eq_true.mp (allChecked i (List.mem_range.mp ih)) r rm

end CollatzConjecture.SuffixSafeWallet.BandGateCorridor
