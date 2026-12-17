import Collatz.Community.Ledger.PureSuccessorUpper6016
import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper6144
open PureSuccessorUpper4096 (Paid)
open MixedLateSquare

abbrev Tight (t : ℕ) := PureSuccessorExactClock.Receipt t (exponent t/19)

set_option exponentiation.threshold 430000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000


private theorem row6144 : Tight 6144 := PureSuccessorExactClock.certifyWithin 6144 (exponent 6144/19) 19196 (by decide +kernel)
private theorem row6145 : Tight 6145 := PureSuccessorExactClock.certifyWithin 6145 (exponent 6145/19) 18900 (by decide +kernel)
private theorem row6146 : Tight 6146 := PureSuccessorExactClock.certifyWithin 6146 (exponent 6146/19) 18574 (by decide +kernel)
private theorem row6147 : Tight 6147 := PureSuccessorExactClock.certifyWithin 6147 (exponent 6147/19) 18249 (by decide +kernel)
private theorem row6148 : Tight 6148 := PureSuccessorExactClock.certifyWithin 6148 (exponent 6148/19) 19455 (by decide +kernel)
private theorem row6149 : Tight 6149 := PureSuccessorExactClock.certifyWithin 6149 (exponent 6149/19) 19221 (by decide +kernel)
private theorem row6150 : Tight 6150 := PureSuccessorExactClock.certifyWithin 6150 (exponent 6150/19) 19699 (by decide +kernel)
private theorem row6151 : Tight 6151 := PureSuccessorExactClock.certifyWithin 6151 (exponent 6151/19) 19460 (by decide +kernel)
private theorem row6152 : Tight 6152 := PureSuccessorExactClock.certifyWithin 6152 (exponent 6152/19) 19174 (by decide +kernel)
private theorem row6153 : Tight 6153 := PureSuccessorExactClock.certifyWithin 6153 (exponent 6153/19) 19399 (by decide +kernel)
private theorem row6154 : Tight 6154 := PureSuccessorExactClock.certifyWithin 6154 (exponent 6154/19) 19112 (by decide +kernel)
private theorem row6155 : Tight 6155 := PureSuccessorExactClock.certifyWithin 6155 (exponent 6155/19) 18732 (by decide +kernel)
private theorem row6156 : Tight 6156 := PureSuccessorExactClock.certifyWithin 6156 (exponent 6156/19) 19631 (by decide +kernel)
private theorem row6157 : Tight 6157 := PureSuccessorExactClock.certifyWithin 6157 (exponent 6157/19) 19766 (by decide +kernel)
private theorem row6158 : Tight 6158 := PureSuccessorExactClock.certifyWithin 6158 (exponent 6158/19) 19437 (by decide +kernel)
private theorem row6159 : Tight 6159 := PureSuccessorExactClock.certifyWithin 6159 (exponent 6159/19) 19137 (by decide +kernel)
private theorem row6160 : Tight 6160 := PureSuccessorExactClock.certifyWithin 6160 (exponent 6160/19) 18743 (by decide +kernel)
private theorem row6161 : Tight 6161 := PureSuccessorExactClock.certifyWithin 6161 (exponent 6161/19) 19112 (by decide +kernel)
private theorem row6162 : Tight 6162 := PureSuccessorExactClock.certifyWithin 6162 (exponent 6162/19) 19140 (by decide +kernel)
private theorem row6163 : Tight 6163 := PureSuccessorExactClock.certifyWithin 6163 (exponent 6163/19) 19139 (by decide +kernel)
private theorem row6164 : Tight 6164 := PureSuccessorExactClock.certifyWithin 6164 (exponent 6164/19) 19781 (by decide +kernel)
private theorem row6165 : Tight 6165 := PureSuccessorExactClock.certifyWithin 6165 (exponent 6165/19) 19368 (by decide +kernel)
private theorem row6166 : Tight 6166 := PureSuccessorExactClock.certifyWithin 6166 (exponent 6166/19) 19973 (by decide +kernel)
private theorem row6167 : Tight 6167 := PureSuccessorExactClock.certifyWithin 6167 (exponent 6167/19) 19412 (by decide +kernel)
private theorem row6168 : Tight 6168 := PureSuccessorExactClock.certifyWithin 6168 (exponent 6168/19) 19990 (by decide +kernel)
private theorem row6169 : Tight 6169 := PureSuccessorExactClock.certifyWithin 6169 (exponent 6169/19) 19657 (by decide +kernel)
private theorem row6170 : Tight 6170 := PureSuccessorExactClock.certifyWithin 6170 (exponent 6170/19) 19401 (by decide +kernel)
private theorem row6171 : Tight 6171 := PureSuccessorExactClock.certifyWithin 6171 (exponent 6171/19) 18945 (by decide +kernel)
private theorem row6172 : Tight 6172 := PureSuccessorExactClock.certifyWithin 6172 (exponent 6172/19) 19694 (by decide +kernel)
private theorem row6173 : Tight 6173 := PureSuccessorExactClock.certifyWithin 6173 (exponent 6173/19) 20192 (by decide +kernel)
private theorem row6174 : Tight 6174 := PureSuccessorExactClock.certifyWithin 6174 (exponent 6174/19) 18991 (by decide +kernel)
private theorem row6175 : Tight 6175 := PureSuccessorExactClock.certifyWithin 6175 (exponent 6175/19) 19770 (by decide +kernel)
private theorem row6176 : Tight 6176 := PureSuccessorExactClock.certifyWithin 6176 (exponent 6176/19) 19511 (by decide +kernel)
private theorem row6177 : Tight 6177 := PureSuccessorExactClock.certifyWithin 6177 (exponent 6177/19) 19223 (by decide +kernel)
private theorem row6178 : Tight 6178 := PureSuccessorExactClock.certifyWithin 6178 (exponent 6178/19) 18906 (by decide +kernel)
private theorem row6179 : Tight 6179 := PureSuccessorExactClock.certifyWithin 6179 (exponent 6179/19) 19554 (by decide +kernel)
private theorem row6180 : Tight 6180 := PureSuccessorExactClock.certifyWithin 6180 (exponent 6180/19) 19336 (by decide +kernel)
private theorem row6181 : Tight 6181 := PureSuccessorExactClock.certifyWithin 6181 (exponent 6181/19) 19064 (by decide +kernel)
private theorem row6182 : Tight 6182 := PureSuccessorExactClock.certifyWithin 6182 (exponent 6182/19) 19766 (by decide +kernel)
private theorem row6183 : Tight 6183 := PureSuccessorExactClock.certifyWithin 6183 (exponent 6183/19) 18572 (by decide +kernel)
private theorem row6184 : Tight 6184 := PureSuccessorExactClock.certifyWithin 6184 (exponent 6184/19) 19609 (by decide +kernel)
private theorem row6185 : Tight 6185 := PureSuccessorExactClock.certifyWithin 6185 (exponent 6185/19) 19437 (by decide +kernel)
private theorem row6186 : Tight 6186 := PureSuccessorExactClock.certifyWithin 6186 (exponent 6186/19) 19025 (by decide +kernel)
private theorem row6187 : Tight 6187 := PureSuccessorExactClock.certifyWithin 6187 (exponent 6187/19) 19398 (by decide +kernel)
private theorem row6188 : Tight 6188 := PureSuccessorExactClock.certifyWithin 6188 (exponent 6188/19) 19075 (by decide +kernel)
private theorem row6189 : Tight 6189 := PureSuccessorExactClock.certifyWithin 6189 (exponent 6189/19) 19908 (by decide +kernel)
private theorem row6190 : Tight 6190 := PureSuccessorExactClock.certifyWithin 6190 (exponent 6190/19) 19622 (by decide +kernel)
private theorem row6191 : Tight 6191 := PureSuccessorExactClock.certifyWithin 6191 (exponent 6191/19) 18727 (by decide +kernel)
private theorem row6192 : Tight 6192 := PureSuccessorExactClock.certifyWithin 6192 (exponent 6192/19) 18453 (by decide +kernel)
private theorem row6193 : Tight 6193 := PureSuccessorExactClock.certifyWithin 6193 (exponent 6193/19) 18262 (by decide +kernel)
private theorem row6194 : Tight 6194 := PureSuccessorExactClock.certifyWithin 6194 (exponent 6194/19) 19128 (by decide +kernel)
private theorem row6195 : Tight 6195 := PureSuccessorExactClock.certifyWithin 6195 (exponent 6195/19) 18800 (by decide +kernel)
private theorem row6196 : Tight 6196 := PureSuccessorExactClock.certifyWithin 6196 (exponent 6196/19) 18711 (by decide +kernel)
private theorem row6197 : Tight 6197 := PureSuccessorExactClock.certifyWithin 6197 (exponent 6197/19) 18413 (by decide +kernel)
private theorem row6198 : Tight 6198 := PureSuccessorExactClock.certifyWithin 6198 (exponent 6198/19) 19454 (by decide +kernel)
private theorem row6199 : Tight 6199 := PureSuccessorExactClock.certifyWithin 6199 (exponent 6199/19) 19167 (by decide +kernel)
private theorem row6200 : Tight 6200 := PureSuccessorExactClock.certifyWithin 6200 (exponent 6200/19) 19138 (by decide +kernel)
private theorem row6201 : Tight 6201 := PureSuccessorExactClock.certifyWithin 6201 (exponent 6201/19) 19403 (by decide +kernel)
private theorem row6202 : Tight 6202 := PureSuccessorExactClock.certifyWithin 6202 (exponent 6202/19) 19136 (by decide +kernel)
private theorem row6203 : Tight 6203 := PureSuccessorExactClock.certifyWithin 6203 (exponent 6203/19) 19441 (by decide +kernel)
private theorem row6204 : Tight 6204 := PureSuccessorExactClock.certifyWithin 6204 (exponent 6204/19) 19119 (by decide +kernel)
private theorem row6205 : Tight 6205 := PureSuccessorExactClock.certifyWithin 6205 (exponent 6205/19) 19722 (by decide +kernel)
private theorem row6206 : Tight 6206 := PureSuccessorExactClock.certifyWithin 6206 (exponent 6206/19) 19395 (by decide +kernel)
private theorem row6207 : Tight 6207 := PureSuccessorExactClock.certifyWithin 6207 (exponent 6207/19) 19151 (by decide +kernel)
private theorem row6208 : Tight 6208 := PureSuccessorExactClock.certifyWithin 6208 (exponent 6208/19) 18811 (by decide +kernel)
private theorem row6209 : Tight 6209 := PureSuccessorExactClock.certifyWithin 6209 (exponent 6209/19) 18713 (by decide +kernel)
private theorem row6210 : Tight 6210 := PureSuccessorExactClock.certifyWithin 6210 (exponent 6210/19) 18417 (by decide +kernel)
private theorem row6211 : Tight 6211 := PureSuccessorExactClock.certifyWithin 6211 (exponent 6211/19) 18101 (by decide +kernel)
private theorem row6212 : Tight 6212 := PureSuccessorExactClock.certifyWithin 6212 (exponent 6212/19) 17751 (by decide +kernel)
private theorem row6213 : Tight 6213 := PureSuccessorExactClock.certifyWithin 6213 (exponent 6213/19) 19300 (by decide +kernel)
private theorem row6214 : Tight 6214 := PureSuccessorExactClock.certifyWithin 6214 (exponent 6214/19) 18981 (by decide +kernel)
private theorem row6215 : Tight 6215 := PureSuccessorExactClock.certifyWithin 6215 (exponent 6215/19) 18679 (by decide +kernel)
private theorem row6216 : Tight 6216 := PureSuccessorExactClock.certifyWithin 6216 (exponent 6216/19) 18299 (by decide +kernel)
private theorem row6217 : Tight 6217 := PureSuccessorExactClock.certifyWithin 6217 (exponent 6217/19) 19160 (by decide +kernel)
private theorem row6218 : Tight 6218 := PureSuccessorExactClock.certifyWithin 6218 (exponent 6218/19) 18852 (by decide +kernel)
private theorem row6219 : Tight 6219 := PureSuccessorExactClock.certifyWithin 6219 (exponent 6219/19) 18614 (by decide +kernel)
private theorem row6220 : Tight 6220 := PureSuccessorExactClock.certifyWithin 6220 (exponent 6220/19) 19911 (by decide +kernel)
private theorem row6221 : Tight 6221 := PureSuccessorExactClock.certifyWithin 6221 (exponent 6221/19) 19643 (by decide +kernel)
private theorem row6222 : Tight 6222 := PureSuccessorExactClock.certifyWithin 6222 (exponent 6222/19) 19306 (by decide +kernel)
private theorem row6223 : Tight 6223 := PureSuccessorExactClock.certifyWithin 6223 (exponent 6223/19) 19981 (by decide +kernel)
private theorem row6224 : Tight 6224 := PureSuccessorExactClock.certifyWithin 6224 (exponent 6224/19) 19606 (by decide +kernel)
private theorem row6225 : Tight 6225 := PureSuccessorExactClock.certifyWithin 6225 (exponent 6225/19) 19196 (by decide +kernel)
private theorem row6226 : Tight 6226 := PureSuccessorExactClock.certifyWithin 6226 (exponent 6226/19) 18866 (by decide +kernel)
private theorem row6227 : Tight 6227 := PureSuccessorExactClock.certifyWithin 6227 (exponent 6227/19) 19649 (by decide +kernel)
private theorem row6228 : Tight 6228 := PureSuccessorExactClock.certifyWithin 6228 (exponent 6228/19) 18364 (by decide +kernel)
private theorem row6229 : Tight 6229 := PureSuccessorExactClock.certifyWithin 6229 (exponent 6229/19) 18088 (by decide +kernel)
private theorem row6230 : Tight 6230 := PureSuccessorExactClock.certifyWithin 6230 (exponent 6230/19) 20225 (by decide +kernel)
private theorem row6231 : Tight 6231 := PureSuccessorExactClock.certifyWithin 6231 (exponent 6231/19) 20163 (by decide +kernel)
private theorem row6232 : Tight 6232 := PureSuccessorExactClock.certifyWithin 6232 (exponent 6232/19) 19803 (by decide +kernel)
private theorem row6233 : Tight 6233 := PureSuccessorExactClock.certifyWithin 6233 (exponent 6233/19) 19451 (by decide +kernel)
private theorem row6234 : Tight 6234 := PureSuccessorExactClock.certifyWithin 6234 (exponent 6234/19) 19869 (by decide +kernel)
private theorem row6235 : Tight 6235 := PureSuccessorExactClock.certifyWithin 6235 (exponent 6235/19) 19403 (by decide +kernel)
private theorem row6236 : Tight 6236 := PureSuccessorExactClock.certifyWithin 6236 (exponent 6236/19) 19047 (by decide +kernel)
private theorem row6237 : Tight 6237 := PureSuccessorExactClock.certifyWithin 6237 (exponent 6237/19) 18642 (by decide +kernel)
private theorem row6238 : Tight 6238 := PureSuccessorExactClock.certifyWithin 6238 (exponent 6238/19) 19069 (by decide +kernel)
private theorem row6239 : Tight 6239 := PureSuccessorExactClock.certifyWithin 6239 (exponent 6239/19) 18789 (by decide +kernel)
private theorem row6240 : Tight 6240 := PureSuccessorExactClock.certifyWithin 6240 (exponent 6240/19) 20241 (by decide +kernel)
private theorem row6241 : Tight 6241 := PureSuccessorExactClock.certifyWithin 6241 (exponent 6241/19) 19927 (by decide +kernel)
private theorem row6242 : Tight 6242 := PureSuccessorExactClock.certifyWithin 6242 (exponent 6242/19) 19640 (by decide +kernel)
private theorem row6243 : Tight 6243 := PureSuccessorExactClock.certifyWithin 6243 (exponent 6243/19) 19379 (by decide +kernel)
private theorem row6244 : Tight 6244 := PureSuccessorExactClock.certifyWithin 6244 (exponent 6244/19) 18944 (by decide +kernel)
private theorem row6245 : Tight 6245 := PureSuccessorExactClock.certifyWithin 6245 (exponent 6245/19) 19399 (by decide +kernel)
private theorem row6246 : Tight 6246 := PureSuccessorExactClock.certifyWithin 6246 (exponent 6246/19) 19140 (by decide +kernel)
private theorem row6247 : Tight 6247 := PureSuccessorExactClock.certifyWithin 6247 (exponent 6247/19) 18840 (by decide +kernel)
private theorem row6248 : Tight 6248 := PureSuccessorExactClock.certifyWithin 6248 (exponent 6248/19) 19490 (by decide +kernel)
private theorem row6249 : Tight 6249 := PureSuccessorExactClock.certifyWithin 6249 (exponent 6249/19) 19240 (by decide +kernel)
private theorem row6250 : Tight 6250 := PureSuccessorExactClock.certifyWithin 6250 (exponent 6250/19) 19304 (by decide +kernel)
private theorem row6251 : Tight 6251 := PureSuccessorExactClock.certifyWithin 6251 (exponent 6251/19) 18932 (by decide +kernel)
private theorem row6252 : Tight 6252 := PureSuccessorExactClock.certifyWithin 6252 (exponent 6252/19) 19819 (by decide +kernel)
private theorem row6253 : Tight 6253 := PureSuccessorExactClock.certifyWithin 6253 (exponent 6253/19) 19431 (by decide +kernel)
private theorem row6254 : Tight 6254 := PureSuccessorExactClock.certifyWithin 6254 (exponent 6254/19) 19096 (by decide +kernel)
private theorem row6255 : Tight 6255 := PureSuccessorExactClock.certifyWithin 6255 (exponent 6255/19) 20806 (by decide +kernel)
private theorem row6256 : Tight 6256 := PureSuccessorExactClock.certifyWithin 6256 (exponent 6256/19) 20342 (by decide +kernel)
private theorem row6257 : Tight 6257 := PureSuccessorExactClock.certifyWithin 6257 (exponent 6257/19) 19990 (by decide +kernel)
private theorem row6258 : Tight 6258 := PureSuccessorExactClock.certifyWithin 6258 (exponent 6258/19) 19700 (by decide +kernel)
private theorem row6259 : Tight 6259 := PureSuccessorExactClock.certifyWithin 6259 (exponent 6259/19) 19832 (by decide +kernel)
private theorem row6260 : Tight 6260 := PureSuccessorExactClock.certifyWithin 6260 (exponent 6260/19) 19497 (by decide +kernel)
private theorem row6261 : Tight 6261 := PureSuccessorExactClock.certifyWithin 6261 (exponent 6261/19) 19705 (by decide +kernel)
private theorem row6262 : Tight 6262 := PureSuccessorExactClock.certifyWithin 6262 (exponent 6262/19) 19740 (by decide +kernel)
private theorem row6263 : Tight 6263 := PureSuccessorExactClock.certifyWithin 6263 (exponent 6263/19) 19576 (by decide +kernel)
private theorem row6264 : Tight 6264 := PureSuccessorExactClock.certifyWithin 6264 (exponent 6264/19) 19264 (by decide +kernel)
private theorem row6265 : Tight 6265 := PureSuccessorExactClock.certifyWithin 6265 (exponent 6265/19) 20821 (by decide +kernel)
private theorem row6266 : Tight 6266 := PureSuccessorExactClock.certifyWithin 6266 (exponent 6266/19) 20516 (by decide +kernel)
private theorem row6267 : Tight 6267 := PureSuccessorExactClock.certifyWithin 6267 (exponent 6267/19) 20301 (by decide +kernel)
private theorem row6268 : Tight 6268 := PureSuccessorExactClock.certifyWithin 6268 (exponent 6268/19) 19972 (by decide +kernel)
private theorem row6269 : Tight 6269 := PureSuccessorExactClock.certifyWithin 6269 (exponent 6269/19) 19637 (by decide +kernel)
private theorem row6270 : Tight 6270 := PureSuccessorExactClock.certifyWithin 6270 (exponent 6270/19) 19838 (by decide +kernel)
private theorem row6271 : Tight 6271 := PureSuccessorExactClock.certifyWithin 6271 (exponent 6271/19) 19389 (by decide +kernel)

private theorem bank6144 (i : Fin 64) : Tight (6144+i.val) := by
  fin_cases i
  · exact row6144
  · exact row6145
  · exact row6146
  · exact row6147
  · exact row6148
  · exact row6149
  · exact row6150
  · exact row6151
  · exact row6152
  · exact row6153
  · exact row6154
  · exact row6155
  · exact row6156
  · exact row6157
  · exact row6158
  · exact row6159
  · exact row6160
  · exact row6161
  · exact row6162
  · exact row6163
  · exact row6164
  · exact row6165
  · exact row6166
  · exact row6167
  · exact row6168
  · exact row6169
  · exact row6170
  · exact row6171
  · exact row6172
  · exact row6173
  · exact row6174
  · exact row6175
  · exact row6176
  · exact row6177
  · exact row6178
  · exact row6179
  · exact row6180
  · exact row6181
  · exact row6182
  · exact row6183
  · exact row6184
  · exact row6185
  · exact row6186
  · exact row6187
  · exact row6188
  · exact row6189
  · exact row6190
  · exact row6191
  · exact row6192
  · exact row6193
  · exact row6194
  · exact row6195
  · exact row6196
  · exact row6197
  · exact row6198
  · exact row6199
  · exact row6200
  · exact row6201
  · exact row6202
  · exact row6203
  · exact row6204
  · exact row6205
  · exact row6206
  · exact row6207

private theorem bank6208 (i : Fin 64) : Tight (6208+i.val) := by
  fin_cases i
  · exact row6208
  · exact row6209
  · exact row6210
  · exact row6211
  · exact row6212
  · exact row6213
  · exact row6214
  · exact row6215
  · exact row6216
  · exact row6217
  · exact row6218
  · exact row6219
  · exact row6220
  · exact row6221
  · exact row6222
  · exact row6223
  · exact row6224
  · exact row6225
  · exact row6226
  · exact row6227
  · exact row6228
  · exact row6229
  · exact row6230
  · exact row6231
  · exact row6232
  · exact row6233
  · exact row6234
  · exact row6235
  · exact row6236
  · exact row6237
  · exact row6238
  · exact row6239
  · exact row6240
  · exact row6241
  · exact row6242
  · exact row6243
  · exact row6244
  · exact row6245
  · exact row6246
  · exact row6247
  · exact row6248
  · exact row6249
  · exact row6250
  · exact row6251
  · exact row6252
  · exact row6253
  · exact row6254
  · exact row6255
  · exact row6256
  · exact row6257
  · exact row6258
  · exact row6259
  · exact row6260
  · exact row6261
  · exact row6262
  · exact row6263
  · exact row6264
  · exact row6265
  · exact row6266
  · exact row6267
  · exact row6268
  · exact row6269
  · exact row6270
  · exact row6271

theorem certificates (t : ℕ) (lo : 6144 ≤ t) (hi : t < 6272) : Tight t := by
  by_cases early : t < 6208
  · have cert := bank6144 ⟨t-6144, by omega⟩
    change Tight (6144+(t-6144)) at cert
    rwa [Nat.add_sub_of_le lo] at cert
  have cert := bank6208 ⟨t-6208, by omega⟩
  change Tight (6208+(t-6208)) at cert
  rwa [Nat.add_sub_of_le (by omega : 6208≤t)] at cert

theorem bothRanks (t : ℕ) (lo : 4096 ≤ t) (hi : t < 6272) :
    Paid t ∧ PureConsecutiveUpper.Certified t := by
  by_cases early : t < 6144
  · exact PureSuccessorUpper6016.bothRanks t lo early
  obtain ⟨i, deadline, paid⟩ := certificates t (by omega) hi
  have room : exponent t/19 ≤ exponent t/18 := by omega
  have receipt : Paid t := ⟨i, deadline.trans room, paid⟩
  exact ⟨receipt, PureUpperRankTransfer.original receipt⟩

#print axioms certificates
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper6144
