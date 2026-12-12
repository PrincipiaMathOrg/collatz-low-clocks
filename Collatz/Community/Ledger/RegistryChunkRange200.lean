import Collatz.Community.Ledger.RegistryPermutationChecks

/-! Individually kernel-checked canonical registry chunks. Each computation proves the original check through the verified dyadic-witness implementation. -/
namespace CollatzConjecture.RegistryChunkCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_200 : RegistryChunkData.chunkOK 200=true := RegistryPermutationChecks.cert_sound (i:=200) (by decide +kernel)
private theorem checked_201 : RegistryChunkData.chunkOK 201=true := RegistryPermutationChecks.cert_sound (i:=201) (by decide +kernel)
private theorem checked_202 : RegistryChunkData.chunkOK 202=true := RegistryPermutationChecks.cert_sound (i:=202) (by decide +kernel)
private theorem checked_203 : RegistryChunkData.chunkOK 203=true := RegistryPermutationChecks.cert_sound (i:=203) (by decide +kernel)
private theorem checked_204 : RegistryChunkData.chunkOK 204=true := RegistryPermutationChecks.cert_sound (i:=204) (by decide +kernel)
private theorem checked_205 : RegistryChunkData.chunkOK 205=true := RegistryPermutationChecks.cert_sound (i:=205) (by decide +kernel)
private theorem checked_206 : RegistryChunkData.chunkOK 206=true := RegistryPermutationChecks.cert_sound (i:=206) (by decide +kernel)
private theorem checked_207 : RegistryChunkData.chunkOK 207=true := RegistryPermutationChecks.cert_sound (i:=207) (by decide +kernel)
private theorem checked_208 : RegistryChunkData.chunkOK 208=true := RegistryPermutationChecks.cert_sound (i:=208) (by decide +kernel)
private theorem checked_209 : RegistryChunkData.chunkOK 209=true := RegistryPermutationChecks.cert_sound (i:=209) (by decide +kernel)
private theorem checked_210 : RegistryChunkData.chunkOK 210=true := RegistryPermutationChecks.cert_sound (i:=210) (by decide +kernel)
private theorem checked_211 : RegistryChunkData.chunkOK 211=true := RegistryPermutationChecks.cert_sound (i:=211) (by decide +kernel)
private theorem checked_212 : RegistryChunkData.chunkOK 212=true := RegistryPermutationChecks.cert_sound (i:=212) (by decide +kernel)
private theorem checked_213 : RegistryChunkData.chunkOK 213=true := RegistryPermutationChecks.cert_sound (i:=213) (by decide +kernel)
private theorem checked_214 : RegistryChunkData.chunkOK 214=true := RegistryPermutationChecks.cert_sound (i:=214) (by decide +kernel)
private theorem checked_215 : RegistryChunkData.chunkOK 215=true := RegistryPermutationChecks.cert_sound (i:=215) (by decide +kernel)
private theorem checked_216 : RegistryChunkData.chunkOK 216=true := RegistryPermutationChecks.cert_sound (i:=216) (by decide +kernel)
private theorem checked_217 : RegistryChunkData.chunkOK 217=true := RegistryPermutationChecks.cert_sound (i:=217) (by decide +kernel)
private theorem checked_218 : RegistryChunkData.chunkOK 218=true := RegistryPermutationChecks.cert_sound (i:=218) (by decide +kernel)
private theorem checked_219 : RegistryChunkData.chunkOK 219=true := RegistryPermutationChecks.cert_sound (i:=219) (by decide +kernel)
private theorem checked_220 : RegistryChunkData.chunkOK 220=true := RegistryPermutationChecks.cert_sound (i:=220) (by decide +kernel)
private theorem checked_221 : RegistryChunkData.chunkOK 221=true := RegistryPermutationChecks.cert_sound (i:=221) (by decide +kernel)
private theorem checked_222 : RegistryChunkData.chunkOK 222=true := RegistryPermutationChecks.cert_sound (i:=222) (by decide +kernel)
private theorem checked_223 : RegistryChunkData.chunkOK 223=true := RegistryPermutationChecks.cert_sound (i:=223) (by decide +kernel)
private theorem checked_224 : RegistryChunkData.chunkOK 224=true := RegistryPermutationChecks.cert_sound (i:=224) (by decide +kernel)
private theorem checked_225 : RegistryChunkData.chunkOK 225=true := RegistryPermutationChecks.cert_sound (i:=225) (by decide +kernel)
private theorem checked_226 : RegistryChunkData.chunkOK 226=true := RegistryPermutationChecks.cert_sound (i:=226) (by decide +kernel)
private theorem checked_227 : RegistryChunkData.chunkOK 227=true := RegistryPermutationChecks.cert_sound (i:=227) (by decide +kernel)
private theorem checked_228 : RegistryChunkData.chunkOK 228=true := RegistryPermutationChecks.cert_sound (i:=228) (by decide +kernel)
private theorem checked_229 : RegistryChunkData.chunkOK 229=true := RegistryPermutationChecks.cert_sound (i:=229) (by decide +kernel)
private theorem checked_230 : RegistryChunkData.chunkOK 230=true := RegistryPermutationChecks.cert_sound (i:=230) (by decide +kernel)
private theorem checked_231 : RegistryChunkData.chunkOK 231=true := RegistryPermutationChecks.cert_sound (i:=231) (by decide +kernel)
private theorem checked_232 : RegistryChunkData.chunkOK 232=true := RegistryPermutationChecks.cert_sound (i:=232) (by decide +kernel)
private theorem checked_233 : RegistryChunkData.chunkOK 233=true := RegistryPermutationChecks.cert_sound (i:=233) (by decide +kernel)
private theorem checked_234 : RegistryChunkData.chunkOK 234=true := RegistryPermutationChecks.cert_sound (i:=234) (by decide +kernel)
private theorem checked_235 : RegistryChunkData.chunkOK 235=true := RegistryPermutationChecks.cert_sound (i:=235) (by decide +kernel)
private theorem checked_236 : RegistryChunkData.chunkOK 236=true := RegistryPermutationChecks.cert_sound (i:=236) (by decide +kernel)
private theorem checked_237 : RegistryChunkData.chunkOK 237=true := RegistryPermutationChecks.cert_sound (i:=237) (by decide +kernel)
private theorem checked_238 : RegistryChunkData.chunkOK 238=true := RegistryPermutationChecks.cert_sound (i:=238) (by decide +kernel)
private theorem checked_239 : RegistryChunkData.chunkOK 239=true := RegistryPermutationChecks.cert_sound (i:=239) (by decide +kernel)
private theorem checked_240 : RegistryChunkData.chunkOK 240=true := RegistryPermutationChecks.cert_sound (i:=240) (by decide +kernel)
private theorem checked_241 : RegistryChunkData.chunkOK 241=true := RegistryPermutationChecks.cert_sound (i:=241) (by decide +kernel)
private theorem checked_242 : RegistryChunkData.chunkOK 242=true := RegistryPermutationChecks.cert_sound (i:=242) (by decide +kernel)
private theorem checked_243 : RegistryChunkData.chunkOK 243=true := RegistryPermutationChecks.cert_sound (i:=243) (by decide +kernel)
private theorem checked_244 : RegistryChunkData.chunkOK 244=true := RegistryPermutationChecks.cert_sound (i:=244) (by decide +kernel)
private theorem checked_245 : RegistryChunkData.chunkOK 245=true := RegistryPermutationChecks.cert_sound (i:=245) (by decide +kernel)
private theorem checked_246 : RegistryChunkData.chunkOK 246=true := RegistryPermutationChecks.cert_sound (i:=246) (by decide +kernel)
private theorem checked_247 : RegistryChunkData.chunkOK 247=true := RegistryPermutationChecks.cert_sound (i:=247) (by decide +kernel)
private theorem checked_248 : RegistryChunkData.chunkOK 248=true := RegistryPermutationChecks.cert_sound (i:=248) (by decide +kernel)
private theorem checked_249 : RegistryChunkData.chunkOK 249=true := RegistryPermutationChecks.cert_sound (i:=249) (by decide +kernel)

theorem range_200_250 (i : ℕ) (lo : 200 ≤ i) (hi : i < 250) : RegistryChunkData.chunkOK i=true := by
  interval_cases i
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249

end CollatzConjecture.RegistryChunkCertificates
