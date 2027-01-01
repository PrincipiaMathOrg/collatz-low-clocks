-- R=329 mod512 forest bridge: receipt soundness per catalogue reference
-- (part lean-9e4f7177dc4f; payload n-a00d1bf322, pool n-9cc7af5aae
-- translated; data R329ForestRefs / R329HelperIndex by ryansandford;
-- catalogue names per reference taken from the landed R201Receipts* files
-- via pool index, R329 helper = R201 helper + (s/4, 0)).  Verification /
-- formalization only, not a new mechanism.  No callback discharged alone.
import Collatz.Community.Ledger.R329RefSoundCore

namespace CollatzConjecture.R329RefSound
open R329Forest

theorem ref_230 : RefSound 230 :=
  sound_called (k := 230) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 106940818) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_101) .of243_101
    (fg := Row314FootRank.b243_101[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_231 : RefSound 231 :=
  sound_called (k := 231) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 8742610) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_232 : RefSound 232 :=
  sound_called (k := 232) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 17445394) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_206) .of243_206
    (fg := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_233 : RefSound 233 :=
  sound_called (k := 233) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 2226116818) (fy := 1289945088)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_1587) .of2187_1587
    (fg := Row314FootRank.b2187_1587[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_234 : RefSound 234 :=
  sound_direct (k := 234) (x := 14296163122) (y := 9663676416) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel) Row314DirectSupport.Donors.gate5

theorem ref_235 : RefSound 235 :=
  sound_called (k := 235) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 43726546) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_236 : RefSound 236 :=
  sound_direct (k := 236) (x := 136054711090) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel) Row314DirectSupport.Donors.gate12

theorem ref_237 : RefSound 237 :=
  sound_called (k := 237) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 57172114) (fy := 56623104)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_21) .of2187_21
    (fg := Row314FootRank.b2187_21[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_238 : RefSound 238 :=
  sound_interior (k := 238) (x := 183362722354) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_46258) .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_239 : RefSound 239 :=
  sound_called (k := 239) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 15829714) (fy := 14155776)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_86) .of729_86
    (fg := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_240 : RefSound 240 :=
  sound_interior (k := 240) (x := 699159234610) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_1202) .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_241 : RefSound 241 :=
  sound_interior (k := 241) (x := 3329559843634) (y := 1174136684544) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_34660) .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_242 : RefSound 242 :=
  sound_interior (k := 242) (x := 493268133682) (y := 173946175488) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_34660) .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_243 : RefSound 243 :=
  sound_called (k := 243) (x := 17103163186) (y := 14495514624) (cx := 495442) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨495442, 419904⟩) (gs := Row314JointCheap.book729_131) .of729_131
    (g := Row314JointCheap.book729_131[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_244 : RefSound 244 :=
  sound_called (k := 244) (x := 20034862681906) (y := 10567230160896) (cx := 796114) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨796114, 419904⟩) (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_245 : RefSound 245 :=
  sound_called (k := 245) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 135187858) (fy := 113246208)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b6561_1271) .of6561_1271
    (fg := Row314FootRank.b6561_1271[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_246 : RefSound 246 :=
  sound_called (k := 246) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 74659474) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_247 : RefSound 247 :=
  sound_called (k := 247) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_248 : RefSound 248 :=
  sound_interior (k := 248) (x := 98417811250) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_33970) .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_249 : RefSound 249 :=
  sound_called (k := 249) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 33628048786) (fy := 19327352832)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_1618) .of2187_1618
    (fg := Row314FootRank.b2187_1618[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_250 : RefSound 250 :=
  sound_called (k := 250) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 96017554) (fy := 56623104)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b59049_41082) .of59049_41082
    (fg := Row314FootRank.b59049_41082[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_251 : RefSound 251 :=
  sound_called (k := 251) (x := 786368818) (y := 603979776) (cx := 546706) (cs := 419904) (fx := 6503122) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_252 : RefSound 252 :=
  sound_called (k := 252) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 302133394) (fy := 169869312)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[25]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_253 : RefSound 253 :=
  sound_called (k := 253) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 89189074) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_132) .of729_132
    (fg := Row314FootRank.b729_132[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_254 : RefSound 254 :=
  sound_called (k := 254) (x := 101115910450) (y := 77309411328) (cx := 14828626) (cs := 11337408) (fx := 43802002) (fy := 26873856)
    (by decide +kernel)
    (caller := ⟨14828626, 11337408⟩) (gs := Row314JointCheap.book19683_6061) .of19683_6061
    (g := Row314JointCheap.book19683_6061[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_459) .of729_459
    (fg := Row314FootRank.b729_459[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_255 : RefSound 255 :=
  sound_floor127 (k := 255) (fx := 2764570258) (fy := 2415919104)
    (by decide +kernel)
    (fgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_256 : RefSound 256 :=
  sound_called (k := 256) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 25041682) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_238) .of729_238
    (fg := Row314FootRank.b729_238[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_257 : RefSound 257 :=
  sound_called (k := 257) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_258 : RefSound 258 :=
  sound_called (k := 258) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 6503122) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_259 : RefSound 259 :=
  sound_called (k := 259) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 171627922) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_33) .of243_33
    (fg := Row314FootRank.b243_33[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_260 : RefSound 260 :=
  sound_called (k := 260) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 458672914) (fy := 339738624)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_255) .of729_255
    (fg := Row314FootRank.b729_255[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_261 : RefSound 261 :=
  sound_called (k := 261) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 1865666962) (fy := 1811939328)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_262 : RefSound 262 :=
  sound_interior (k := 262) (x := 1420330314034) (y := 695784701952) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_1714) .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_263 : RefSound 263 :=
  sound_called (k := 263) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 6186898) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_264 : RefSound 264 :=
  sound_interior (k := 264) (x := 175090931506) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_32946) .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_265 : RefSound 265 :=
  sound_called (k := 265) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 6186898) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_266 : RefSound 266 :=
  sound_called (k := 266) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 108037522) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_314) .of729_314
    (fg := Row314FootRank.b729_314[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_267 : RefSound 267 :=
  sound_interior (k := 267) (x := 87545465650) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_32946) .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_268 : RefSound 268 :=
  sound_called (k := 268) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 522925714) (fy := 382205952)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_805) .of2187_805
    (fg := Row314FootRank.b2187_805[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_269 : RefSound 269 :=
  sound_called (k := 269) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 310944466) (fy := 301989888)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_270 : RefSound 270 :=
  sound_called (k := 270) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 13989970) (fy := 10616832)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_77) .of243_77
    (fg := Row314FootRank.b243_77[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_271 : RefSound 271 :=
  sound_interior (k := 271) (x := 299600925490) (y := 146767085568) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_1714) .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_272 : RefSound 272 :=
  sound_interior (k := 272) (x := 38348918456626) (y := 18786186952704) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_1714) .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_273 : RefSound 273 :=
  sound_called (k := 273) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 65222290) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_130) .of243_130
    (fg := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_274 : RefSound 274 :=
  sound_called (k := 274) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_275 : RefSound 275 :=
  sound_interior (k := 275) (x := 77402884402) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_100) .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_276 : RefSound 276 :=
  sound_floor127 (k := 276) (fx := 21597208210) (fy := 10871635968)
    (by decide +kernel)
    (fgs := Row314FootRank.b729_719) .of729_719
    (fg := Row314FootRank.b729_719[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_277 : RefSound 277 :=
  sound_interior (k := 277) (x := 619223083570) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_100) .b41472_100Path
    (r := Row314JointInterior.b41472_100[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_278 : RefSound 278 :=
  sound_interior (k := 278) (x := 351164514610) (y := 123834728448) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_34660) .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_279 : RefSound 279 :=
  sound_direct (k := 279) (x := 31129325362) (y := 19327352832) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel) Row314DirectSupport.Donors.gate0

theorem ref_280 : RefSound 280 :=
  sound_called (k := 280) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 81475282) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_223) .of243_223
    (fg := Row314FootRank.b243_223[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_281 : RefSound 281 :=
  sound_called (k := 281) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 26548498) (fy := 14155776)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_638) .of729_638
    (fg := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_282 : RefSound 282 :=
  sound_called (k := 282) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 398024722) (fy := 339738624)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_375) .of2187_375
    (fg := Row314FootRank.b2187_375[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_283 : RefSound 283 :=
  sound_called (k := 283) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 2726130322) (fy := 2717908992)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_2) .of729_2
    (fg := Row314FootRank.b729_2[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_284 : RefSound 284 :=
  sound_called (k := 284) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 3191698) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_257) .of729_257
    (fg := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_285 : RefSound 285 :=
  sound_called (k := 285) (x := 614868274) (y := 603979776) (cx := 427474) (cs := 419904) (fx := 11967058) (fy := 7962624)
    (by decide +kernel)
    (caller := ⟨427474, 419904⟩) (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_122) .of243_122
    (fg := Row314FootRank.b243_122[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_286 : RefSound 286 :=
  sound_called (k := 286) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 366283666) (fy := 301989888)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_155) .of729_155
    (fg := Row314FootRank.b729_155[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_287 : RefSound 287 :=
  sound_called (k := 287) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 571919122) (fy := 339738624)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_498) .of729_498
    (fg := Row314FootRank.b729_498[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_288 : RefSound 288 :=
  sound_called (k := 288) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 8152786) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_130) .of243_130
    (fg := Row314FootRank.b243_130[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_289 : RefSound 289 :=
  sound_interior (k := 289) (x := 28920622090546) (y := 12524124635136) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_4274) .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_290 : RefSound 290 :=
  sound_called (k := 290) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 103377106) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_291 : RefSound 291 :=
  sound_called (k := 291) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 6461074) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_292 : RefSound 292 :=
  sound_called (k := 292) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 74659474) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_293 : RefSound 293 :=
  sound_called (k := 293) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 14052754) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b27_13) .of27_13
    (fg := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_294 : RefSound 294 :=
  sound_interior (k := 294) (x := 24537454645042) (y := 8349416423424) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12978) .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_295 : RefSound 295 :=
  sound_called (k := 295) (x := 62537266) (y := 56623104) (cx := 463762) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_296 : RefSound 296 :=
  sound_called (k := 296) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 604267282) (fy := 339738624)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_297 : RefSound 297 :=
  sound_called (k := 297) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 15291154) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_452) .of729_452
    (fg := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_298 : RefSound 298 :=
  sound_called (k := 298) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 115183378) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_383) .of729_383
    (fg := Row314FootRank.b729_383[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_299 : RefSound 299 :=
  sound_called (k := 299) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 173821330) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_110) .of729_110
    (fg := Row314FootRank.b729_110[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_300 : RefSound 300 :=
  sound_called (k := 300) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_301 : RefSound 301 :=
  sound_interior (k := 301) (x := 105097535794) (y := 82556485632) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_33970) .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_302 : RefSound 302 :=
  sound_called (k := 302) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 6461074) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_303 : RefSound 303 :=
  sound_interior (k := 303) (x := 899983786546) (y := 521838526464) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_30052) .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_304 : RefSound 304 :=
  sound_called (k := 304) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 106940818) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_101) .of243_101
    (fg := Row314FootRank.b243_101[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_305 : RefSound 305 :=
  sound_called (k := 305) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 54782866) (fy := 28311552)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_227) .of243_227
    (fg := Row314FootRank.b243_227[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_306 : RefSound 306 :=
  sound_called (k := 306) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 248678866) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_307 : RefSound 307 :=
  sound_interior (k := 307) (x := 390268223794) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_65202) .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_308 : RefSound 308 :=
  sound_called (k := 308) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 64965394) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_386) .of729_386
    (fg := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_309 : RefSound 309 :=
  sound_called (k := 309) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_310 : RefSound 310 :=
  sound_called (k := 310) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 203318290) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_84) .of243_84
    (fg := Row314FootRank.b243_84[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_311 : RefSound 311 :=
  sound_interior (k := 311) (x := 108214334002) (y := 73383542784) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_19684) .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_312 : RefSound 312 :=
  sound_called (k := 312) (x := 663498802) (y := 509607936) (cx := 546706) (cs := 419904) (fx := 486095698) (fy := 286654464)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_313 : RefSound 313 :=
  sound_interior (k := 313) (x := 364816564786) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_44722) .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_314 : RefSound 314 :=
  sound_called (k := 314) (x := 6549442354) (y := 4831838208) (cx := 569170) (cs := 419904) (fx := 968338) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨569170, 419904⟩) (gs := Row314JointCheap.book729_259) .of729_259
    (g := Row314JointCheap.book729_259[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_37) .of81_37
    (fg := Row314FootRank.b81_37[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_315 : RefSound 315 :=
  sound_called (k := 315) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 255429010) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_504) .of729_504
    (fg := Row314FootRank.b729_504[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_316 : RefSound 316 :=
  sound_called (k := 316) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 33715090) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_573) .of729_573
    (fg := Row314FootRank.b729_573[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_317 : RefSound 317 :=
  sound_interior (k := 317) (x := 816791565106) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_26596) .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_318 : RefSound 318 :=
  sound_called (k := 318) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 388114642) (fy := 226492416)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_520) .of729_520
    (fg := Row314FootRank.b729_520[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_319 : RefSound 319 :=
  sound_called (k := 319) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 14052754) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b27_13) .of27_13
    (fg := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_320 : RefSound 320 :=
  sound_called (k := 320) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 25041682) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_238) .of729_238
    (fg := Row314FootRank.b729_238[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_321 : RefSound 321 :=
  sound_called (k := 321) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 172785682) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_322 : RefSound 322 :=
  sound_called (k := 322) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 3191698) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_257) .of729_257
    (fg := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_323 : RefSound 323 :=
  sound_interior (k := 323) (x := 163956535858) (y := 57982058496) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_11442) .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_324 : RefSound 324 :=
  sound_called (k := 324) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 6842962) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_328) .of729_328
    (fg := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_325 : RefSound 325 :=
  sound_called (k := 325) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 26266510738) (fy := 19327352832)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_785) .of2187_785
    (fg := Row314FootRank.b2187_785[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_326 : RefSound 326 :=
  sound_called (k := 326) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 15829714) (fy := 14155776)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_86) .of729_86
    (fg := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_327 : RefSound 327 :=
  sound_called (k := 327) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 6461074) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_328 : RefSound 328 :=
  sound_called (k := 328) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_329 : RefSound 329 :=
  sound_called (k := 329) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 78504274) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_206) .of243_206
    (fg := Row314FootRank.b243_206[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_330 : RefSound 330 :=
  sound_called (k := 330) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_331 : RefSound 331 :=
  sound_called (k := 331) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 82396306) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_332 : RefSound 332 :=
  sound_called (k := 332) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 237506194) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b19683_11277) .of19683_11277
    (fg := Row314FootRank.b19683_11277[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_333 : RefSound 333 :=
  sound_called (k := 333) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 4527627922) (fy := 2415919104)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_637) .of729_637
    (fg := Row314FootRank.b729_637[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_334 : RefSound 334 :=
  sound_called (k := 334) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 50267602) (fy := 47775744)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b6561_342) .of6561_342
    (fg := Row314FootRank.b6561_342[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_335 : RefSound 335 :=
  sound_called (k := 335) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 4771506322) (fy := 3057647616)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_136) .of243_136
    (fg := Row314FootRank.b243_136[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_336 : RefSound 336 :=
  sound_called (k := 336) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 205568722) (fy := 169869312)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_153) .of729_153
    (fg := Row314FootRank.b729_153[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_337 : RefSound 337 :=
  sound_called (k := 337) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_338 : RefSound 338 :=
  sound_called (k := 338) (x := 62537266) (y := 56623104) (cx := 463762) (cs := 419904) (fx := 1189522) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_339 : RefSound 339 :=
  sound_called (k := 339) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 523699858) (fy := 301989888)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_535) .of729_535
    (fg := Row314FootRank.b729_535[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_340 : RefSound 340 :=
  sound_called (k := 340) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 114708178) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_126) .of243_126
    (fg := Row314FootRank.b243_126[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_341 : RefSound 341 :=
  sound_called (k := 341) (x := 22804217650) (y := 19327352832) (cx := 495442) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨495442, 419904⟩) (gs := Row314JointCheap.book729_131) .of729_131
    (g := Row314JointCheap.book729_131[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_342 : RefSound 342 :=
  sound_called (k := 342) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 6842962) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_328) .of729_328
    (fg := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_343 : RefSound 343 :=
  sound_called (k := 343) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 220350610) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_37) .of81_37
    (fg := Row314FootRank.b81_37[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_344 : RefSound 344 :=
  sound_called (k := 344) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 804191122) (fy := 452984832)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_565) .of729_565
    (fg := Row314FootRank.b729_565[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem refs_sound_3 : ∀ k, 230 ≤ k → k < 345 → RefSound k := by
  intro k h1 h2
  interval_cases k
  · exact ref_230
  · exact ref_231
  · exact ref_232
  · exact ref_233
  · exact ref_234
  · exact ref_235
  · exact ref_236
  · exact ref_237
  · exact ref_238
  · exact ref_239
  · exact ref_240
  · exact ref_241
  · exact ref_242
  · exact ref_243
  · exact ref_244
  · exact ref_245
  · exact ref_246
  · exact ref_247
  · exact ref_248
  · exact ref_249
  · exact ref_250
  · exact ref_251
  · exact ref_252
  · exact ref_253
  · exact ref_254
  · exact ref_255
  · exact ref_256
  · exact ref_257
  · exact ref_258
  · exact ref_259
  · exact ref_260
  · exact ref_261
  · exact ref_262
  · exact ref_263
  · exact ref_264
  · exact ref_265
  · exact ref_266
  · exact ref_267
  · exact ref_268
  · exact ref_269
  · exact ref_270
  · exact ref_271
  · exact ref_272
  · exact ref_273
  · exact ref_274
  · exact ref_275
  · exact ref_276
  · exact ref_277
  · exact ref_278
  · exact ref_279
  · exact ref_280
  · exact ref_281
  · exact ref_282
  · exact ref_283
  · exact ref_284
  · exact ref_285
  · exact ref_286
  · exact ref_287
  · exact ref_288
  · exact ref_289
  · exact ref_290
  · exact ref_291
  · exact ref_292
  · exact ref_293
  · exact ref_294
  · exact ref_295
  · exact ref_296
  · exact ref_297
  · exact ref_298
  · exact ref_299
  · exact ref_300
  · exact ref_301
  · exact ref_302
  · exact ref_303
  · exact ref_304
  · exact ref_305
  · exact ref_306
  · exact ref_307
  · exact ref_308
  · exact ref_309
  · exact ref_310
  · exact ref_311
  · exact ref_312
  · exact ref_313
  · exact ref_314
  · exact ref_315
  · exact ref_316
  · exact ref_317
  · exact ref_318
  · exact ref_319
  · exact ref_320
  · exact ref_321
  · exact ref_322
  · exact ref_323
  · exact ref_324
  · exact ref_325
  · exact ref_326
  · exact ref_327
  · exact ref_328
  · exact ref_329
  · exact ref_330
  · exact ref_331
  · exact ref_332
  · exact ref_333
  · exact ref_334
  · exact ref_335
  · exact ref_336
  · exact ref_337
  · exact ref_338
  · exact ref_339
  · exact ref_340
  · exact ref_341
  · exact ref_342
  · exact ref_343
  · exact ref_344

#print axioms refs_sound_3
end CollatzConjecture.R329RefSound
