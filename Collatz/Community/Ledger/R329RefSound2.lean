-- R=329 mod512 forest bridge: receipt soundness per catalogue reference
-- (part lean-9e4f7177dc4f; payload n-a00d1bf322, pool n-9cc7af5aae
-- translated; data R329ForestRefs / R329HelperIndex by ryansandford;
-- catalogue names per reference taken from the landed R201Receipts* files
-- via pool index, R329 helper = R201 helper + (s/4, 0)).  Verification /
-- formalization only, not a new mechanism.  No callback discharged alone.
import Collatz.Community.Ledger.R329RefSoundCore

namespace CollatzConjecture.R329RefSound
open R329Forest

theorem ref_115 : RefSound 115 :=
  sound_called (k := 115) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 6842962) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_328) .of729_328
    (fg := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_116 : RefSound 116 :=
  sound_called (k := 116) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 13989970) (fy := 10616832)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_77) .of243_77
    (fg := Row314FootRank.b243_77[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_117 : RefSound 117 :=
  sound_called (k := 117) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_118 : RefSound 118 :=
  sound_called (k := 118) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_119 : RefSound 119 :=
  sound_interior (k := 119) (x := 1902568252978) (y := 927712935936) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_6322) .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_120 : RefSound 120 :=
  sound_called (k := 120) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_121 : RefSound 121 :=
  sound_interior (k := 121) (x := 103722607666) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_28338) .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_122 : RefSound 122 :=
  sound_interior (k := 122) (x := 1107232325938) (y := 463856467968) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_16050) .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_123 : RefSound 123 :=
  sound_interior (k := 123) (x := 21848725810) (y := 9663676416) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_1202) .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_124 : RefSound 124 :=
  sound_interior (k := 124) (x := 38287104562) (y := 14495514624) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_26596) .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_125 : RefSound 125 :=
  sound_interior (k := 125) (x := 450715912498) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_113842) .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_126 : RefSound 126 :=
  sound_interior (k := 126) (x := 372895192882) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_17074) .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_127 : RefSound 127 :=
  sound_interior (k := 127) (x := 28728585010) (y := 10871635968) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_8882) .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_128 : RefSound 128 :=
  sound_called (k := 128) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 2016919954) (fy := 1207959552)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_488) .of729_488
    (fg := Row314FootRank.b729_488[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_129 : RefSound 129 :=
  sound_interior (k := 129) (x := 11506862386) (y := 9663676416) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_23730) .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_130 : RefSound 130 :=
  sound_called (k := 130) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 6842962) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_328) .of729_328
    (fg := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_131 : RefSound 131 :=
  sound_called (k := 131) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 269720722) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_573) .of729_573
    (fg := Row314FootRank.b729_573[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_132 : RefSound 132 :=
  sound_called (k := 132) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_133 : RefSound 133 :=
  sound_called (k := 133) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 70558354) (fy := 37748736)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_211) .of243_211
    (fg := Row314FootRank.b243_211[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_134 : RefSound 134 :=
  sound_called (k := 134) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 29069074) (fy := 21233664)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b19683_7263) .of19683_7263
    (fg := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_135 : RefSound 135 :=
  sound_called (k := 135) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 404809426) (fy := 301989888)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_248) .of729_248
    (fg := Row314FootRank.b729_248[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_136 : RefSound 136 :=
  sound_interior (k := 136) (x := 219230281522) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_34660) .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_137 : RefSound 137 :=
  sound_called (k := 137) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 62407378) (fy := 37748736)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_476) .of729_476
    (fg := Row314FootRank.b729_476[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_138 : RefSound 138 :=
  sound_interior (k := 138) (x := 57001789234) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_19684) .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_139 : RefSound 139 :=
  sound_called (k := 139) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 5246866) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_140 : RefSound 140 :=
  sound_interior (k := 140) (x := 1057137117490) (y := 1043677052928) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_178) .b13824_178Path
    (r := Row314JointInterior.b13824_178[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_141 : RefSound 141 :=
  sound_called (k := 141) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 2511367570) (fy := 1811939328)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_844) .of2187_844
    (fg := Row314FootRank.b2187_844[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_142 : RefSound 142 :=
  sound_called (k := 142) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 69940882) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_143 : RefSound 143 :=
  sound_interior (k := 143) (x := 438460563250) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_34660) .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_144 : RefSound 144 :=
  sound_called (k := 144) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 8742610) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_145 : RefSound 145 :=
  sound_direct (k := 145) (x := 524270490418) (y := 463856467968) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel) Row314DirectSupport.Donors.gate11

theorem ref_146 : RefSound 146 :=
  sound_called (k := 146) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_147 : RefSound 147 :=
  sound_called (k := 147) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 6186898) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_148 : RefSound 148 :=
  sound_called (k := 148) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 52219666) (fy := 28311552)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_205) .of243_205
    (fg := Row314FootRank.b243_205[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_149 : RefSound 149 :=
  sound_called (k := 149) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 43726546) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_150 : RefSound 150 :=
  sound_called (k := 150) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 12063705490) (fy := 7247757312)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_1453) .of2187_1453
    (fg := Row314FootRank.b2187_1453[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_151 : RefSound 151 :=
  sound_called (k := 151) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_152 : RefSound 152 :=
  sound_called (k := 152) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_153 : RefSound 153 :=
  sound_called (k := 153) (x := 436245663538) (y := 347892350976) (cx := 526546) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨526546, 419904⟩) (gs := Row314JointCheap.book729_185) .of729_185
    (g := Row314JointCheap.book729_185[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_154 : RefSound 154 :=
  sound_interior (k := 154) (x := 343182656818) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_27314) .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_155 : RefSound 155 :=
  sound_called (k := 155) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 43726546) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_156 : RefSound 156 :=
  sound_called (k := 156) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_157 : RefSound 157 :=
  sound_interior (k := 157) (x := 84373479730) (y := 48922361856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_30052) .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_158 : RefSound 158 :=
  sound_called (k := 158) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_159 : RefSound 159 :=
  sound_called (k := 159) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 169950034) (fy := 95551488)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_160 : RefSound 160 :=
  sound_interior (k := 160) (x := 2417379634) (y := 1019215872) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_46258) .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_161 : RefSound 161 :=
  sound_called (k := 161) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 220217554) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_334) .of729_334
    (fg := Row314FootRank.b729_334[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_162 : RefSound 162 :=
  sound_called (k := 162) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 453367954) (fy := 452984832)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_163 : RefSound 163 :=
  sound_called (k := 163) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 11581138) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_55) .of243_55
    (fg := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_164 : RefSound 164 :=
  sound_called (k := 164) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_165 : RefSound 165 :=
  sound_interior (k := 165) (x := 66665465650) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_30052) .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_166 : RefSound 166 :=
  sound_interior (k := 166) (x := 875980166194) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_103602) .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_167 : RefSound 167 :=
  sound_called (k := 167) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 2542414546) (fy := 1719926784)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_116) .of243_116
    (fg := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_168 : RefSound 168 :=
  sound_called (k := 168) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 15829714) (fy := 14155776)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_86) .of729_86
    (fg := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_169 : RefSound 169 :=
  sound_called (k := 169) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 6461074) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_170 : RefSound 170 :=
  sound_interior (k := 170) (x := 452624785714) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_115378) .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_171 : RefSound 171 :=
  sound_called (k := 171) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 95094802) (fy := 84934656)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_87) .of729_87
    (fg := Row314FootRank.b729_87[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_172 : RefSound 172 :=
  sound_interior (k := 172) (x := 32773088818) (y := 14495514624) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_1202) .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_173 : RefSound 173 :=
  sound_called (k := 173) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 4748050) (fy := 3538944)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_747) .of2187_747
    (fg := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_174 : RefSound 174 :=
  sound_called (k := 174) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 187843474) (fy := 113246208)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_480) .of729_480
    (fg := Row314FootRank.b729_480[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_175 : RefSound 175 :=
  sound_called (k := 175) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 64965394) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_386) .of729_386
    (fg := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_176 : RefSound 176 :=
  sound_called (k := 176) (x := 24366898) (y := 18874368) (cx := 542098) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨542098, 419904⟩) (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_177 : RefSound 177 :=
  sound_called (k := 177) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 159105682) (fy := 84934656)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_212) .of243_212
    (fg := Row314FootRank.b243_212[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_178 : RefSound 178 :=
  sound_interior (k := 178) (x := 371179480114) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_49842) .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_179 : RefSound 179 :=
  sound_interior (k := 179) (x := 5191311672370) (y := 2087354105856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_60594) .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_180 : RefSound 180 :=
  sound_called (k := 180) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 65222290) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_130) .of243_130
    (fg := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_181 : RefSound 181 :=
  sound_called (k := 181) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 1189522) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_182 : RefSound 182 :=
  sound_called (k := 182) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 14052754) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b27_13) .of27_13
    (fg := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_183 : RefSound 183 :=
  sound_called (k := 183) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 7471156114) (fy := 4831838208)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_398) .of729_398
    (fg := Row314FootRank.b729_398[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_184 : RefSound 184 :=
  sound_called (k := 184) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 54654418) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_209) .of729_209
    (fg := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_185 : RefSound 185 :=
  sound_called (k := 185) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_186 : RefSound 186 :=
  sound_called (k := 186) (x := 160966450) (y := 150994944) (cx := 447634) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨447634, 419904⟩) (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_187 : RefSound 187 :=
  sound_interior (k := 187) (x := 984046039858) (y := 347892350976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_103090) .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_188 : RefSound 188 :=
  sound_called (k := 188) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 164808082) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b6561_600) .of6561_600
    (fg := Row314FootRank.b6561_600[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_189 : RefSound 189 :=
  sound_called (k := 189) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 1896957586) (fy := 1811939328)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_34) .of729_34
    (fg := Row314FootRank.b729_34[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_190 : RefSound 190 :=
  sound_called (k := 190) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 6186898) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_191 : RefSound 191 :=
  sound_called (k := 191) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 3191698) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_257) .of729_257
    (fg := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_192 : RefSound 192 :=
  sound_interior (k := 192) (x := 72142889266) (y := 48922361856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_19684) .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_193 : RefSound 193 :=
  sound_called (k := 193) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 19888210) (fy := 10616832)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_212) .of243_212
    (fg := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_194 : RefSound 194 :=
  sound_called (k := 194) (x := 60271778098) (y := 38654705664) (cx := 5892562) (cs := 3779136) (fx := 1263250) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨5892562, 3779136⟩) (gs := Row314JointCheap.book6561_3669) .of6561_3669
    (g := Row314JointCheap.book6561_3669[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_195 : RefSound 195 :=
  sound_called (k := 195) (x := 3029483314) (y := 2415919104) (cx := 526546) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨526546, 419904⟩) (gs := Row314JointCheap.book729_185) .of729_185
    (g := Row314JointCheap.book729_185[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_196 : RefSound 196 :=
  sound_called (k := 196) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 26020460242) (fy := 16307453952)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_434) .of729_434
    (fg := Row314FootRank.b729_434[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_197 : RefSound 197 :=
  sound_called (k := 197) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 74659474) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_198 : RefSound 198 :=
  sound_called (k := 198) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_199 : RefSound 199 :=
  sound_called (k := 199) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 112713490) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b6561_3234) .of6561_3234
    (fg := Row314FootRank.b6561_3234[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_200 : RefSound 200 :=
  sound_called (k := 200) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 5246866) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_201 : RefSound 201 :=
  sound_called (k := 201) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 12808904338) (fy := 8153726976)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_416) .of729_416
    (fg := Row314FootRank.b729_416[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_202 : RefSound 202 :=
  sound_interior (k := 202) (x := 746176709170) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_51378) .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_203 : RefSound 203 :=
  sound_called (k := 203) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 35908498) (fy := 28311552)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_65) .of243_65
    (fg := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_204 : RefSound 204 :=
  sound_interior (k := 204) (x := 431490806578) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_10930) .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_205 : RefSound 205 :=
  sound_interior (k := 205) (x := 359079457330) (y := 130459631616) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_31204) .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_206 : RefSound 206 :=
  sound_interior (k := 206) (x := 174136494898) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_31410) .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_207 : RefSound 207 :=
  sound_called (k := 207) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 69940882) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_208 : RefSound 208 :=
  sound_interior (k := 208) (x := 1022393940274) (y := 347892350976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12978) .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_209 : RefSound 209 :=
  sound_called (k := 209) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 205568722) (fy := 169869312)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_153) .of729_153
    (fg := Row314FootRank.b729_153[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_210 : RefSound 210 :=
  sound_called (k := 210) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 3191698) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_257) .of729_257
    (fg := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_211 : RefSound 211 :=
  sound_called (k := 211) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_212 : RefSound 212 :=
  sound_called (k := 212) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 1206635410) (fy := 603979776)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_2182) .of2187_2182
    (fg := Row314FootRank.b2187_2182[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_213 : RefSound 213 :=
  sound_called (k := 213) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 64965394) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_386) .of729_386
    (fg := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_214 : RefSound 214 :=
  sound_interior (k := 214) (x := 8942697072946) (y := 3131031158784) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_35506) .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_215 : RefSound 215 :=
  sound_called (k := 215) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 1374120082) (fy := 1019215872)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_216 : RefSound 216 :=
  sound_interior (k := 216) (x := 20121068422450) (y := 7044820107264) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_35506) .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_217 : RefSound 217 :=
  sound_called (k := 217) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 810787474) (fy := 603979776)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_83) .of243_83
    (fg := Row314FootRank.b243_83[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_218 : RefSound 218 :=
  sound_called (k := 218) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 33715090) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_573) .of729_573
    (fg := Row314FootRank.b729_573[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_219 : RefSound 219 :=
  sound_called (k := 219) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 4748050) (fy := 3538944)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_747) .of2187_747
    (fg := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_220 : RefSound 220 :=
  sound_interior (k := 220) (x := 183584291122) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_15538) .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_221 : RefSound 221 :=
  sound_called (k := 221) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 523176850) (fy := 339738624)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_131) .of243_131
    (fg := Row314FootRank.b243_131[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_222 : RefSound 222 :=
  sound_interior (k := 222) (x := 19576613170) (y := 19327352832) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_178) .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_223 : RefSound 223 :=
  sound_interior (k := 223) (x := 401675307058) (y := 173946175488) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_4274) .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_224 : RefSound 224 :=
  sound_called (k := 224) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 41487634) (fy := 37748736)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_72) .of729_72
    (fg := Row314FootRank.b729_72[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_225 : RefSound 225 :=
  sound_called (k := 225) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 302133394) (fy := 169869312)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[25]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_226 : RefSound 226 :=
  sound_interior (k := 226) (x := 841234120498) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_29874) .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_227 : RefSound 227 :=
  sound_called (k := 227) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 15154066) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_147) .of243_147
    (fg := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_228 : RefSound 228 :=
  sound_interior (k := 228) (x := 33752424754) (y := 27518828544) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_9394) .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_229 : RefSound 229 :=
  sound_called (k := 229) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 15291154) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_452) .of729_452
    (fg := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem refs_sound_2 : ∀ k, 115 ≤ k → k < 230 → RefSound k := by
  intro k h1 h2
  interval_cases k
  · exact ref_115
  · exact ref_116
  · exact ref_117
  · exact ref_118
  · exact ref_119
  · exact ref_120
  · exact ref_121
  · exact ref_122
  · exact ref_123
  · exact ref_124
  · exact ref_125
  · exact ref_126
  · exact ref_127
  · exact ref_128
  · exact ref_129
  · exact ref_130
  · exact ref_131
  · exact ref_132
  · exact ref_133
  · exact ref_134
  · exact ref_135
  · exact ref_136
  · exact ref_137
  · exact ref_138
  · exact ref_139
  · exact ref_140
  · exact ref_141
  · exact ref_142
  · exact ref_143
  · exact ref_144
  · exact ref_145
  · exact ref_146
  · exact ref_147
  · exact ref_148
  · exact ref_149
  · exact ref_150
  · exact ref_151
  · exact ref_152
  · exact ref_153
  · exact ref_154
  · exact ref_155
  · exact ref_156
  · exact ref_157
  · exact ref_158
  · exact ref_159
  · exact ref_160
  · exact ref_161
  · exact ref_162
  · exact ref_163
  · exact ref_164
  · exact ref_165
  · exact ref_166
  · exact ref_167
  · exact ref_168
  · exact ref_169
  · exact ref_170
  · exact ref_171
  · exact ref_172
  · exact ref_173
  · exact ref_174
  · exact ref_175
  · exact ref_176
  · exact ref_177
  · exact ref_178
  · exact ref_179
  · exact ref_180
  · exact ref_181
  · exact ref_182
  · exact ref_183
  · exact ref_184
  · exact ref_185
  · exact ref_186
  · exact ref_187
  · exact ref_188
  · exact ref_189
  · exact ref_190
  · exact ref_191
  · exact ref_192
  · exact ref_193
  · exact ref_194
  · exact ref_195
  · exact ref_196
  · exact ref_197
  · exact ref_198
  · exact ref_199
  · exact ref_200
  · exact ref_201
  · exact ref_202
  · exact ref_203
  · exact ref_204
  · exact ref_205
  · exact ref_206
  · exact ref_207
  · exact ref_208
  · exact ref_209
  · exact ref_210
  · exact ref_211
  · exact ref_212
  · exact ref_213
  · exact ref_214
  · exact ref_215
  · exact ref_216
  · exact ref_217
  · exact ref_218
  · exact ref_219
  · exact ref_220
  · exact ref_221
  · exact ref_222
  · exact ref_223
  · exact ref_224
  · exact ref_225
  · exact ref_226
  · exact ref_227
  · exact ref_228
  · exact ref_229

#print axioms refs_sound_2
end CollatzConjecture.R329RefSound
