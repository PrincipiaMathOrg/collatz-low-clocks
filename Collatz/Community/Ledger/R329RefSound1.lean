-- R=329 mod512 forest bridge: receipt soundness per catalogue reference
-- (part lean-9e4f7177dc4f; payload n-a00d1bf322, pool n-9cc7af5aae
-- translated; data R329ForestRefs / R329HelperIndex by ryansandford;
-- catalogue names per reference taken from the landed R201Receipts* files
-- via pool index, R329 helper = R201 helper + (s/4, 0)).  Verification /
-- formalization only, not a new mechanism.  No callback discharged alone.
import Collatz.Community.Ledger.R329RefSoundCore

namespace CollatzConjecture.R329RefSound
open R329Forest

theorem ref_0 : RefSound 0 :=
  sound_interior (k := 0) (x := 110451958066) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_106674) .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_1 : RefSound 1 :=
  sound_interior (k := 1) (x := 908794612018) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12978) .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_2 : RefSound 2 :=
  sound_called (k := 2) (x := 614868274) (y := 603979776) (cx := 427474) (cs := 419904) (fx := 8965522) (fy := 8957952)
    (by decide +kernel)
    (caller := ⟨427474, 419904⟩) (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_3 : RefSound 3 :=
  sound_interior (k := 3) (x := 76329142066) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_40420) .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_4 : RefSound 4 :=
  sound_called (k := 4) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 1189522) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_5 : RefSound 5 :=
  sound_interior (k := 5) (x := 1579979314) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_12772) .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_6 : RefSound 6 :=
  sound_interior (k := 6) (x := 719066147122) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_13490) .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_7 : RefSound 7 :=
  sound_called (k := 7) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 1263250) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_8 : RefSound 8 :=
  sound_called (k := 8) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 1263250) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_9 : RefSound 9 :=
  sound_interior (k := 9) (x := 883229340466) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_35506) .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_10 : RefSound 10 :=
  sound_interior (k := 10) (x := 120591431218) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_23218) .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_11 : RefSound 11 :=
  sound_interior (k := 11) (x := 167455434034) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_20658) .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_12 : RefSound 12 :=
  sound_called (k := 12) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 1263250) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_13 : RefSound 13 :=
  sound_interior (k := 13) (x := 1620665650) (y := 603979776) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_28338) .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_14 : RefSound 14 :=
  sound_interior (k := 14) (x := 463603762) (y := 301989888) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_22194) .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_15 : RefSound 15 :=
  sound_interior (k := 15) (x := 3241331506) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_28338) .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_16 : RefSound 16 :=
  sound_interior (k := 16) (x := 35786434406194) (y := 12524124635136) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_106674) .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_17 : RefSound 17 :=
  sound_called (k := 17) (x := 16044850) (y := 28311552) (cx := 237970) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨237970, 419904⟩) (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_18 : RefSound 18 :=
  sound_interior (k := 18) (x := 2183959090) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_33508) .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_19 : RefSound 19 :=
  sound_interior (k := 19) (x := 7781610034) (y := 4831838208) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_75954) .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_20 : RefSound 20 :=
  sound_interior (k := 20) (x := 1277989426) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_2404) .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_21 : RefSound 21 :=
  sound_interior (k := 21) (x := 71887073842) (y := 24461180928) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12978) .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_22 : RefSound 22 :=
  sound_interior (k := 22) (x := 96604070194) (y := 48922361856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_40420) .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_23 : RefSound 23 :=
  sound_interior (k := 23) (x := 144906105394) (y := 73383542784) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_40420) .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_24 : RefSound 24 :=
  sound_interior (k := 24) (x := 75839007538) (y := 32614907904) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_13490) .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_25 : RefSound 25 :=
  sound_interior (k := 25) (x := 1662404914) (y := 603979776) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_31204) .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_26 : RefSound 26 :=
  sound_direct (k := 26) (x := 678889313074) (y := 463856467968) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel) Row314DirectSupport.Donors.gate9

theorem ref_27 : RefSound 27 :=
  sound_interior (k := 27) (x := 323264470834) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_3762) .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_28 : RefSound 28 :=
  sound_interior (k := 28) (x := 405539218738) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_77490) .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_29 : RefSound 29 :=
  sound_interior (k := 29) (x := 11157647410) (y := 4831838208) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_4274) .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_30 : RefSound 30 :=
  sound_interior (k := 30) (x := 832712347954) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_86194) .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_31 : RefSound 31 :=
  sound_called (k := 31) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_32 : RefSound 32 :=
  sound_interior (k := 32) (x := 1881969202) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_23140) .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_33 : RefSound 33 :=
  sound_called (k := 33) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 26812882) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_102) .of243_102
    (fg := Row314FootRank.b243_102[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_34 : RefSound 34 :=
  sound_interior (k := 34) (x := 13663044658) (y := 4831838208) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_11442) .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_35 : RefSound 35 :=
  sound_interior (k := 35) (x := 571723570) (y := 301989888) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_37042) .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_36 : RefSound 36 :=
  sound_interior (k := 36) (x := 43697451826) (y := 19327352832) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_1202) .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_37 : RefSound 37 :=
  sound_interior (k := 37) (x := 93701016370) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_17586) .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_38 : RefSound 38 :=
  sound_interior (k := 38) (x := 105154264882) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_29874) .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_39 : RefSound 39 :=
  sound_interior (k := 39) (x := 1360415026) (y := 603979776) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_10468) .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_40 : RefSound 40 :=
  sound_called (k := 40) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 172785682) (fy := 150994944)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_41 : RefSound 41 :=
  sound_interior (k := 41) (x := 3047461426) (y := 1207959552) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_21682) .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_42 : RefSound 42 :=
  sound_called (k := 42) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 30142162) (fy := 18874368)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_435) .of729_435
    (fg := Row314FootRank.b729_435[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_43 : RefSound 43 :=
  sound_called (k := 43) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 163672083154) (fy := 97844723712)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b19683_13242) .of19683_13242
    (fg := Row314FootRank.b19683_13242[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_44 : RefSound 44 :=
  sound_called (k := 44) (x := 36643553074) (y := 19327352832) (cx := 796114) (cs := 419904) (fx := 111826) (fy := 82944)
    (by decide +kernel)
    (caller := ⟨796114, 419904⟩) (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_45 : RefSound 45 :=
  sound_interior (k := 45) (x := 897341361202) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12466) .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_46 : RefSound 46 :=
  sound_interior (k := 46) (x := 831932722) (y := 339738624) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_18610) .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_47 : RefSound 47 :=
  sound_interior (k := 47) (x := 129218978098) (y := 48922361856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_26596) .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_48 : RefSound 48 :=
  sound_interior (k := 48) (x := 1502115634) (y := 603979776) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_60594) .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_49 : RefSound 49 :=
  sound_called (k := 49) (x := 25482034) (y := 28311552) (cx := 377938) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨377938, 419904⟩) (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_50 : RefSound 50 :=
  sound_called (k := 50) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 1189522) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_51 : RefSound 51 :=
  sound_interior (k := 51) (x := 267548663602) (y := 130459631616) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_6322) .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_52 : RefSound 52 :=
  sound_interior (k := 52) (x := 1209420082) (y := 603979776) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_100) .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_53 : RefSound 53 :=
  sound_interior (k := 53) (x := 951284132146) (y := 463856467968) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_6322) .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_54 : RefSound 54 :=
  sound_called (k := 54) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 19888210) (fy := 10616832)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_212) .of243_212
    (fg := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_55 : RefSound 55 :=
  sound_interior (k := 55) (x := 2444688561970) (y := 927712935936) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_79026) .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_56 : RefSound 56 :=
  sound_called (k := 56) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 10200466) (fy := 7077888)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_107) .of243_107
    (fg := Row314FootRank.b243_107[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_57 : RefSound 57 :=
  sound_called (k := 57) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 1263250) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_58 : RefSound 58 :=
  sound_interior (k := 58) (x := 5561070130) (y := 2415919104) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_37554) .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_59 : RefSound 59 :=
  sound_floor127 (k := 59) (fx := 2588950162) (fy := 1811939328)
    (by decide +kernel)
    (fgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_60 : RefSound 60 :=
  sound_called (k := 60) (x := 153441063730) (y := 77309411328) (cx := 22502098) (cs := 11337408) (fx := 6461074) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨22502098, 11337408⟩) (gs := Row314JointCheap.book19683_19383) .of19683_19383
    (g := Row314JointCheap.book19683_19383[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_61 : RefSound 61 :=
  sound_called (k := 61) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_62 : RefSound 62 :=
  sound_called (k := 62) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_63 : RefSound 63 :=
  sound_called (k := 63) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 2584594) (fy := 2359296)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_64 : RefSound 64 :=
  sound_called (k := 64) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 44981650) (fy := 26873856)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_65 : RefSound 65 :=
  sound_called (k := 65) (x := 55480114) (y := 113246208) (cx := 205714) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨205714, 419904⟩) (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_66 : RefSound 66 :=
  sound_interior (k := 66) (x := 21152772658) (y := 8153726976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_2738) .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_67 : RefSound 67 :=
  sound_called (k := 67) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_68 : RefSound 68 :=
  sound_interior (k := 68) (x := 41255262514) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_8370) .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_69 : RefSound 69 :=
  sound_interior (k := 69) (x := 629058417202) (y := 220150628352) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_106674) .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_70 : RefSound 70 :=
  sound_interior (k := 70) (x := 817168637746) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_8882) .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_71 : RefSound 71 :=
  sound_called (k := 71) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_72 : RefSound 72 :=
  sound_called (k := 72) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 69940882) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_73 : RefSound 73 :=
  sound_interior (k := 73) (x := 16721791282) (y := 8153726976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_6322) .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_74 : RefSound 74 :=
  sound_interior (k := 74) (x := 67806581554) (y := 28991029248) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_42162) .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_75 : RefSound 75 :=
  sound_interior (k := 75) (x := 91204141618) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_44722) .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_76 : RefSound 76 :=
  sound_called (k := 76) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_77 : RefSound 77 :=
  sound_interior (k := 77) (x := 56485589554) (y := 24461180928) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_4274) .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_78 : RefSound 78 :=
  sound_called (k := 78) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 6503122) (fy := 5308416)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_79 : RefSound 79 :=
  sound_called (k := 79) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 1287442) (fy := 1179648)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_80 : RefSound 80 :=
  sound_called (k := 80) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 6186898) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_81 : RefSound 81 :=
  sound_called (k := 81) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 15291154) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_452) .of729_452
    (fg := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_82 : RefSound 82 :=
  sound_interior (k := 82) (x := 658577626930) (y := 260919263232) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_65202) .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_83 : RefSound 83 :=
  sound_interior (k := 83) (x := 34422054706) (y := 14495514624) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_15538) .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_84 : RefSound 84 :=
  sound_interior (k := 84) (x := 6913073458) (y := 3057647616) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_1202) .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_85 : RefSound 85 :=
  sound_called (k := 85) (x := 338088754) (y := 301989888) (cx := 470098) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨470098, 419904⟩) (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_86 : RefSound 86 :=
  sound_interior (k := 86) (x := 3677258870578) (y := 1391569403904) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_8882) .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_87 : RefSound 87 :=
  sound_called (k := 87) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 69004882) (fy := 37748736)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_201) .of243_201
    (fg := Row314FootRank.b243_201[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_88 : RefSound 88 :=
  sound_called (k := 88) (x := 786368818) (y := 603979776) (cx := 546706) (cs := 419904) (fx := 486095698) (fy := 286654464)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_89 : RefSound 89 :=
  sound_called (k := 89) (x := 786368818) (y := 603979776) (cx := 546706) (cs := 419904) (fx := 1189522) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_90 : RefSound 90 :=
  sound_interior (k := 90) (x := 153996733234) (y := 77309411328) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_41138) .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_91 : RefSound 91 :=
  sound_interior (k := 91) (x := 39153226546) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_178) .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_92 : RefSound 92 :=
  sound_interior (k := 92) (x := 3134396224306) (y := 1391569403904) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_10468) .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_93 : RefSound 93 :=
  sound_called (k := 93) (x := 93228850) (y := 113246208) (cx := 345682) (cs := 419904) (fx := 8305383250) (fy := 4831838208)
    (by decide +kernel)
    (caller := ⟨345682, 419904⟩) (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b2187_1572) .of2187_1572
    (fg := Row314FootRank.b2187_1572[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_94 : RefSound 94 :=
  sound_called (k := 94) (x := 5211442) (y := 4718592) (cx := 463762) (cs := 419904) (fx := 1796310226) (fy := 1358954496)
    (by decide +kernel)
    (caller := ⟨463762, 419904⟩) (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_78) .of243_78
    (fg := Row314FootRank.b243_78[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_95 : RefSound 95 :=
  sound_called (k := 95) (x := 160966450) (y := 150994944) (cx := 447634) (cs := 419904) (fx := 820882) (fy := 663552)
    (by decide +kernel)
    (caller := ⟨447634, 419904⟩) (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_19) .of81_19
    (fg := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_96 : RefSound 96 :=
  sound_called (k := 96) (x := 130977586) (y := 113246208) (cx := 485650) (cs := 419904) (fx := 198802) (fy := 147456)
    (by decide +kernel)
    (caller := ⟨485650, 419904⟩) (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_97 : RefSound 97 :=
  sound_interior (k := 97) (x := 9037378086706) (y := 4174708211712) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_6834) .b41472_6834Path
    (r := Row314JointInterior.b41472_6834[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_98 : RefSound 98 :=
  sound_called (k := 98) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 149815954) (fy := 75497472)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_239) .of243_239
    (fg := Row314FootRank.b243_239[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_99 : RefSound 99 :=
  sound_interior (k := 99) (x := 47410813234) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_9394) .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_100 : RefSound 100 :=
  sound_interior (k := 100) (x := 901431825202) (y := 309237645312) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_113842) .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_101 : RefSound 101 :=
  sound_called (k := 101) (x := 34919218) (y := 28311552) (cx := 517906) (cs := 419904) (fx := 5246866) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨517906, 419904⟩) (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_102 : RefSound 102 :=
  sound_interior (k := 102) (x := 23063578930) (y := 8153726976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_103090) .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_103 : RefSound 103 :=
  sound_interior (k := 103) (x := 44913938482) (y := 38654705664) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b124416_20146) .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_104 : RefSound 104 :=
  sound_interior (k := 104) (x := 378621828658) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_18610) .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_105 : RefSound 105 :=
  sound_called (k := 105) (x := 3957645106) (y := 3623878656) (cx := 458578) (cs := 419904) (fx := 8750098) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨458578, 419904⟩) (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_106 : RefSound 106 :=
  sound_interior (k := 106) (x := 50139905842) (y := 19327352832) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b4608_2738) .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_107 : RefSound 107 :=
  sound_interior (k := 107) (x := 315628964146) (y := 154618822656) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_1714) .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_108 : RefSound 108 :=
  sound_called (k := 108) (x := 42416434) (y := 37748736) (cx := 471826) (cs := 419904) (fx := 67936402) (fy := 42467328)
    (by decide +kernel)
    (caller := ⟨471826, 419904⟩) (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b729_437) .of729_437
    (fg := Row314FootRank.b729_437[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_109 : RefSound 109 :=
  sound_called (k := 109) (x := 8266546) (y := 4718592) (cx := 735634) (cs := 419904) (fx := 5246866) (fy := 4718592)
    (by decide +kernel)
    (caller := ⟨735634, 419904⟩) (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem ref_110 : RefSound 110 :=
  sound_interior (k := 110) (x := 23660367922) (y := 8153726976) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b13824_12466) .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_111 : RefSound 111 :=
  sound_interior (k := 111) (x := 10578587141170) (y := 4696546738176) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_10468) .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_112 : RefSound 112 :=
  sound_interior (k := 112) (x := 4701594288178) (y := 2087354105856) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_10468) .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_113 : RefSound 113 :=
  sound_interior (k := 113) (x := 2089597482802) (y := 927712935936) (a := 0) (b := 0) (c := 0) (d := 0)
    (by decide +kernel)
    (rs := Row314JointInterior.b41472_10468) .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel)) (by decide +kernel)

theorem ref_114 : RefSound 114 :=
  sound_called (k := 114) (x := 12287026) (y := 9437184) (cx := 546706) (cs := 419904) (fx := 14052754) (fy := 9437184)
    (by decide +kernel)
    (caller := ⟨546706, 419904⟩) (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (fgs := Row314FootRank.b27_13) .of27_13
    (fg := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)

theorem refs_sound_1 : ∀ k, 0 ≤ k → k < 115 → RefSound k := by
  intro k h1 h2
  interval_cases k
  · exact ref_0
  · exact ref_1
  · exact ref_2
  · exact ref_3
  · exact ref_4
  · exact ref_5
  · exact ref_6
  · exact ref_7
  · exact ref_8
  · exact ref_9
  · exact ref_10
  · exact ref_11
  · exact ref_12
  · exact ref_13
  · exact ref_14
  · exact ref_15
  · exact ref_16
  · exact ref_17
  · exact ref_18
  · exact ref_19
  · exact ref_20
  · exact ref_21
  · exact ref_22
  · exact ref_23
  · exact ref_24
  · exact ref_25
  · exact ref_26
  · exact ref_27
  · exact ref_28
  · exact ref_29
  · exact ref_30
  · exact ref_31
  · exact ref_32
  · exact ref_33
  · exact ref_34
  · exact ref_35
  · exact ref_36
  · exact ref_37
  · exact ref_38
  · exact ref_39
  · exact ref_40
  · exact ref_41
  · exact ref_42
  · exact ref_43
  · exact ref_44
  · exact ref_45
  · exact ref_46
  · exact ref_47
  · exact ref_48
  · exact ref_49
  · exact ref_50
  · exact ref_51
  · exact ref_52
  · exact ref_53
  · exact ref_54
  · exact ref_55
  · exact ref_56
  · exact ref_57
  · exact ref_58
  · exact ref_59
  · exact ref_60
  · exact ref_61
  · exact ref_62
  · exact ref_63
  · exact ref_64
  · exact ref_65
  · exact ref_66
  · exact ref_67
  · exact ref_68
  · exact ref_69
  · exact ref_70
  · exact ref_71
  · exact ref_72
  · exact ref_73
  · exact ref_74
  · exact ref_75
  · exact ref_76
  · exact ref_77
  · exact ref_78
  · exact ref_79
  · exact ref_80
  · exact ref_81
  · exact ref_82
  · exact ref_83
  · exact ref_84
  · exact ref_85
  · exact ref_86
  · exact ref_87
  · exact ref_88
  · exact ref_89
  · exact ref_90
  · exact ref_91
  · exact ref_92
  · exact ref_93
  · exact ref_94
  · exact ref_95
  · exact ref_96
  · exact ref_97
  · exact ref_98
  · exact ref_99
  · exact ref_100
  · exact ref_101
  · exact ref_102
  · exact ref_103
  · exact ref_104
  · exact ref_105
  · exact ref_106
  · exact ref_107
  · exact ref_108
  · exact ref_109
  · exact ref_110
  · exact ref_111
  · exact ref_112
  · exact ref_113
  · exact ref_114

#print axioms refs_sound_1
end CollatzConjecture.R329RefSound
