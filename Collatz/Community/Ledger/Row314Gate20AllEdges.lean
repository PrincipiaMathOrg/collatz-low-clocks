import Collatz.Community.Ledger.Row314Gate20EdgePack00
import Collatz.Community.Ledger.Row314Gate20EdgePack01
import Collatz.Community.Ledger.Row314Gate20EdgePack02
import Collatz.Community.Ledger.Row314Gate20EdgePack03
import Collatz.Community.Ledger.Row314Gate20EdgePack04
import Collatz.Community.Ledger.Row314Gate20EdgePack05
import Collatz.Community.Ledger.Row314Gate20EdgePack06
import Collatz.Community.Ledger.Row314Gate20EdgePack07

namespace CollatzConjecture.Row314Gate20Edges
open Axis40FactoryWitness (edgesOk edgesOk_append)
open Row314Gate20Table (G CS)
open Row314Gate20Helpers (X E J)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 8192

private def m0 := es0 ++ es1
private theorem m0len : m0.length = 1024 := by simp only [m0,List.length_append,length0,length1]
private theorem m0ok : edgesOk G CS 14457 X E J 0 m0 = true :=
  edgesOk_append _ _ 0 512 (by rw [length0]) ok0 ok1
private def m1 := es2 ++ es3
private theorem m1len : m1.length = 1024 := by simp only [m1,List.length_append,length2,length3]
private theorem m1ok : edgesOk G CS 14457 X E J 1024 m1 = true :=
  edgesOk_append _ _ 1024 1536 (by rw [length2]) ok2 ok3
private def m2 := es4 ++ es5
private theorem m2len : m2.length = 1024 := by simp only [m2,List.length_append,length4,length5]
private theorem m2ok : edgesOk G CS 14457 X E J 2048 m2 = true :=
  edgesOk_append _ _ 2048 2560 (by rw [length4]) ok4 ok5
private def m3 := es6 ++ es7
private theorem m3len : m3.length = 1024 := by simp only [m3,List.length_append,length6,length7]
private theorem m3ok : edgesOk G CS 14457 X E J 3072 m3 = true :=
  edgesOk_append _ _ 3072 3584 (by rw [length6]) ok6 ok7
private def m4 := es8 ++ es9
private theorem m4len : m4.length = 1024 := by simp only [m4,List.length_append,length8,length9]
private theorem m4ok : edgesOk G CS 14457 X E J 4096 m4 = true :=
  edgesOk_append _ _ 4096 4608 (by rw [length8]) ok8 ok9
private def m5 := es10 ++ es11
private theorem m5len : m5.length = 1024 := by simp only [m5,List.length_append,length10,length11]
private theorem m5ok : edgesOk G CS 14457 X E J 5120 m5 = true :=
  edgesOk_append _ _ 5120 5632 (by rw [length10]) ok10 ok11
private def m6 := es12 ++ es13
private theorem m6len : m6.length = 1024 := by simp only [m6,List.length_append,length12,length13]
private theorem m6ok : edgesOk G CS 14457 X E J 6144 m6 = true :=
  edgesOk_append _ _ 6144 6656 (by rw [length12]) ok12 ok13
private def m7 := es14 ++ es15
private theorem m7len : m7.length = 1024 := by simp only [m7,List.length_append,length14,length15]
private theorem m7ok : edgesOk G CS 14457 X E J 7168 m7 = true :=
  edgesOk_append _ _ 7168 7680 (by rw [length14]) ok14 ok15
private def m8 := es16 ++ es17
private theorem m8len : m8.length = 1024 := by simp only [m8,List.length_append,length16,length17]
private theorem m8ok : edgesOk G CS 14457 X E J 8192 m8 = true :=
  edgesOk_append _ _ 8192 8704 (by rw [length16]) ok16 ok17
private def m9 := es18 ++ es19
private theorem m9len : m9.length = 1024 := by simp only [m9,List.length_append,length18,length19]
private theorem m9ok : edgesOk G CS 14457 X E J 9216 m9 = true :=
  edgesOk_append _ _ 9216 9728 (by rw [length18]) ok18 ok19
private def m10 := es20 ++ es21
private theorem m10len : m10.length = 1024 := by simp only [m10,List.length_append,length20,length21]
private theorem m10ok : edgesOk G CS 14457 X E J 10240 m10 = true :=
  edgesOk_append _ _ 10240 10752 (by rw [length20]) ok20 ok21
private def m11 := es22 ++ es23
private theorem m11len : m11.length = 1024 := by simp only [m11,List.length_append,length22,length23]
private theorem m11ok : edgesOk G CS 14457 X E J 11264 m11 = true :=
  edgesOk_append _ _ 11264 11776 (by rw [length22]) ok22 ok23
private def m12 := es24 ++ es25
private theorem m12len : m12.length = 1024 := by simp only [m12,List.length_append,length24,length25]
private theorem m12ok : edgesOk G CS 14457 X E J 12288 m12 = true :=
  edgesOk_append _ _ 12288 12800 (by rw [length24]) ok24 ok25
private def m13 := es26 ++ es27
private theorem m13len : m13.length = 1024 := by simp only [m13,List.length_append,length26,length27]
private theorem m13ok : edgesOk G CS 14457 X E J 13312 m13 = true :=
  edgesOk_append _ _ 13312 13824 (by rw [length26]) ok26 ok27
private def m14 := es28 ++ es29
private theorem m14len : m14.length = 1024 := by simp only [m14,List.length_append,length28,length29]
private theorem m14ok : edgesOk G CS 14457 X E J 14336 m14 = true :=
  edgesOk_append _ _ 14336 14848 (by rw [length28]) ok28 ok29
private def m15 := es30 ++ es31
private theorem m15len : m15.length = 1024 := by simp only [m15,List.length_append,length30,length31]
private theorem m15ok : edgesOk G CS 14457 X E J 15360 m15 = true :=
  edgesOk_append _ _ 15360 15872 (by rw [length30]) ok30 ok31
private def m16 := es32 ++ es33
private theorem m16len : m16.length = 1024 := by simp only [m16,List.length_append,length32,length33]
private theorem m16ok : edgesOk G CS 14457 X E J 16384 m16 = true :=
  edgesOk_append _ _ 16384 16896 (by rw [length32]) ok32 ok33
private def m17 := es34 ++ es35
private theorem m17len : m17.length = 1024 := by simp only [m17,List.length_append,length34,length35]
private theorem m17ok : edgesOk G CS 14457 X E J 17408 m17 = true :=
  edgesOk_append _ _ 17408 17920 (by rw [length34]) ok34 ok35
private def m18 := es36 ++ es37
private theorem m18len : m18.length = 1024 := by simp only [m18,List.length_append,length36,length37]
private theorem m18ok : edgesOk G CS 14457 X E J 18432 m18 = true :=
  edgesOk_append _ _ 18432 18944 (by rw [length36]) ok36 ok37
private def m19 := es38 ++ es39
private theorem m19len : m19.length = 1024 := by simp only [m19,List.length_append,length38,length39]
private theorem m19ok : edgesOk G CS 14457 X E J 19456 m19 = true :=
  edgesOk_append _ _ 19456 19968 (by rw [length38]) ok38 ok39
private def m20 := es40 ++ es41
private theorem m20len : m20.length = 1024 := by simp only [m20,List.length_append,length40,length41]
private theorem m20ok : edgesOk G CS 14457 X E J 20480 m20 = true :=
  edgesOk_append _ _ 20480 20992 (by rw [length40]) ok40 ok41
private def m21 := es42 ++ es43
private theorem m21len : m21.length = 1024 := by simp only [m21,List.length_append,length42,length43]
private theorem m21ok : edgesOk G CS 14457 X E J 21504 m21 = true :=
  edgesOk_append _ _ 21504 22016 (by rw [length42]) ok42 ok43
private def m22 := es44 ++ es45
private theorem m22len : m22.length = 1024 := by simp only [m22,List.length_append,length44,length45]
private theorem m22ok : edgesOk G CS 14457 X E J 22528 m22 = true :=
  edgesOk_append _ _ 22528 23040 (by rw [length44]) ok44 ok45
private def m23 := es46 ++ es47
private theorem m23len : m23.length = 1024 := by simp only [m23,List.length_append,length46,length47]
private theorem m23ok : edgesOk G CS 14457 X E J 23552 m23 = true :=
  edgesOk_append _ _ 23552 24064 (by rw [length46]) ok46 ok47
private def m24 := es48 ++ es49
private theorem m24len : m24.length = 1024 := by simp only [m24,List.length_append,length48,length49]
private theorem m24ok : edgesOk G CS 14457 X E J 24576 m24 = true :=
  edgesOk_append _ _ 24576 25088 (by rw [length48]) ok48 ok49
private def m25 := es50 ++ es51
private theorem m25len : m25.length = 1024 := by simp only [m25,List.length_append,length50,length51]
private theorem m25ok : edgesOk G CS 14457 X E J 25600 m25 = true :=
  edgesOk_append _ _ 25600 26112 (by rw [length50]) ok50 ok51
private def m26 := es52 ++ es53
private theorem m26len : m26.length = 1024 := by simp only [m26,List.length_append,length52,length53]
private theorem m26ok : edgesOk G CS 14457 X E J 26624 m26 = true :=
  edgesOk_append _ _ 26624 27136 (by rw [length52]) ok52 ok53
private def m27 := es54 ++ es55
private theorem m27len : m27.length = 1024 := by simp only [m27,List.length_append,length54,length55]
private theorem m27ok : edgesOk G CS 14457 X E J 27648 m27 = true :=
  edgesOk_append _ _ 27648 28160 (by rw [length54]) ok54 ok55
private def m28 := es56 ++ es57
private theorem m28len : m28.length = 1024 := by simp only [m28,List.length_append,length56,length57]
private theorem m28ok : edgesOk G CS 14457 X E J 28672 m28 = true :=
  edgesOk_append _ _ 28672 29184 (by rw [length56]) ok56 ok57
private def m29 := es58 ++ es59
private theorem m29len : m29.length = 1024 := by simp only [m29,List.length_append,length58,length59]
private theorem m29ok : edgesOk G CS 14457 X E J 29696 m29 = true :=
  edgesOk_append _ _ 29696 30208 (by rw [length58]) ok58 ok59
private def m30 := es60 ++ es61
private theorem m30len : m30.length = 1024 := by simp only [m30,List.length_append,length60,length61]
private theorem m30ok : edgesOk G CS 14457 X E J 30720 m30 = true :=
  edgesOk_append _ _ 30720 31232 (by rw [length60]) ok60 ok61
private def m31 := es62 ++ es63
private theorem m31len : m31.length = 1024 := by simp only [m31,List.length_append,length62,length63]
private theorem m31ok : edgesOk G CS 14457 X E J 31744 m31 = true :=
  edgesOk_append _ _ 31744 32256 (by rw [length62]) ok62 ok63
private def m32 := m0 ++ m1
private theorem m32len : m32.length = 2048 := by simp only [m32,List.length_append,m0len,m1len]
private theorem m32ok : edgesOk G CS 14457 X E J 0 m32 = true :=
  edgesOk_append _ _ 0 1024 (by rw [m0len]) m0ok m1ok
private def m33 := m2 ++ m3
private theorem m33len : m33.length = 2048 := by simp only [m33,List.length_append,m2len,m3len]
private theorem m33ok : edgesOk G CS 14457 X E J 2048 m33 = true :=
  edgesOk_append _ _ 2048 3072 (by rw [m2len]) m2ok m3ok
private def m34 := m4 ++ m5
private theorem m34len : m34.length = 2048 := by simp only [m34,List.length_append,m4len,m5len]
private theorem m34ok : edgesOk G CS 14457 X E J 4096 m34 = true :=
  edgesOk_append _ _ 4096 5120 (by rw [m4len]) m4ok m5ok
private def m35 := m6 ++ m7
private theorem m35len : m35.length = 2048 := by simp only [m35,List.length_append,m6len,m7len]
private theorem m35ok : edgesOk G CS 14457 X E J 6144 m35 = true :=
  edgesOk_append _ _ 6144 7168 (by rw [m6len]) m6ok m7ok
private def m36 := m8 ++ m9
private theorem m36len : m36.length = 2048 := by simp only [m36,List.length_append,m8len,m9len]
private theorem m36ok : edgesOk G CS 14457 X E J 8192 m36 = true :=
  edgesOk_append _ _ 8192 9216 (by rw [m8len]) m8ok m9ok
private def m37 := m10 ++ m11
private theorem m37len : m37.length = 2048 := by simp only [m37,List.length_append,m10len,m11len]
private theorem m37ok : edgesOk G CS 14457 X E J 10240 m37 = true :=
  edgesOk_append _ _ 10240 11264 (by rw [m10len]) m10ok m11ok
private def m38 := m12 ++ m13
private theorem m38len : m38.length = 2048 := by simp only [m38,List.length_append,m12len,m13len]
private theorem m38ok : edgesOk G CS 14457 X E J 12288 m38 = true :=
  edgesOk_append _ _ 12288 13312 (by rw [m12len]) m12ok m13ok
private def m39 := m14 ++ m15
private theorem m39len : m39.length = 2048 := by simp only [m39,List.length_append,m14len,m15len]
private theorem m39ok : edgesOk G CS 14457 X E J 14336 m39 = true :=
  edgesOk_append _ _ 14336 15360 (by rw [m14len]) m14ok m15ok
private def m40 := m16 ++ m17
private theorem m40len : m40.length = 2048 := by simp only [m40,List.length_append,m16len,m17len]
private theorem m40ok : edgesOk G CS 14457 X E J 16384 m40 = true :=
  edgesOk_append _ _ 16384 17408 (by rw [m16len]) m16ok m17ok
private def m41 := m18 ++ m19
private theorem m41len : m41.length = 2048 := by simp only [m41,List.length_append,m18len,m19len]
private theorem m41ok : edgesOk G CS 14457 X E J 18432 m41 = true :=
  edgesOk_append _ _ 18432 19456 (by rw [m18len]) m18ok m19ok
private def m42 := m20 ++ m21
private theorem m42len : m42.length = 2048 := by simp only [m42,List.length_append,m20len,m21len]
private theorem m42ok : edgesOk G CS 14457 X E J 20480 m42 = true :=
  edgesOk_append _ _ 20480 21504 (by rw [m20len]) m20ok m21ok
private def m43 := m22 ++ m23
private theorem m43len : m43.length = 2048 := by simp only [m43,List.length_append,m22len,m23len]
private theorem m43ok : edgesOk G CS 14457 X E J 22528 m43 = true :=
  edgesOk_append _ _ 22528 23552 (by rw [m22len]) m22ok m23ok
private def m44 := m24 ++ m25
private theorem m44len : m44.length = 2048 := by simp only [m44,List.length_append,m24len,m25len]
private theorem m44ok : edgesOk G CS 14457 X E J 24576 m44 = true :=
  edgesOk_append _ _ 24576 25600 (by rw [m24len]) m24ok m25ok
private def m45 := m26 ++ m27
private theorem m45len : m45.length = 2048 := by simp only [m45,List.length_append,m26len,m27len]
private theorem m45ok : edgesOk G CS 14457 X E J 26624 m45 = true :=
  edgesOk_append _ _ 26624 27648 (by rw [m26len]) m26ok m27ok
private def m46 := m28 ++ m29
private theorem m46len : m46.length = 2048 := by simp only [m46,List.length_append,m28len,m29len]
private theorem m46ok : edgesOk G CS 14457 X E J 28672 m46 = true :=
  edgesOk_append _ _ 28672 29696 (by rw [m28len]) m28ok m29ok
private def m47 := m30 ++ m31
private theorem m47len : m47.length = 2048 := by simp only [m47,List.length_append,m30len,m31len]
private theorem m47ok : edgesOk G CS 14457 X E J 30720 m47 = true :=
  edgesOk_append _ _ 30720 31744 (by rw [m30len]) m30ok m31ok
private def m48 := m32 ++ m33
private theorem m48len : m48.length = 4096 := by simp only [m48,List.length_append,m32len,m33len]
private theorem m48ok : edgesOk G CS 14457 X E J 0 m48 = true :=
  edgesOk_append _ _ 0 2048 (by rw [m32len]) m32ok m33ok
private def m49 := m34 ++ m35
private theorem m49len : m49.length = 4096 := by simp only [m49,List.length_append,m34len,m35len]
private theorem m49ok : edgesOk G CS 14457 X E J 4096 m49 = true :=
  edgesOk_append _ _ 4096 6144 (by rw [m34len]) m34ok m35ok
private def m50 := m36 ++ m37
private theorem m50len : m50.length = 4096 := by simp only [m50,List.length_append,m36len,m37len]
private theorem m50ok : edgesOk G CS 14457 X E J 8192 m50 = true :=
  edgesOk_append _ _ 8192 10240 (by rw [m36len]) m36ok m37ok
private def m51 := m38 ++ m39
private theorem m51len : m51.length = 4096 := by simp only [m51,List.length_append,m38len,m39len]
private theorem m51ok : edgesOk G CS 14457 X E J 12288 m51 = true :=
  edgesOk_append _ _ 12288 14336 (by rw [m38len]) m38ok m39ok
private def m52 := m40 ++ m41
private theorem m52len : m52.length = 4096 := by simp only [m52,List.length_append,m40len,m41len]
private theorem m52ok : edgesOk G CS 14457 X E J 16384 m52 = true :=
  edgesOk_append _ _ 16384 18432 (by rw [m40len]) m40ok m41ok
private def m53 := m42 ++ m43
private theorem m53len : m53.length = 4096 := by simp only [m53,List.length_append,m42len,m43len]
private theorem m53ok : edgesOk G CS 14457 X E J 20480 m53 = true :=
  edgesOk_append _ _ 20480 22528 (by rw [m42len]) m42ok m43ok
private def m54 := m44 ++ m45
private theorem m54len : m54.length = 4096 := by simp only [m54,List.length_append,m44len,m45len]
private theorem m54ok : edgesOk G CS 14457 X E J 24576 m54 = true :=
  edgesOk_append _ _ 24576 26624 (by rw [m44len]) m44ok m45ok
private def m55 := m46 ++ m47
private theorem m55len : m55.length = 4096 := by simp only [m55,List.length_append,m46len,m47len]
private theorem m55ok : edgesOk G CS 14457 X E J 28672 m55 = true :=
  edgesOk_append _ _ 28672 30720 (by rw [m46len]) m46ok m47ok
private def m56 := m48 ++ m49
private theorem m56len : m56.length = 8192 := by simp only [m56,List.length_append,m48len,m49len]
private theorem m56ok : edgesOk G CS 14457 X E J 0 m56 = true :=
  edgesOk_append _ _ 0 4096 (by rw [m48len]) m48ok m49ok
private def m57 := m50 ++ m51
private theorem m57len : m57.length = 8192 := by simp only [m57,List.length_append,m50len,m51len]
private theorem m57ok : edgesOk G CS 14457 X E J 8192 m57 = true :=
  edgesOk_append _ _ 8192 12288 (by rw [m50len]) m50ok m51ok
private def m58 := m52 ++ m53
private theorem m58len : m58.length = 8192 := by simp only [m58,List.length_append,m52len,m53len]
private theorem m58ok : edgesOk G CS 14457 X E J 16384 m58 = true :=
  edgesOk_append _ _ 16384 20480 (by rw [m52len]) m52ok m53ok
private def m59 := m54 ++ m55
private theorem m59len : m59.length = 8192 := by simp only [m59,List.length_append,m54len,m55len]
private theorem m59ok : edgesOk G CS 14457 X E J 24576 m59 = true :=
  edgesOk_append _ _ 24576 28672 (by rw [m54len]) m54ok m55ok
private def m60 := m56 ++ m57
private theorem m60len : m60.length = 16384 := by simp only [m60,List.length_append,m56len,m57len]
private theorem m60ok : edgesOk G CS 14457 X E J 0 m60 = true :=
  edgesOk_append _ _ 0 8192 (by rw [m56len]) m56ok m57ok
private def m61 := m58 ++ m59
private theorem m61len : m61.length = 16384 := by simp only [m61,List.length_append,m58len,m59len]
private theorem m61ok : edgesOk G CS 14457 X E J 16384 m61 = true :=
  edgesOk_append _ _ 16384 24576 (by rw [m58len]) m58ok m59ok
private def m62 := m60 ++ m61
private theorem m62len : m62.length = 32768 := by simp only [m62,List.length_append,m60len,m61len]
private theorem m62ok : edgesOk G CS 14457 X E J 0 m62 = true :=
  edgesOk_append _ _ 0 16384 (by rw [m60len]) m60ok m61ok
theorem covered : ∃ es : List Nat, edgesOk G CS 14457 X E J 0 es = true ∧ es.length = 32768 := ⟨m62,m62ok,m62len⟩
end CollatzConjecture.Row314Gate20Edges
