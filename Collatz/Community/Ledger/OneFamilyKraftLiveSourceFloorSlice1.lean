import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 50..99 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_50 : ChunkSafe 50 :=
  chunk_of_checks 50 [⟨⟨947431,497664,16187770,8503056⟩,7224582,24⟩,
    ⟨⟨533863,497664,86485978,80621568⟩,1006,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_51 : ChunkSafe 51 :=
  chunk_of_checks 51 [⟨⟨699751,497664,113359834,80621568⟩,22851,24⟩,
    ⟨⟨865639,497664,140233690,80621568⟩,11928,24⟩,
    ⟨⟨799975,497664,13668346,8503056⟩,5049758,24⟩,
    ⟨⟨965863,497664,16502698,8503056⟩,2253555,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_52 : ChunkSafe 52 :=
  chunk_of_checks 52 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_53 : ChunkSafe 53 :=
  chunk_of_checks 53 [⟨⟨645031,497664,7347322,5668704⟩,1323137,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_54 : ChunkSafe 54 :=
  chunk_of_checks 54 [⟨⟨552871,497664,6297562,5668704⟩,1012448,21⟩,
    ⟨⟨884647,497664,10076698,5668704⟩,3808650,21⟩,
    ⟨⟨663463,497664,7557274,5668704⟩,546414,21⟩,
    ⟨⟨829351,497664,9446842,5668704⟩,1944515,21⟩,
    ⟨⟨995239,497664,11336410,5668704⟩,3342616,21⟩,
    ⟨⟨539463,497664,1024138,944784⟩,6776621,16⟩,
    ⟨⟨705351,497664,1339066,944784⟩,3980418,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_55 : ChunkSafe 55 :=
  chunk_of_checks 55 [⟨⟨871239,497664,1653994,944784⟩,1184215,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_56 : ChunkSafe 56 :=
  chunk_of_checks 56 [⟨⟨631623,497664,1199098,944784⟩,7087310,16⟩,
    ⟨⟨742215,497664,1409050,944784⟩,2426972,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_57 : ChunkSafe 57 :=
  chunk_of_checks 57 [⟨⟨637767,497664,1210762,944784⟩,5430301,16⟩,
    ⟨⟨803655,497664,1525690,944784⟩,2634098,16⟩,
    ⟨⟨969543,497664,1840618,944784⟩,8226503,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_58 : ChunkSafe 58 :=
  chunk_of_checks 58 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_59 : ChunkSafe 59 :=
  chunk_of_checks 59 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_60 : ChunkSafe 60 :=
  chunk_of_checks 60 [⟨⟨957159,497664,2422810,1259712⟩,374181,16⟩,
    ⟨⟨929511,497664,142934122,76527504⟩,8156591,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_61 : ChunkSafe 61 :=
  chunk_of_checks 61 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_62 : ChunkSafe 62 :=
  chunk_of_checks 62 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_63 : ChunkSafe 63 :=
  chunk_of_checks 63 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_64 : ChunkSafe 64 :=
  chunk_of_checks 64 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_65 : ChunkSafe 65 :=
  chunk_of_checks 65 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_66 : ChunkSafe 66 :=
  chunk_of_checks 66 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_67 : ChunkSafe 67 :=
  chunk_of_checks 67 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_68 : ChunkSafe 68 :=
  chunk_of_checks 68 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_69 : ChunkSafe 69 :=
  chunk_of_checks 69 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_70 : ChunkSafe 70 :=
  chunk_of_checks 70 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_71 : ChunkSafe 71 :=
  chunk_of_checks 71 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_72 : ChunkSafe 72 :=
  chunk_of_checks 72 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_73 : ChunkSafe 73 :=
  chunk_of_checks 73 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_74 : ChunkSafe 74 :=
  chunk_of_checks 74 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_75 : ChunkSafe 75 :=
  chunk_of_checks 75 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_76 : ChunkSafe 76 :=
  chunk_of_checks 76 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_77 : ChunkSafe 77 :=
  chunk_of_checks 77 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_78 : ChunkSafe 78 :=
  chunk_of_checks 78 [⟨⟨741423,497664,156394,104976⟩,3500591,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_79 : ChunkSafe 79 :=
  chunk_of_checks 79 [⟨⟨815151,497664,171946,104976⟩,393699,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_80 : ChunkSafe 80 :=
  chunk_of_checks 80 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_81 : ChunkSafe 81 :=
  chunk_of_checks 81 [⟨⟨581679,497664,122698,104976⟩,4639785,16⟩,
    ⟨⟨913455,497664,13873114,7558272⟩,64120,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_82 : ChunkSafe 82 :=
  chunk_of_checks 82 [⟨⟨563247,497664,118810,104976⟩,1222204,16⟩,
    ⟨⟨729135,497664,153802,104976⟩,6814609,16⟩,
    ⟨⟨895023,497664,188794,104976⟩,4018406,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_83 : ChunkSafe 83 :=
  chunk_of_checks 83 [⟨⟨821439,497664,42105178,25509168⟩,8027448,12⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_84 : ChunkSafe 84 :=
  chunk_of_checks 84 [⟨⟨760959,497664,8667802,5668704⟩,2024638,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_85 : ChunkSafe 85 :=
  chunk_of_checks 85 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_86 : ChunkSafe 86 :=
  chunk_of_checks 86 [⟨⟨550431,497664,9404650,8503056⟩,86687,24⟩,
    ⟨⟨716319,497664,12239002,8503056⟩,5679092,24⟩,
    ⟨⟨882207,497664,15073354,8503056⟩,2882889,24⟩,
    ⟨⟨661023,497664,11294218,8503056⟩,3814957,24⟩,
    ⟨⟨826911,497664,14128570,8503056⟩,1018754,24⟩,
    ⟨⟨992799,497664,16962922,8503056⟩,6611159,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_87 : ChunkSafe 87 :=
  chunk_of_checks 87 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_88 : ChunkSafe 88 :=
  chunk_of_checks 88 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_89 : ChunkSafe 89 :=
  chunk_of_checks 89 [⟨⟨611871,497664,10454410,8503056⟩,293813,24⟩,
    ⟨⟨630303,497664,10769338,8503056⟩,3711394,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_90 : ChunkSafe 90 :=
  chunk_of_checks 90 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_91 : ChunkSafe 91 :=
  chunk_of_checks 91 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_92 : ChunkSafe 92 :=
  chunk_of_checks 92 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_93 : ChunkSafe 93 :=
  chunk_of_checks 93 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_94 : ChunkSafe 94 :=
  chunk_of_checks 94 [⟨⟨674943,497664,34596154,25509168⟩,139182,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_95 : ChunkSafe 95 :=
  chunk_of_checks 95 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_96 : ChunkSafe 96 :=
  chunk_of_checks 96 [⟨⟨767103,497664,39320074,25509168⟩,449871,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_97 : ChunkSafe 97 :=
  chunk_of_checks 97 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_98 : ChunkSafe 98 :=
  chunk_of_checks 98 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_99 : ChunkSafe 99 :=
  chunk_of_checks 99 []
    (by decide +kernel) (by decide +kernel)

theorem span1 : Span 50 100 := by
  have s : Span 50 51 := span_single chunk_50
  have s : Span 50 52 := span_join s (span_single chunk_51)
  have s : Span 50 53 := span_join s (span_single chunk_52)
  have s : Span 50 54 := span_join s (span_single chunk_53)
  have s : Span 50 55 := span_join s (span_single chunk_54)
  have s : Span 50 56 := span_join s (span_single chunk_55)
  have s : Span 50 57 := span_join s (span_single chunk_56)
  have s : Span 50 58 := span_join s (span_single chunk_57)
  have s : Span 50 59 := span_join s (span_single chunk_58)
  have s : Span 50 60 := span_join s (span_single chunk_59)
  have s : Span 50 61 := span_join s (span_single chunk_60)
  have s : Span 50 62 := span_join s (span_single chunk_61)
  have s : Span 50 63 := span_join s (span_single chunk_62)
  have s : Span 50 64 := span_join s (span_single chunk_63)
  have s : Span 50 65 := span_join s (span_single chunk_64)
  have s : Span 50 66 := span_join s (span_single chunk_65)
  have s : Span 50 67 := span_join s (span_single chunk_66)
  have s : Span 50 68 := span_join s (span_single chunk_67)
  have s : Span 50 69 := span_join s (span_single chunk_68)
  have s : Span 50 70 := span_join s (span_single chunk_69)
  have s : Span 50 71 := span_join s (span_single chunk_70)
  have s : Span 50 72 := span_join s (span_single chunk_71)
  have s : Span 50 73 := span_join s (span_single chunk_72)
  have s : Span 50 74 := span_join s (span_single chunk_73)
  have s : Span 50 75 := span_join s (span_single chunk_74)
  have s : Span 50 76 := span_join s (span_single chunk_75)
  have s : Span 50 77 := span_join s (span_single chunk_76)
  have s : Span 50 78 := span_join s (span_single chunk_77)
  have s : Span 50 79 := span_join s (span_single chunk_78)
  have s : Span 50 80 := span_join s (span_single chunk_79)
  have s : Span 50 81 := span_join s (span_single chunk_80)
  have s : Span 50 82 := span_join s (span_single chunk_81)
  have s : Span 50 83 := span_join s (span_single chunk_82)
  have s : Span 50 84 := span_join s (span_single chunk_83)
  have s : Span 50 85 := span_join s (span_single chunk_84)
  have s : Span 50 86 := span_join s (span_single chunk_85)
  have s : Span 50 87 := span_join s (span_single chunk_86)
  have s : Span 50 88 := span_join s (span_single chunk_87)
  have s : Span 50 89 := span_join s (span_single chunk_88)
  have s : Span 50 90 := span_join s (span_single chunk_89)
  have s : Span 50 91 := span_join s (span_single chunk_90)
  have s : Span 50 92 := span_join s (span_single chunk_91)
  have s : Span 50 93 := span_join s (span_single chunk_92)
  have s : Span 50 94 := span_join s (span_single chunk_93)
  have s : Span 50 95 := span_join s (span_single chunk_94)
  have s : Span 50 96 := span_join s (span_single chunk_95)
  have s : Span 50 97 := span_join s (span_single chunk_96)
  have s : Span 50 98 := span_join s (span_single chunk_97)
  have s : Span 50 99 := span_join s (span_single chunk_98)
  have s : Span 50 100 := span_join s (span_single chunk_99)
  exact s

#print axioms span1
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
