import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 0..49 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_0 : ChunkSafe 0 :=
  chunk_of_checks 0 [⟨⟨21735,13824,55018,34992⟩,2285773,16⟩,
    ⟨⟨48711,41472,493210,419904⟩,1801461,16⟩,
    ⟨⟨43567,41472,661690,629856⟩,1649747,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_1 : ChunkSafe 1 :=
  chunk_of_checks 1 [⟨⟨138543,82944,1578106,944784⟩,5336966,21⟩,
    ⟨⟨110895,82944,1263178,944784⟩,8133169,21⟩,
    ⟨⟨129327,82944,1473130,944784⟩,3472831,21⟩,
    ⟨⟨101679,82944,1158202,944784⟩,6269034,21⟩,
    ⟨⟨156975,82944,1788058,944784⟩,676628,21⟩,
    ⟨⟨92463,82944,1053226,944784⟩,4404899,21⟩,
    ⟨⟨147759,82944,1683082,944784⟩,7201101,21⟩,
    ⟨⟨120111,82944,1368154,944784⟩,1608696,21⟩,
    ⟨⟨135471,82944,1543114,944784⟩,1919385,21⟩,
    ⟨⟨107823,82944,1228186,944784⟩,4715588,21⟩,
    ⟨⟨163119,82944,1858042,944784⟩,7511790,21⟩,
    ⟨⟨126255,82944,1438138,944784⟩,55250,21⟩,
    ⟨⟨98607,82944,1123210,944784⟩,2851453,21⟩,
    ⟨⟨153903,82944,1753066,944784⟩,5647655,21⟩,
    ⟨⟨89391,82944,1018234,944784⟩,987318,21⟩,
    ⟨⟨144687,82944,1648090,944784⟩,3783520,21⟩,
    ⟨⟨117039,82944,1333162,944784⟩,6579723,21⟩,
    ⟨⟨83439,82944,316810,314928⟩,7054615,21⟩,
    ⟨⟨138735,82944,526762,314928⟩,1462209,21⟩,
    ⟨⟨111087,82944,421786,314928⟩,4258412,21⟩,
    ⟨⟨101871,82944,386794,314928⟩,2394277,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_2 : ChunkSafe 2 :=
  chunk_of_checks 2 [⟨⟨157167,82944,596746,314928⟩,5190479,21⟩,
    ⟨⟨92655,82944,351802,314928⟩,530142,21⟩,
    ⟨⟨147951,82944,561754,314928⟩,3326344,21⟩,
    ⟨⟨120303,82944,456778,314928⟩,6122547,21⟩,
    ⟨⟨132399,82944,1508122,944784⟩,6890412,21⟩,
    ⟨⟨104751,82944,1193194,944784⟩,1298007,21⟩,
    ⟨⟨160047,82944,1823050,944784⟩,4094209,21⟩,
    ⟨⟨95535,82944,1088218,944784⟩,7822480,21⟩,
    ⟨⟨150831,82944,1718074,944784⟩,2230074,21⟩,
    ⟨⟨123183,82944,1403146,944784⟩,5026277,21⟩,
    ⟨⟨86319,82944,983242,944784⟩,5958345,21⟩,
    ⟨⟨141615,82944,1613098,944784⟩,365939,21⟩,
    ⟨⟨87343,82944,994906,944784⟩,4301336,21⟩,
    ⟨⟨142639,82944,1624762,944784⟩,7097538,21⟩,
    ⟨⟨114991,82944,1309834,944784⟩,1505133,21⟩,
    ⟨⟨133423,82944,1519786,944784⟩,5233403,21⟩,
    ⟨⟨161071,82944,1834714,944784⟩,2437200,21⟩,
    ⟨⟨96559,82944,1099882,944784⟩,6165471,21⟩,
    ⟨⟨151855,82944,1729738,944784⟩,573065,21⟩,
    ⟨⟨124207,82944,1414810,944784⟩,3369268,21⟩,
    ⟨⟨90415,82944,1029898,944784⟩,7718917,21⟩,
    ⟨⟨145711,82944,1659754,944784⟩,2126511,21⟩,
    ⟨⟨118063,82944,1344826,944784⟩,4922714,21⟩,
    ⟨⟨108847,82944,1239850,944784⟩,3058579,21⟩,
    ⟨⟨164143,82944,1869706,944784⟩,5854781,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_3 : ChunkSafe 3 :=
  chunk_of_checks 3 [⟨⟨127279,82944,1449802,944784⟩,6786849,21⟩,
    ⟨⟨99631,82944,1134874,944784⟩,1194444,21⟩,
    ⟨⟨154927,82944,1764730,944784⟩,3990646,21⟩,
    ⟨⟨273951,165888,4680730,2834352⟩,5852468,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_4 : ChunkSafe 4 :=
  chunk_of_checks 4 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_5 : ChunkSafe 5 :=
  chunk_of_checks 5 [⟨⟨988251,497664,1667674,839808⟩,310995,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_6 : ChunkSafe 6 :=
  chunk_of_checks 6 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_7 : ChunkSafe 7 :=
  chunk_of_checks 7 [⟨⟨991143,497664,11289754,5668704⟩,1651086,21⟩,
    ⟨⟨981735,497664,2485018,1259712⟩,37601,16⟩,
    ⟨⟨557799,497664,1411930,1259712⟩,1125014,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_8 : ChunkSafe 8 :=
  chunk_of_checks 8 [⟨⟨919071,497664,15703210,8503056⟩,1329443,24⟩,
    ⟨⟨851487,497664,14548474,8503056⟩,2779326,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_9 : ChunkSafe 9 :=
  chunk_of_checks 9 [⟨⟨986655,497664,16857946,8503056⟩,8268168,24⟩,
    ⟨⟨562719,497664,9614602,8503056⟩,5161277,24⟩,
    ⟨⟨880831,497664,10033210,5668704⟩,3112263,12⟩,
    ⟨⟨892447,497664,15248314,8503056⟩,2917410,24⟩,
    ⟨⟨966175,497664,16508026,8503056⟩,8199126,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_10 : ChunkSafe 10 :=
  chunk_of_checks 10 [⟨⟨609435,497664,10412794,8503056⟩,1238382,24⟩,
    ⟨⟨775323,497664,13247146,8503056⟩,6830787,24⟩,
    ⟨⟨941211,497664,16081498,8503056⟩,4034584,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_11 : ChunkSafe 11 :=
  chunk_of_checks 11 [⟨⟨589851,497664,3359386,2834352⟩,3144060,23⟩,
    ⟨⟨921627,497664,5248954,2834352⟩,5940262,23⟩,
    ⟨⟨645147,497664,3674314,2834352⟩,5008195,23⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_12 : ChunkSafe 12 :=
  chunk_of_checks 12 [⟨⟨976923,497664,5563882,2834352⟩,7804397,23⟩,
    ⟨⟨534555,497664,3044458,2834352⟩,1279925,23⟩,
    ⟨⟨700443,497664,3989242,2834352⟩,6872330,23⟩,
    ⟨⟨866331,497664,4934026,2834352⟩,4076127,23⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_13 : ChunkSafe 13 :=
  chunk_of_checks 13 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_14 : ChunkSafe 14 :=
  chunk_of_checks 14 [⟨⟨543483,497664,1031770,944784⟩,3621144,16⟩,
    ⟨⟨631035,497664,19167706,15116544⟩,479874,21⟩,
    ⟨⟨796923,497664,24206554,15116544⟩,305111,21⟩,
    ⟨⟨962811,497664,29245402,15116544⟩,130348,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_15 : ChunkSafe 15 :=
  chunk_of_checks 15 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_16 : ChunkSafe 16 :=
  chunk_of_checks 16 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_17 : ChunkSafe 17 :=
  chunk_of_checks 17 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_18 : ChunkSafe 18 :=
  chunk_of_checks 18 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_19 : ChunkSafe 19 :=
  chunk_of_checks 19 [⟨⟨634011,497664,10832698,8503056⟩,2998954,24⟩,
    ⟨⟨799899,497664,13667050,8503056⟩,202751,24⟩,
    ⟨⟨965787,497664,16501402,8503056⟩,5795156,24⟩,
    ⟨⟨835611,497664,57108826,34012224⟩,1592874,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_20 : ChunkSafe 20 :=
  chunk_of_checks 20 [⟨⟨509019,497664,858970,839808⟩,582849,13⟩,
    ⟨⟨674907,497664,1138906,839808⟩,932374,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_21 : ChunkSafe 21 :=
  chunk_of_checks 21 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_22 : ChunkSafe 22 :=
  chunk_of_checks 22 [⟨⟨601179,497664,1014490,839808⟩,893538,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_23 : ChunkSafe 23 :=
  chunk_of_checks 23 [⟨⟨681051,497664,1149274,839808⟩,323941,13⟩,
    ⟨⟨605019,497664,10337338,8503056⟩,7043738,12⟩,
    ⟨⟨936795,497664,16006042,8503056⟩,1451332,12⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_24 : ChunkSafe 24 :=
  chunk_of_checks 24 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_25 : ChunkSafe 25 :=
  chunk_of_checks 25 [⟨⟨558939,497664,6366682,5668704⟩,2897040,21⟩,
    ⟨⟨724827,497664,8256250,5668704⟩,100837,21⟩,
    ⟨⟨890715,497664,10145818,5668704⟩,1498938,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_26 : ChunkSafe 26 :=
  chunk_of_checks 26 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_27 : ChunkSafe 27 :=
  chunk_of_checks 27 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_28 : ChunkSafe 28 :=
  chunk_of_checks 28 [⟨⟨643323,497664,19540954,15116544⟩,311584,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_29 : ChunkSafe 29 :=
  chunk_of_checks 29 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_30 : ChunkSafe 30 :=
  chunk_of_checks 30 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_31 : ChunkSafe 31 :=
  chunk_of_checks 31 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_32 : ChunkSafe 32 :=
  chunk_of_checks 32 [⟨⟨981019,497664,67046554,34012224⟩,824781,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_33 : ChunkSafe 33 :=
  chunk_of_checks 33 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_34 : ChunkSafe 34 :=
  chunk_of_checks 34 [⟨⟨731899,497664,37515610,25509168⟩,4639416,27⟩,
    ⟨⟨897787,497664,46018666,25509168⟩,1843213,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_35 : ChunkSafe 35 :=
  chunk_of_checks 35 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_36 : ChunkSafe 36 :=
  chunk_of_checks 36 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_37 : ChunkSafe 37 :=
  chunk_of_checks 37 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_38 : ChunkSafe 38 :=
  chunk_of_checks 38 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_39 : ChunkSafe 39 :=
  chunk_of_checks 39 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_40 : ChunkSafe 40 :=
  chunk_of_checks 40 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_41 : ChunkSafe 41 :=
  chunk_of_checks 41 [⟨⟨545947,497664,9328042,8503056⟩,4379795,24⟩,
    ⟨⟨877723,497664,14996746,8503056⟩,7175997,24⟩,
    ⟨⟨656539,497664,11217610,8503056⟩,8108065,24⟩,
    ⟨⟨822427,497664,14051962,8503056⟩,5311862,24⟩,
    ⟨⟨988315,497664,16886314,8503056⟩,2515659,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_42 : ChunkSafe 42 :=
  chunk_of_checks 42 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_43 : ChunkSafe 43 :=
  chunk_of_checks 43 [⟨⟨927655,497664,10566586,5668704⟩,598195,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_44 : ChunkSafe 44 :=
  chunk_of_checks 44 [⟨⟨546919,497664,3114874,2834352⟩,2812914,23⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_45 : ChunkSafe 45 :=
  chunk_of_checks 45 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_46 : ChunkSafe 46 :=
  chunk_of_checks 46 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_47 : ChunkSafe 47 :=
  chunk_of_checks 47 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_48 : ChunkSafe 48 :=
  chunk_of_checks 48 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_49 : ChunkSafe 49 :=
  chunk_of_checks 49 [⟨⟨807751,497664,1533466,944784⟩,4325628,16⟩,
    ⟨⟨795367,497664,2013274,1259712⟩,667610,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem span0 : Span 0 50 := by
  have s : Span 0 1 := span_single chunk_0
  have s : Span 0 2 := span_join s (span_single chunk_1)
  have s : Span 0 3 := span_join s (span_single chunk_2)
  have s : Span 0 4 := span_join s (span_single chunk_3)
  have s : Span 0 5 := span_join s (span_single chunk_4)
  have s : Span 0 6 := span_join s (span_single chunk_5)
  have s : Span 0 7 := span_join s (span_single chunk_6)
  have s : Span 0 8 := span_join s (span_single chunk_7)
  have s : Span 0 9 := span_join s (span_single chunk_8)
  have s : Span 0 10 := span_join s (span_single chunk_9)
  have s : Span 0 11 := span_join s (span_single chunk_10)
  have s : Span 0 12 := span_join s (span_single chunk_11)
  have s : Span 0 13 := span_join s (span_single chunk_12)
  have s : Span 0 14 := span_join s (span_single chunk_13)
  have s : Span 0 15 := span_join s (span_single chunk_14)
  have s : Span 0 16 := span_join s (span_single chunk_15)
  have s : Span 0 17 := span_join s (span_single chunk_16)
  have s : Span 0 18 := span_join s (span_single chunk_17)
  have s : Span 0 19 := span_join s (span_single chunk_18)
  have s : Span 0 20 := span_join s (span_single chunk_19)
  have s : Span 0 21 := span_join s (span_single chunk_20)
  have s : Span 0 22 := span_join s (span_single chunk_21)
  have s : Span 0 23 := span_join s (span_single chunk_22)
  have s : Span 0 24 := span_join s (span_single chunk_23)
  have s : Span 0 25 := span_join s (span_single chunk_24)
  have s : Span 0 26 := span_join s (span_single chunk_25)
  have s : Span 0 27 := span_join s (span_single chunk_26)
  have s : Span 0 28 := span_join s (span_single chunk_27)
  have s : Span 0 29 := span_join s (span_single chunk_28)
  have s : Span 0 30 := span_join s (span_single chunk_29)
  have s : Span 0 31 := span_join s (span_single chunk_30)
  have s : Span 0 32 := span_join s (span_single chunk_31)
  have s : Span 0 33 := span_join s (span_single chunk_32)
  have s : Span 0 34 := span_join s (span_single chunk_33)
  have s : Span 0 35 := span_join s (span_single chunk_34)
  have s : Span 0 36 := span_join s (span_single chunk_35)
  have s : Span 0 37 := span_join s (span_single chunk_36)
  have s : Span 0 38 := span_join s (span_single chunk_37)
  have s : Span 0 39 := span_join s (span_single chunk_38)
  have s : Span 0 40 := span_join s (span_single chunk_39)
  have s : Span 0 41 := span_join s (span_single chunk_40)
  have s : Span 0 42 := span_join s (span_single chunk_41)
  have s : Span 0 43 := span_join s (span_single chunk_42)
  have s : Span 0 44 := span_join s (span_single chunk_43)
  have s : Span 0 45 := span_join s (span_single chunk_44)
  have s : Span 0 46 := span_join s (span_single chunk_45)
  have s : Span 0 47 := span_join s (span_single chunk_46)
  have s : Span 0 48 := span_join s (span_single chunk_47)
  have s : Span 0 49 := span_join s (span_single chunk_48)
  have s : Span 0 50 := span_join s (span_single chunk_49)
  exact s

#print axioms span0
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
