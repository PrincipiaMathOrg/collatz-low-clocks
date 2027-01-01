import Collatz.Community.Ledger.Row314FloorAtomsRest4B1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 4 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest4B2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class4_u27_r74369527_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 427672377024835007050830037810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 427672377024835007050830037810) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 5156158094917474525593533, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 427672377024835007050830037810 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 5156158094917474525593533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5156158094917474525593533)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5156158094917474525593533))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2555317496964274154) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 119066315322770857533841714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_106674,
      Row314JointInterior.PathData.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 119066315322770857533841714) % 38654705664 = 110451958066 % 38654705664
    have h : 214883849968552823878582272 * t + 119066315322770857533841714 = 110451958066 + 38654705664 * (5559060566555523 * t + 3080254092677257) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 427672377024835007050830037810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 119066315322770857533841714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (9296190 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r59939639_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 344691286059988139207151043378) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 344691286059988139207151043378) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 4155710914110582311043005, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 344691286059988139207151043378 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 4155710914110582311043005))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 4155710914110582311043005)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 4155710914110582311043005))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2059510320604731370) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 95963928370914387644471602) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_8370,
      Row314JointInterior.PathData.b124416_8370Path,
      Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 95963928370914387644471602) % 38654705664 = 41255262514 % 38654705664
    have h : 214883849968552823878582272 * t + 95963928370914387644471602 = 41255262514 + 38654705664 * (5559060566555523 * t + 2482593690017092) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 344691286059988139207151043378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 95963928370914387644471602) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (7492454 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r5335479_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 30682420016187054456174265138) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 30682420016187054456174265138) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 369917293790835436634045, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 30682420016187054456174265138 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 369917293790835436634045))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 369917293790835436634045)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 369917293790835436634045))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 183325669200320490) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 8542152574658520733075762) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_100,
      Row314JointInterior.PathData.b41472_100Path,
      Row314JointInterior.b41472_100[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 8542152574658520733075762) % 38654705664 = 77402884402 % 38654705664
    have h : 214883849968552823878582272 * t + 8542152574658520733075762 = 77402884402 + 38654705664 * (5559060566555523 * t + 220986098016365) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 30682420016187054456174265138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 8542152574658520733075762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (666934 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r107085959_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 615812799170677507160374231858) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 615812799170677507160374231858) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 7424440576421169791188925, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 615812799170677507160374231858 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 7424440576421169791188925))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 7424440576421169791188925)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 7424440576421169791188925))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 3679445540818737130) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 171445631901534287360575282) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_30052,
      Row314JointInterior.PathData.b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 171445631901534287360575282) % 38654705664 = 66665465650 % 38654705664
    have h : 214883849968552823878582272 * t + 171445631901534287360575282 = 66665465650 + 38654705664 * (5559060566555523 * t + 4435310758586513) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 615812799170677507160374231858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 171445631901534287360575282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (13385744 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r6422663_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 36934423801630578146015953714) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 36934423801630578146015953714) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 445293496836788413218749, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 36934423801630578146015953714 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 445293496836788413218749))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 445293496836788413218749)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 445293496836788413218749))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 220681026998196202) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 10282744425119669451638578) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_19684,
      Row314JointInterior.PathData.b41472_19684Path,
      Row314JointInterior.b41472_19684[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 10282744425119669451638578) % 38654705664 = 57001789234 % 38654705664
    have h : 214883849968552823878582272 * t + 10282744425119669451638578 = 57001789234 + 38654705664 * (5559060566555523 * t + 266015333669871) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 36934423801630578146015953714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 10282744425119669451638578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (802832 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r105998775_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 609560795385233983470532543282) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 609560795385233983470532543282) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 7349064373375216814604221, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 609560795385233983470532543282 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 7349064373375216814604221))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 7349064373375216814604221)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 7349064373375216814604221))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 3642090183020861418) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 169705040051073138642012466) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_10468,
      Row314JointInterior.PathData.b41472_10468Path,
      Row314JointInterior.b41472_10468[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 169705040051073138642012466) % 38654705664 = 87066560818 % 38654705664
    have h : 214883849968552823878582272 * t + 169705040051073138642012466 = 87066560818 + 38654705664 * (5559060566555523 * t + 4390281522933007) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 609560795385233983470532543282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 169705040051073138642012466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (13249846 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r73531527_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 422853340714328530822254805810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 422853340714328530822254805810) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 5098058216559709331865533, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 422853340714328530822254805810 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 5098058216559709331865533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5098058216559709331865533)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5098058216559709331865533))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2526524036211890154) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 117724669409396081390929714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_40420,
      Row314JointInterior.PathData.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 117724669409396081390929714) % 38654705664 = 76329142066 % 38654705664
    have h : 214883849968552823878582272 * t + 117724669409396081390929714 = 76329142066 + 38654705664 * (5559060566555523 * t + 3045545616947632) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 422853340714328530822254805810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 117724669409396081390929714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (9191440 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r38222447_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 219803533303137588491871568690) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 219803533303137588491871568690) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 2650023308535127176069053, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 219803533303137588491871568690 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 2650023308535127176069053))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 2650023308535127176069053)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 2650023308535127176069053))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 1313313285397108714) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 61194498899822047008863794) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23218,
      Row314JointInterior.PathData.b41472_23218Path,
      Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 61194498899822047008863794) % 77309411328 = 120591431218 % 77309411328
    have h : 429767699937105647757164544 * t + 61194498899822047008863794 = 120591431218 + 77309411328 * (5559060566555523 * t + 791553031495642) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 219803533303137588491871568690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 61194498899822047008863794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (4777805 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r64141879_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 368856855445981855993270354738) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 368856855445981855993270354738) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 4447058924647736496832445, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 368856855445981855993270354738 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 4447058924647736496832445))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 4447058924647736496832445)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 4447058924647736496832445))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 2203898187564275690) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 102691754293372644564269362) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 102691754293372644564269362) % 77309411328 = 183584291122 % 77309411328
    have h : 429767699937105647757164544 * t + 102691754293372644564269362 = 183584291122 + 77309411328 * (5559060566555523 * t + 1328321513892830) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 368856855445981855993270354738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 102691754293372644564269362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (8017734 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r191194087_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1099488363419754413439566201650) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1099488363419754413439566201650) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 13255791418544492831784893, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1099488363419754413439566201650 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 13255791418544492831784893))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 13255791418544492831784893)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 13255791418544492831784893))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 6569378813520992234) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 306103539076716368266767154) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_41138,
      Row314JointInterior.PathData.b41472_41138Path,
      Row314JointInterior.b41472_41138[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 306103539076716368266767154) % 77309411328 = 153996733234 % 77309411328
    have h : 429767699937105647757164544 * t + 306103539076716368266767154 = 153996733234 + 77309411328 * (5559060566555523 * t + 3959460223775515) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1099488363419754413439566201650) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 306103539076716368266767154) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (23899260 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r228952527_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1316623558393597077267828949810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1316623558393597077267828949810) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 15873644367206754886041533, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1316623558393597077267828949810 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 15873644367206754886041533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 15873644367206754886041533)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 15873644367206754886041533))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 7866748933104818154) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 366555158076008352163633714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_46258,
      Row314JointInterior.PathData.b124416_46258Path,
      Row314JointInterior.b124416_46258[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 366555158076008352163633714) % 77309411328 = 183362722354 % 77309411328
    have h : 429767699937105647757164544 * t + 366555158076008352163633714 = 183362722354 + 77309411328 * (5559060566555523 * t + 4741404077193495) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1316623558393597077267828949810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 366555158076008352163633714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (28619065 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r110622503_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 636150190518772752348095431474) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 636150190518772752348095431474) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 7669634820104802666233789, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 636150190518772752348095431474 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 7669634820104802666233789))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 7669634820104802666233789)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 7669634820104802666233789))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 3800960267385657322) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 177107672241713385593938738) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 177107672241713385593938738) % 77309411328 = 158547354418 % 77309411328
    have h : 429767699937105647757164544 * t + 177107672241713385593938738 = 158547354418 + 77309411328 * (5559060566555523 * t + 2290894073559815) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 636150190518772752348095431474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 177107672241713385593938738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (13827812 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r179905735_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1034573115002357752404017660722) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1034573115002357752404017660722) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 12473151945919629538049981, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1034573115002357752404017660722 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 12473151945919629538049981))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 12473151945919629538049981)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 12473151945919629538049981))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 6181513992195102698) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 288030780926912094970355506) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_33970,
      Row314JointInterior.PathData.b124416_33970Path,
      Row314JointInterior.b124416_33970[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 288030780926912094970355506) % 77309411328 = 98417811250 % 77309411328
    have h : 429767699937105647757164544 * t + 288030780926912094970355506 = 98417811250 + 77309411328 * (5559060566555523 * t + 3725688450852202) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1034573115002357752404017660722) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 288030780926912094970355506) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (22488216 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r114477063_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 658316377393505261908497515314) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 658316377393505261908497515314) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 7936877620967222004105149, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 658316377393505261908497515314 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 7936877620967222004105149))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 7936877620967222004105149)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 7936877620967222004105149))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 3933401940509415402) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 183278859200970995533584178) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 183278859200970995533584178) % 77309411328 = 175090931506 % 77309411328
    have h : 429767699937105647757164544 * t + 183278859200970995533584178 = 175090931506 + 77309411328 * (5559060566555523 * t + 2370718597550499) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 658316377393505261908497515314) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 183278859200970995533584178) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (14309632 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r177978455_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1023490021564991497623816618802) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1023490021564991497623816618802) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 12339530545488419869114301, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1023490021564991497623816618802 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 12339530545488419869114301))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 12339530545488419869114301)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 12339530545488419869114301))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 6115293155633223658) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 284945187447283290000532786) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20658,
      Row314JointInterior.PathData.b124416_20658Path,
      Row314JointInterior.b124416_20658[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 284945187447283290000532786) % 77309411328 = 167455434034 % 77309411328
    have h : 429767699937105647757164544 * t + 284945187447283290000532786 = 167455434034 + 77309411328 * (5559060566555523 * t + 3685776188856859) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1023490021564991497623816618802) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 284945187447283290000532786) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (22247306 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r16334055_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 93931270980226526165217297202) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 93931270980226526165217297202) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 1132466133538610703187901, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 93931270980226526165217297202 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 1132466133538610703187901))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 1132466133538610703187901)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 1132466133538610703187901))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 561233862980884458) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 26150976612059346378427186) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_31410,
      Row314JointInterior.PathData.b124416_31410Path,
      Row314JointInterior.b124416_31410[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 26150976612059346378427186) % 77309411328 = 174136494898 % 77309411328
    have h : 429767699937105647757164544 * t + 26150976612059346378427186 = 174136494898 + 77309411328 * (5559060566555523 * t + 338263817597946) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 93931270980226526165217297202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 26150976612059346378427186) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (2041756 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r58639559_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 337214994023516469021893182258) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 337214994023516469021893182258) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 4065574291371485207150525, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 337214994023516469021893182258 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 4065574291371485207150525))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 4065574291371485207150525)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 4065574291371485207150525))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 2014839911947261930) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 93882488014040546394021682) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_34660,
      Row314JointInterior.PathData.b41472_34660Path,
      Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 93882488014040546394021682) % 77309411328 = 219230281522 % 77309411328
    have h : 429767699937105647757164544 * t + 93882488014040546394021682 = 219230281522 + 77309411328 * (5559060566555523 * t + 1214373339563095) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 337214994023516469021893182258) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 93882488014040546394021682) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (7329944 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r244921455_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1408455114326608488279558570802) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1408455114326608488279558570802) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 16980795649192328417722301, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1408455114326608488279558570802 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 16980795649192328417722301))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 16980795649192328417722301)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 16980795649192328417722301))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 8415437121202247658) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 392121562601278086342964786) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 392121562601278086342964786) % 231928233984 = 601678870066 % 231928233984
    have h : 429767699937105647757164544 * t + 392121562601278086342964786 = 601678870066 + 231928233984 * (1853020188851841 * t + 1690702144648455) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1408455114326608488279558570802) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 392121562601278086342964786) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (30615181 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u28_r193403847_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1112195897641120512378535658290) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1112195897641120512378535658290) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 13408997608520453708267453, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1112195897641120512378535658290 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 13408997608520453708267453))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 13408997608520453708267453)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 13408997608520453708267453))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 6645305588977063914) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 309641385703851267228057394) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (429767699937105647757164544 * t + 309641385703851267228057394) % 695784701952 = 1967478423346 % 695784701952
    have h : 429767699937105647757164544 * t + 309641385703851267228057394 = 1967478423346 + 695784701952 * (617673396283947 * t + 445024710711749) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1112195897641120512378535658290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 309641385703851267228057394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (24175480 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_direct3_r264354599_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 1520208129318614533008054272818) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 1520208129318614533008054272818) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 18328126559107524751736765, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 1520208129318614533008054272818 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 18328126559107524751736765))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 18328126559107524751736765)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 18328126559107524751736765))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 9083154864709916650) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 423234209655721464329806642) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 429767699937105647757164544 * t + 423234209655721464329806642 = 132185465650 + 77309411328 * (5559060566555523 * t + 5474549636137689) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate3 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 1520208129318614533008054272818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 423234209655721464329806642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (33044324 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_direct12_r19970855_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1543675667650791810704955408384 * t + 114845198491025992451711812402) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1543675667650791810704955408384 * t + 114845198491025992451711812402) := by
    refine Or.inr (Or.inl ⟨18611058878891683674587136 * t + 1384611285819661367328701, ?_, ?_⟩)
    · show 1543675667650791810704955408384 * t + 114845198491025992451711812402 = Row314StratifiedPrice.parent (127 + 288 * (18611058878891683674587136 * t + 1384611285819661367328701))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 1384611285819661367328701)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (18611058878891683674587136 * t + 1384611285819661367328701))
          = 492454744210 + 297538935552 * (9223372036854775808 * t + 686193359477626858) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (429767699937105647757164544 * t + 31973527754972694679790386) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 429767699937105647757164544 * t + 31973527754972694679790386 = 136054711090 + 77309411328 * (5559060566555523 * t + 413578724837507) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate12 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1543675667650791810704955408384 * t + 114845198491025992451711812402) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (429767699937105647757164544 * t + 31973527754972694679790386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (2496356 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest4B2
