import Collatz.Community.Ledger.Row314FloorAtoms
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Remaining JointInterior Floor atoms (u <= 24) for cell-18 class 1
price-1 helper, extending Row314FloorAtoms (n-50219b513d). Each atom
z = r mod 2^u gives Floor(d) via a JointInterior receipt gate and
Floor(B) via clause 2 with a CompanionBook Foot gate; both rows not
Raised. Hence unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class1_u20_r994100_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (223332706546700204095045632 * t + 211730181652254458326532914) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (223332706546700204095045632 * t + 211730181652254458326532914) := by
    refine Or.inr (Or.inl ⟨2692572175765579235328 * t + 2552688339750367215549, ?_, ?_⟩)
    · show 223332706546700204095045632 * t + 211730181652254458326532914 = Row314StratifiedPrice.parent (127 + 288 * (2692572175765579235328 * t + 2552688339750367215549))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 2552688339750367215549)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 2552688339750367215549))
          = 6230707858 + 5509980288 * (72057594037927936 * t + 68314075940706912) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (62177039921456256909312 * t + 58946833899658048425778) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_37042,
      Row314JointInterior.PathData.b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (62177039921456256909312 * t + 58946833899658048425778) % 301989888 = 571723570 % 301989888
    have h : 62177039921456256909312 * t + 58946833899658048425778 = 571723570 + 301989888 * (205891132094649 * t + 195194727512391) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (223332706546700204095045632 * t + 211730181652254458326532914) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (62177039921456256909312 * t + 58946833899658048425778) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (124262 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u20_r411900_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (223332706546700204095045632 * t + 87729344563203346319262514) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (223332706546700204095045632 * t + 87729344563203346319262514) := by
    refine Or.inr (Or.inl ⟨2692572175765579235328 * t + 1057693679629669973949, ?_, ?_⟩)
    · show 223332706546700204095045632 * t + 87729344563203346319262514 = Row314StratifiedPrice.parent (127 + 288 * (2692572175765579235328 * t + 1057693679629669973949))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 1057693679629669973949)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 1057693679629669973949))
          = 6230707858 + 5509980288 * (72057594037927936 * t + 28305596585007712) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (62177039921456256909312 * t + 24424326573272709859378) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_22194,
      Row314JointInterior.PathData.b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (62177039921456256909312 * t + 24424326573272709859378) % 301989888 = 463603762 % 301989888
    have h : 62177039921456256909312 * t + 24424326573272709859378 = 463603762 + 301989888 * (205891132094649 * t + 80877961626557) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (223332706546700204095045632 * t + 87729344563203346319262514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (62177039921456256909312 * t + 24424326573272709859378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (51487 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u20_r120580_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (223332706546700204095045632 * t + 25682068952103432286356274) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (223332706546700204095045632 * t + 25682068952103432286356274) := by
    refine Or.inr (Or.inl ⟨2692572175765579235328 * t + 309631425444919852989, ?_, ?_⟩)
    · show 223332706546700204095045632 * t + 25682068952103432286356274 = Row314StratifiedPrice.parent (127 + 288 * (2692572175765579235328 * t + 309631425444919852989))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 309631425444919852989)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (2692572175765579235328 * t + 309631425444919852989))
          = 6230707858 + 5509980288 * (72057594037927936 * t + 8286238622276192) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (62177039921456256909312 * t + 7150027647950523615538) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103090,
      Row314JointInterior.PathData.b124416_103090Path,
      Row314JointInterior.b124416_103090[20]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (62177039921456256909312 * t + 7150027647950523615538) % 8153726976 = 23063578930 % 8153726976
    have h : 62177039921456256909312 * t + 7150027647950523615538 = 23063578930 + 8153726976 * (7625597484987 * t + 876903000183) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (223332706546700204095045632 * t + 25682068952103432286356274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (62177039921456256909312 * t + 7150027647950523615538) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (15072 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u21_r1466340_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (446665413093400408190091264 * t + 312311004920776438976332594) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (446665413093400408190091264 * t + 312311004920776438976332594) := by
    refine Or.inr (Or.inl ⟨5385144351531158470656 * t + 3765323651147478286269, ?_, ?_⟩)
    · show 446665413093400408190091264 * t + 312311004920776438976332594 = Row314StratifiedPrice.parent (127 + 288 * (5385144351531158470656 * t + 3765323651147478286269))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (5385144351531158470656 * t + 3765323651147478286269)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (5385144351531158470656 * t + 3765323651147478286269))
          = 6230707858 + 5509980288 * (144115188075855872 * t + 100766161634515552) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (124354079842912513818624 * t + 86949082027126637028658) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (124354079842912513818624 * t + 86949082027126637028658) % 603979776 = 1620665650 % 603979776
    have h : 124354079842912513818624 * t + 86949082027126637028658 = 1620665650 + 603979776 * (205891132094649 * t + 143960254104808) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (446665413093400408190091264 * t + 312311004920776438976332594) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (124354079842912513818624 * t + 86949082027126637028658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (183292 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u21_r1224820_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (446665413093400408190091264 * t + 260870465288781206114779954) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (446665413093400408190091264 * t + 260870465288781206114779954) := by
    refine Or.inr (Or.inl ⟨5385144351531158470656 * t + 3145139676031795019709, ?_, ?_⟩)
    · show 446665413093400408190091264 * t + 260870465288781206114779954 = Row314StratifiedPrice.parent (127 + 288 * (5385144351531158470656 * t + 3145139676031795019709))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (5385144351531158470656 * t + 3145139676031795019709)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (5385144351531158470656 * t + 3145139676031795019709))
          = 6230707858 + 5509980288 * (144115188075855872 * t + 84169033613236832) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (124354079842912513818624 * t + 72627756074758744602418) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_60594,
      Row314JointInterior.PathData.b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (124354079842912513818624 * t + 72627756074758744602418) % 603979776 = 1502115634 % 603979776
    have h : 124354079842912513818624 * t + 72627756074758744602418 = 1502115634 + 603979776 * (205891132094649 * t + 120248655601934) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (446665413093400408190091264 * t + 260870465288781206114779954) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (124354079842912513818624 * t + 72627756074758744602418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (153102 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r2413900_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 514128650389861412685726514) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 514128650389861412685726514) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 6198503211683321429949, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 514128650389861412685726514 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 6198503211683321429949))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 6198503211683321429949)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 6198503211683321429949))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 165881989010479712) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 143136211951877051683378) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_21682,
      Row314JointInterior.PathData.b41472_21682Path,
      Row314JointInterior.b41472_21682[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 143136211951877051683378) % 1207959552 = 3047461426 % 1207959552
    have h : 248708159685825027637248 * t + 143136211951877051683378 = 3047461426 + 1207959552 * (205891132094649 * t + 118494209276201) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 514128650389861412685726514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 143136211951877051683378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (301737 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r783124_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 166795106754110096583410482) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 166795106754110096583410482) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 2010936375797044953021, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 166795106754110096583410482 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 2010936375797044953021))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 2010936375797044953021)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 2010936375797044953021))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 53815915616852576) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 46436664704035456207666) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 46436664704035456207666) % 1207959552 = 3241331506 % 1207959552
    have h : 248708159685825027637248 * t + 46436664704035456207666 = 3241331506 + 1207959552 * (205891132094649 * t + 38442234781080) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 166795106754110096583410482) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 46436664704035456207666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (97890 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r1643852_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 350118694019628450303427378) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 350118694019628450303427378) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 4221145520105474179005, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 350118694019628450303427378 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 4221145520105474179005))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 4221145520105474179005)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 4221145520105474179005))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 112964693388876384) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 97474948259557613015602) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23140,
      Row314JointInterior.PathData.b41472_23140Path,
      Row314JointInterior.b41472_23140[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 97474948259557613015602) % 1207959552 = 1881969202 % 1207959552
    have h : 248708159685825027637248 * t + 97474948259557613015602 = 1881969202 + 1207959552 * (205891132094649 * t + 80693884243200) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 350118694019628450303427378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 97474948259557613015602) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (205481 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r3741004_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 796784107113028858493518642) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 796784107113028858493518642) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 9606289871636632649661, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 796784107113028858493518642 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 9606289871636632649661))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 9606289871636632649661)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 9606289871636632649661))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 257079881464732256) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 221829028102470126834226) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_2404,
      Row314JointInterior.PathData.b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 221829028102470126834226) % 1207959552 = 1277989426 % 1207959552
    have h : 248708159685825027637248 * t + 221829028102470126834226 = 1277989426 + 1207959552 * (205891132094649 * t + 183639450290525) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 796784107113028858493518642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 221829028102470126834226) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (467625 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r2692428_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 573451400566328654398473010) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 573451400566328654398473010) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 6913717695871053414333, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 573451400566328654398473010 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 6913717695871053414333))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 6913717695871053414333)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 6913717695871053414333))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 185022287426804320) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 159651988181013869924914) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_33508,
      Row314JointInterior.PathData.b41472_33508Path,
      Row314JointInterior.b41472_33508[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 159651988181013869924914) % 1207959552 = 2183959090 % 1207959552
    have h : 248708159685825027637248 * t + 159651988181013869924914 = 2183959090 + 1207959552 * (205891132094649 * t + 132166667266862) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 573451400566328654398473010) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 159651988181013869924914) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (336553 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u22_r595276_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (893330826186800816380182528 * t + 126785987472928246208381746) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (893330826186800816380182528 * t + 126785987472928246208381746) := by
    refine Or.inr (Or.inl ⟨10770288703062316941312 * t + 1528573344339894943677, ?_, ?_⟩)
    · show 893330826186800816380182528 * t + 126785987472928246208381746 = Row314StratifiedPrice.parent (127 + 288 * (10770288703062316941312 * t + 1528573344339894943677))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 1528573344339894943677)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (10770288703062316941312 * t + 1528573344339894943677))
          = 6230707858 + 5509980288 * (288230376151711744 * t + 40907099350948448) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (248708159685825027637248 * t + 35297908338101356106290) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_12772,
      Row314JointInterior.PathData.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (248708159685825027637248 * t + 35297908338101356106290) % 1207959552 = 1579979314 % 1207959552
    have h : 248708159685825027637248 * t + 35297908338101356106290 = 1579979314 + 1207959552 * (205891132094649 * t + 29221101219538) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (893330826186800816380182528 * t + 126785987472928246208381746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (248708159685825027637248 * t + 35297908338101356106290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (74409 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u23_r7531084_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1786661652373601632760365056 * t + 1604020611122769220218897202) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1786661652373601632760365056 * t + 1604020611122769220218897202) := by
    refine Or.inr (Or.inl ⟨21540577406124633882624 * t + 19338597259871349587901, ?_, ?_⟩)
    · show 1786661652373601632760365056 * t + 1604020611122769220218897202 = Row314StratifiedPrice.parent (127 + 288 * (21540577406124633882624 * t + 19338597259871349587901))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (21540577406124633882624 * t + 19338597259871349587901)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (21540577406124633882624 * t + 19338597259871349587901))
          = 6230707858 + 5509980288 * (576460752303423488 * t + 517532195852311136) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (497416319371650055274496 * t + 446568060338104864027186) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_37554,
      Row314JointInterior.PathData.b124416_37554Path,
      Row314JointInterior.b124416_37554[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (497416319371650055274496 * t + 446568060338104864027186) % 2415919104 = 5561070130 % 2415919104
    have h : 497416319371650055274496 * t + 446568060338104864027186 = 5561070130 + 2415919104 * (205891132094649 * t + 184843962531164) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1786661652373601632760365056 * t + 1604020611122769220218897202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (497416319371650055274496 * t + 446568060338104864027186) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (941385 + 1048576 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u24_r12981468_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (3573323304747203265520730112 * t + 2764879729049204733902570290) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (3573323304747203265520730112 * t + 2764879729049204733902570290) := by
    refine Or.inr (Or.inl ⟨43081154812249267765248 * t + 33334294572834740715453, ?_, ?_⟩)
    · show 3573323304747203265520730112 * t + 2764879729049204733902570290 = Row314StratifiedPrice.parent (127 + 288 * (43081154812249267765248 * t + 33334294572834740715453))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 33334294572834740715453)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 33334294572834740715453))
          = 6230707858 + 5509980288 * (1152921504606846976 * t + 892079732342577760) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (994832638743300110548992 * t + 769757551185946545849394) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (994832638743300110548992 * t + 769757551185946545849394) % 4831838208 = 13663044658 % 4831838208
    have h : 994832638743300110548992 * t + 769757551185946545849394 = 13663044658 + 4831838208 * (205891132094649 * t + 159309463200042) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (3573323304747203265520730112 * t + 2764879729049204733902570290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (994832638743300110548992 * t + 769757551185946545849394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (1622683 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u24_r10189372_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (3573323304747203265520730112 * t + 2170200510167392206195508018) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (3573323304747203265520730112 * t + 2170200510167392206195508018) := by
    refine Or.inr (Or.inl ⟨43081154812249267765248 * t + 26164647354448690757565, ?_, ?_⟩)
    · show 3573323304747203265520730112 * t + 2170200510167392206195508018 = Row314StratifiedPrice.parent (127 + 288 * (43081154812249267765248 * t + 26164647354448690757565))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 26164647354448690757565)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 26164647354448690757565))
          = 6230707858 + 5509980288 * (1152921504606846976 * t + 700208356225899104) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (994832638743300110548992 * t + 604195622955147510689842) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_4274,
      Row314JointInterior.PathData.b13824_4274Path,
      Row314JointInterior.b13824_4274[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (994832638743300110548992 * t + 604195622955147510689842) % 4831838208 = 11157647410 % 4831838208
    have h : 994832638743300110548992 * t + 604195622955147510689842 = 11157647410 + 4831838208 * (205891132094649 * t + 125044671809329) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (3573323304747203265520730112 * t + 2170200510167392206195508018) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (994832638743300110548992 * t + 604195622955147510689842) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (1273671 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u24_r14073932_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (3573323304747203265520730112 * t + 2997559994404156870673285938) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (3573323304747203265520730112 * t + 2997559994404156870673285938) := by
    refine Or.inr (Or.inl ⟨43081154812249267765248 * t + 36139563975744561037245, ?_, ?_⟩)
    · show 3573323304747203265520730112 * t + 2997559994404156870673285938 = Row314StratifiedPrice.parent (127 + 288 * (43081154812249267765248 * t + 36139563975744561037245))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 36139563975744561037245)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 36139563975744561037245))
          = 6230707858 + 5509980288 * (1152921504606846976 * t + 967153286775495264) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (994832638743300110548992 * t + 834537002308949349888562) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_75954,
      Row314JointInterior.PathData.b124416_75954Path,
      Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (994832638743300110548992 * t + 834537002308949349888562) % 4831838208 = 7781610034 % 4831838208
    have h : 994832638743300110548992 * t + 834537002308949349888562 = 7781610034 + 4831838208 * (205891132094649 * t + 172716255467166) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (3573323304747203265520730112 * t + 2997559994404156870673285938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (994832638743300110548992 * t + 834537002308949349888562) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (1759241 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u24_r13697972_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (3573323304747203265520730112 * t + 2917485527361903940288103218) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (3573323304747203265520730112 * t + 2917485527361903940288103218) := by
    refine Or.inr (Or.inl ⟨43081154812249267765248 * t + 35174160003880979218365, ?_, ?_⟩)
    · show 3573323304747203265520730112 * t + 2917485527361903940288103218 = Row314StratifiedPrice.parent (127 + 288 * (43081154812249267765248 * t + 35174160003880979218365))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 35174160003880979218365)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (43081154812249267765248 * t + 35174160003880979218365))
          = 6230707858 + 5509980288 * (1152921504606846976 * t + 941317512301828704) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (994832638743300110548992 * t + 812243835262525729333042) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (994832638743300110548992 * t + 812243835262525729333042) % 14495514624 = 34422054706 % 14495514624
    have h : 994832638743300110548992 * t + 812243835262525729333042 = 34422054706 + 14495514624 * (68630377364883 * t + 56034149620164) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (3573323304747203265520730112 * t + 2917485527361903940288103218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (994832638743300110548992 * t + 812243835262525729333042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (1712246 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest1
