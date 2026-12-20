import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314CrossedH2All

/-! Price-1 crossed helpers for Floor Kept classes (cells 18, 20, 28, 31, 34).
Note n-a7f420ceca: no uniform helper on the 25 Floor classes; helpers exist
only on sparse sub-subclasses. This file formalizes the generic payment
(a strictly smaller companion-five Floor row with crossed contacts pays at
the Middle rank via `Swapped`) and the cell-18 sparse witness contacts. -/

namespace CollatzConjecture.Row314FloorKeptPayment
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- Middle-rank price of a companion-five Floor row is 1. -/
theorem middle_price_floor {b : ℕ} (five : b % 2304 = 2098)
    (good : ¬ Row314OwnThreeFourFive.Raised b)
    (floor : Row314StratifiedPrice.Floor LowDonors b) :
    Row314MiddleRaise.price Row314MiddleFootprints.Allowed b = 1 := by
  rw [Row314MiddleRaise.at_floor floor]
  show Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade b = 1
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  refine Row314StratifiedPrice.at_floor grade five good ?_ floor
  rcases floor with low | clause | ⟨t, eq, low⟩
  · exact Row314JointPrice.keep_of_extra (Or.inl low)
  · exact Or.inr (Or.inl clause)
  · exact Or.inr (Or.inr ⟨t, eq, Or.inr (Or.inl low)⟩)

/-- Generic price-1 crossed payment at the Middle rank: a strictly smaller
companion-five Floor row `d` with crossed contacts pays `b` via `Swapped`. -/
theorem swapped_of_floor_helper (L : ℕ) {b d i j k l : ℕ}
    (liveB : Live b) (liveD : Live d)
    (fiveB : b % 2304 = 2098) (fiveD : d % 2304 = 2098)
    (goodB : ¬ Row314OwnThreeFourFive.Raised b)
    (goodD : ¬ Row314OwnThreeFourFive.Raised d)
    (floorB : Row314StratifiedPrice.Floor LowDonors b)
    (floorD : Row314StratifiedPrice.Floor LowDonors d)
    (lt : d < b)
    (up : shortcutStep^[i] (9 * b - 1) = shortcutStep^[j] d)
    (low : shortcutStep^[k] b = shortcutStep^[l] (9 * d - 1)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) b := by
  refine ⟨d, i, j, k, l, by omega, by omega, ?_, up, low⟩
  have wB : Row314MiddleFootprints.weight L b = b := by
    show Row314TariffBottom.weight Row314FootRank.high
      (Row314MiddleRaise.price Row314MiddleFootprints.Allowed) L b = b
    rw [Row314TariffBottom.weight, ThreeRow314Price.at_open314 liveB (by omega),
      middle_price_floor fiveB goodB floorB, one_mul]
  have wD : Row314MiddleFootprints.weight L d = d := by
    show Row314TariffBottom.weight Row314FootRank.high
      (Row314MiddleRaise.price Row314MiddleFootprints.Allowed) L d = d
    rw [Row314TariffBottom.weight, ThreeRow314Price.at_open314 liveD (by omega),
      middle_price_floor fiveD goodD floorD, one_mul]
  rw [wB, wD]; exact lt

theorem cell18_class0_low_contact (z : ℕ) :
    shortcutStep^[34] (7888395046188220416*z+3206462978931802930) = 19765548681086304*z+8034270562400705 := by
  have h1 : shortcutStep (7888395046188220416*z+3206462978931802930) = 3944197523094110208*z+1603231489465901465 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3944197523094110208*z+1603231489465901465) = 5916296284641165312*z+2404847234198852198 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (5916296284641165312*z+2404847234198852198) = 2958148142320582656*z+1202423617099426099 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2958148142320582656*z+1202423617099426099) = 4437222213480873984*z+1803635425649139149 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (4437222213480873984*z+1803635425649139149) = 6655833320221310976*z+2705453138473708724 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6655833320221310976*z+2705453138473708724) = 3327916660110655488*z+1352726569236854362 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3327916660110655488*z+1352726569236854362) = 1663958330055327744*z+676363284618427181 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1663958330055327744*z+676363284618427181) = 2495937495082991616*z+1014544926927640772 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (2495937495082991616*z+1014544926927640772) = 1247968747541495808*z+507272463463820386 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1247968747541495808*z+507272463463820386) = 623984373770747904*z+253636231731910193 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (623984373770747904*z+253636231731910193) = 935976560656121856*z+380454347597865290 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (935976560656121856*z+380454347597865290) = 467988280328060928*z+190227173798932645 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (467988280328060928*z+190227173798932645) = 701982420492091392*z+285340760698398968 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (701982420492091392*z+285340760698398968) = 350991210246045696*z+142670380349199484 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (350991210246045696*z+142670380349199484) = 175495605123022848*z+71335190174599742 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (175495605123022848*z+71335190174599742) = 87747802561511424*z+35667595087299871 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (87747802561511424*z+35667595087299871) = 131621703842267136*z+53501392630949807 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (131621703842267136*z+53501392630949807) = 197432555763400704*z+80252088946424711 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (197432555763400704*z+80252088946424711) = 296148833645101056*z+120378133419637067 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (296148833645101056*z+120378133419637067) = 444223250467651584*z+180567200129455601 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (444223250467651584*z+180567200129455601) = 666334875701477376*z+270850800194183402 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (666334875701477376*z+270850800194183402) = 333167437850738688*z+135425400097091701 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (333167437850738688*z+135425400097091701) = 499751156776108032*z+203138100145637552 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (499751156776108032*z+203138100145637552) = 249875578388054016*z+101569050072818776 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (249875578388054016*z+101569050072818776) = 124937789194027008*z+50784525036409388 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (124937789194027008*z+50784525036409388) = 62468894597013504*z+25392262518204694 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (62468894597013504*z+25392262518204694) = 31234447298506752*z+12696131259102347 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (31234447298506752*z+12696131259102347) = 46851670947760128*z+19044196888653521 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (46851670947760128*z+19044196888653521) = 70277506421640192*z+28566295332980282 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (70277506421640192*z+28566295332980282) = 35138753210820096*z+14283147666490141 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (35138753210820096*z+14283147666490141) = 52708129816230144*z+21424721499735212 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (52708129816230144*z+21424721499735212) = 26354064908115072*z+10712360749867606 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (26354064908115072*z+10712360749867606) = 13177032454057536*z+5356180374933803 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (13177032454057536*z+5356180374933803) = 19765548681086304*z+8034270562400705 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
theorem cell18_class0_up_contact (z : ℕ) :
    shortcutStep^[34] (70995555415693983744*z+28858166810386226369) = 2196172075676256*z+892696729155634 := by
  have h1 : shortcutStep (70995555415693983744*z+28858166810386226369) = 106493333123540975616*z+43287250215579339554 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (106493333123540975616*z+43287250215579339554) = 53246666561770487808*z+21643625107789669777 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (53246666561770487808*z+21643625107789669777) = 79869999842655731712*z+32465437661684504666 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (79869999842655731712*z+32465437661684504666) = 39934999921327865856*z+16232718830842252333 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (39934999921327865856*z+16232718830842252333) = 59902499881991798784*z+24349078246263378500 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (59902499881991798784*z+24349078246263378500) = 29951249940995899392*z+12174539123131689250 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (29951249940995899392*z+12174539123131689250) = 14975624970497949696*z+6087269561565844625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (14975624970497949696*z+6087269561565844625) = 22463437455746924544*z+9130904342348766938 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (22463437455746924544*z+9130904342348766938) = 11231718727873462272*z+4565452171174383469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (11231718727873462272*z+4565452171174383469) = 16847578091810193408*z+6848178256761575204 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (16847578091810193408*z+6848178256761575204) = 8423789045905096704*z+3424089128380787602 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (8423789045905096704*z+3424089128380787602) = 4211894522952548352*z+1712044564190393801 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (4211894522952548352*z+1712044564190393801) = 6317841784428822528*z+2568066846285590702 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (6317841784428822528*z+2568066846285590702) = 3158920892214411264*z+1284033423142795351 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (3158920892214411264*z+1284033423142795351) = 4738381338321616896*z+1926050134714193027 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (4738381338321616896*z+1926050134714193027) = 7107572007482425344*z+2889075202071289541 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (7107572007482425344*z+2889075202071289541) = 10661358011223638016*z+4333612803106934312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (10661358011223638016*z+4333612803106934312) = 5330679005611819008*z+2166806401553467156 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (5330679005611819008*z+2166806401553467156) = 2665339502805909504*z+1083403200776733578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (2665339502805909504*z+1083403200776733578) = 1332669751402954752*z+541701600388366789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (1332669751402954752*z+541701600388366789) = 1999004627104432128*z+812552400582550184 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (1999004627104432128*z+812552400582550184) = 999502313552216064*z+406276200291275092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (999502313552216064*z+406276200291275092) = 499751156776108032*z+203138100145637546 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (499751156776108032*z+203138100145637546) = 249875578388054016*z+101569050072818773 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (249875578388054016*z+101569050072818773) = 374813367582081024*z+152353575109228160 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (374813367582081024*z+152353575109228160) = 187406683791040512*z+76176787554614080 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (187406683791040512*z+76176787554614080) = 93703341895520256*z+38088393777307040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (93703341895520256*z+38088393777307040) = 46851670947760128*z+19044196888653520 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (46851670947760128*z+19044196888653520) = 23425835473880064*z+9522098444326760 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (23425835473880064*z+9522098444326760) = 11712917736940032*z+4761049222163380 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (11712917736940032*z+4761049222163380) = 5856458868470016*z+2380524611081690 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (5856458868470016*z+2380524611081690) = 2928229434235008*z+1190262305540845 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (2928229434235008*z+1190262305540845) = 4392344151352512*z+1785393458311268 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (4392344151352512*z+1785393458311268) = 2196172075676256*z+892696729155634 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- Cell-18 Floor class 0 (q = 0 mod 3^13, subclass s = 13+32*(0+8*w)):
crossed helper pays at Middle rank whenever both rows are Floor.
Exact Floor density of helper within class: 5.433e-07 (classify.md). -/
theorem cell18_class0_swapped_of_floor (L w : ℕ)
    (floorB : Row314StratifiedPrice.Floor LowDonors (7888395046188220416 * (0 + 8 * w) + 3206462978931802930))
    (floorD : Row314StratifiedPrice.Floor LowDonors (2196172075676256 * (0 + 8 * w) + 892696729155634))
    (goodB : ¬ Row314OwnThreeFourFive.Raised (7888395046188220416 * (0 + 8 * w) + 3206462978931802930))
    (goodD : ¬ Row314OwnThreeFourFive.Raised (2196172075676256 * (0 + 8 * w) + 892696729155634)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (7888395046188220416 * (0 + 8 * w) + 3206462978931802930) := by
  have liveB : Live (7888395046188220416 * (0 + 8 * w) + 3206462978931802930) := by
    have h : 7888395046188220416 * (0 + 8 * w) + 3206462978931802930 = 2098 + 2304 * (27390260577042432 * w + 1391694001272483) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  have liveD : Live (2196172075676256 * (0 + 8 * w) + 892696729155634) := by
    have h : 2196172075676256 * (0 + 8 * w) + 892696729155634 = 2098 + 2304 * (7625597484987 * w + 387455177584) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  refine swapped_of_floor_helper (i := 34) (j := 0) (k := 34) (l := 0) L liveB liveD (by omega) (by omega)
    goodB goodD
    floorB floorD (by omega) ?_ ?_
  · have up := cell18_class0_up_contact (0 + 8 * w)
    have e1 : 9 * (7888395046188220416 * (0 + 8 * w) + 3206462978931802930) - 1 = 70995555415693983744 * (0 + 8 * w) + 28858166810386226369  := by omega
    rw [e1]; exact up
  · have low := cell18_class0_low_contact (0 + 8 * w)
    have e2 : 9 * (2196172075676256 * (0 + 8 * w) + 892696729155634) - 1 = 19765548681086304 * (0 + 8 * w) + 8034270562400705  := by omega
    rw [e2]; exact low
theorem cell18_class1_low_contact (z : ℕ) :
    shortcutStep^[34] (212986666247081951232*z+136736030290606801714) = 533669814389330208*z+342612489276059201 := by
  have h1 : shortcutStep (212986666247081951232*z+136736030290606801714) = 106493333123540975616*z+68368015145303400857 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (106493333123540975616*z+68368015145303400857) = 159739999685311463424*z+102552022717955101286 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (159739999685311463424*z+102552022717955101286) = 79869999842655731712*z+51276011358977550643 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (79869999842655731712*z+51276011358977550643) = 119804999763983597568*z+76914017038466325965 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (119804999763983597568*z+76914017038466325965) = 179707499645975396352*z+115371025557699488948 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (179707499645975396352*z+115371025557699488948) = 89853749822987698176*z+57685512778849744474 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (89853749822987698176*z+57685512778849744474) = 44926874911493849088*z+28842756389424872237 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (44926874911493849088*z+28842756389424872237) = 67390312367240773632*z+43264134584137308356 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (67390312367240773632*z+43264134584137308356) = 33695156183620386816*z+21632067292068654178 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (33695156183620386816*z+21632067292068654178) = 16847578091810193408*z+10816033646034327089 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (16847578091810193408*z+10816033646034327089) = 25271367137715290112*z+16224050469051490634 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (25271367137715290112*z+16224050469051490634) = 12635683568857645056*z+8112025234525745317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (12635683568857645056*z+8112025234525745317) = 18953525353286467584*z+12168037851788617976 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (18953525353286467584*z+12168037851788617976) = 9476762676643233792*z+6084018925894308988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (9476762676643233792*z+6084018925894308988) = 4738381338321616896*z+3042009462947154494 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (4738381338321616896*z+3042009462947154494) = 2369190669160808448*z+1521004731473577247 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (2369190669160808448*z+1521004731473577247) = 3553786003741212672*z+2281507097210365871 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (3553786003741212672*z+2281507097210365871) = 5330679005611819008*z+3422260645815548807 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (5330679005611819008*z+3422260645815548807) = 7996018508417728512*z+5133390968723323211 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (7996018508417728512*z+5133390968723323211) = 11994027762626592768*z+7700086453084984817 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (11994027762626592768*z+7700086453084984817) = 17991041643939889152*z+11550129679627477226 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (17991041643939889152*z+11550129679627477226) = 8995520821969944576*z+5775064839813738613 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (8995520821969944576*z+5775064839813738613) = 13493281232954916864*z+8662597259720607920 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (13493281232954916864*z+8662597259720607920) = 6746640616477458432*z+4331298629860303960 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (6746640616477458432*z+4331298629860303960) = 3373320308238729216*z+2165649314930151980 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (3373320308238729216*z+2165649314930151980) = 1686660154119364608*z+1082824657465075990 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (1686660154119364608*z+1082824657465075990) = 843330077059682304*z+541412328732537995 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (843330077059682304*z+541412328732537995) = 1264995115589523456*z+812118493098806993 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (1264995115589523456*z+812118493098806993) = 1897492673384285184*z+1218177739648210490 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (1897492673384285184*z+1218177739648210490) = 948746336692142592*z+609088869824105245 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (948746336692142592*z+609088869824105245) = 1423119505038213888*z+913633304736157868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (1423119505038213888*z+913633304736157868) = 711559752519106944*z+456816652368078934 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (711559752519106944*z+456816652368078934) = 355779876259553472*z+228408326184039467 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (355779876259553472*z+228408326184039467) = 533669814389330208*z+342612489276059201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
theorem cell18_class1_up_contact (z : ℕ) :
    shortcutStep^[34] (1916879996223737561088*z+1230624272615461215425) = 59296646043258912*z+38068054364006578 := by
  have h1 : shortcutStep (1916879996223737561088*z+1230624272615461215425) = 2875319994335606341632*z+1845936408923191823138 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2875319994335606341632*z+1845936408923191823138) = 1437659997167803170816*z+922968204461595911569 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1437659997167803170816*z+922968204461595911569) = 2156489995751704756224*z+1384452306692393867354 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2156489995751704756224*z+1384452306692393867354) = 1078244997875852378112*z+692226153346196933677 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1078244997875852378112*z+692226153346196933677) = 1617367496813778567168*z+1038339230019295400516 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1617367496813778567168*z+1038339230019295400516) = 808683748406889283584*z+519169615009647700258 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (808683748406889283584*z+519169615009647700258) = 404341874203444641792*z+259584807504823850129 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (404341874203444641792*z+259584807504823850129) = 606512811305166962688*z+389377211257235775194 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (606512811305166962688*z+389377211257235775194) = 303256405652583481344*z+194688605628617887597 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (303256405652583481344*z+194688605628617887597) = 454884608478875222016*z+292032908442926831396 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (454884608478875222016*z+292032908442926831396) = 227442304239437611008*z+146016454221463415698 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (227442304239437611008*z+146016454221463415698) = 113721152119718805504*z+73008227110731707849 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (113721152119718805504*z+73008227110731707849) = 170581728179578208256*z+109512340666097561774 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (170581728179578208256*z+109512340666097561774) = 85290864089789104128*z+54756170333048780887 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (85290864089789104128*z+54756170333048780887) = 127936296134683656192*z+82134255499573171331 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (127936296134683656192*z+82134255499573171331) = 191904444202025484288*z+123201383249359756997 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (191904444202025484288*z+123201383249359756997) = 287856666303038226432*z+184802074874039635496 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (287856666303038226432*z+184802074874039635496) = 143928333151519113216*z+92401037437019817748 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (143928333151519113216*z+92401037437019817748) = 71964166575759556608*z+46200518718509908874 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (71964166575759556608*z+46200518718509908874) = 35982083287879778304*z+23100259359254954437 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (35982083287879778304*z+23100259359254954437) = 53973124931819667456*z+34650389038882431656 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (53973124931819667456*z+34650389038882431656) = 26986562465909833728*z+17325194519441215828 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (26986562465909833728*z+17325194519441215828) = 13493281232954916864*z+8662597259720607914 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (13493281232954916864*z+8662597259720607914) = 6746640616477458432*z+4331298629860303957 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (6746640616477458432*z+4331298629860303957) = 10119960924716187648*z+6496947944790455936 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (10119960924716187648*z+6496947944790455936) = 5059980462358093824*z+3248473972395227968 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (5059980462358093824*z+3248473972395227968) = 2529990231179046912*z+1624236986197613984 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (2529990231179046912*z+1624236986197613984) = 1264995115589523456*z+812118493098806992 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (1264995115589523456*z+812118493098806992) = 632497557794761728*z+406059246549403496 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (632497557794761728*z+406059246549403496) = 316248778897380864*z+203029623274701748 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (316248778897380864*z+203029623274701748) = 158124389448690432*z+101514811637350874 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (158124389448690432*z+101514811637350874) = 79062194724345216*z+50757405818675437 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (79062194724345216*z+50757405818675437) = 118593292086517824*z+76136108728013156 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (118593292086517824*z+76136108728013156) = 59296646043258912*z+38068054364006578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- Cell-18 Floor class 1 (q = 4 mod 3^16, subclass s = 20+32*(4+8*w)):
crossed helper pays at Middle rank whenever both rows are Floor.
Exact Floor density of helper within class: 5.433e-07 (classify.md). -/
theorem cell18_class1_swapped_of_floor (L w : ℕ)
    (floorB : Row314StratifiedPrice.Floor LowDonors (212986666247081951232 * (4 + 8 * w) + 136736030290606801714))
    (floorD : Row314StratifiedPrice.Floor LowDonors (59296646043258912 * (4 + 8 * w) + 38068054364006578))
    (goodB : ¬ Row314OwnThreeFourFive.Raised (212986666247081951232 * (4 + 8 * w) + 136736030290606801714))
    (goodD : ¬ Row314OwnThreeFourFive.Raised (59296646043258912 * (4 + 8 * w) + 38068054364006578)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (212986666247081951232 * (4 + 8 * w) + 136736030290606801714) := by
  have liveB : Live (212986666247081951232 * (4 + 8 * w) + 136736030290606801714) := by
    have h : 212986666247081951232 * (4 + 8 * w) + 136736030290606801714 = 2098 + 2304 * (739537035580145664 * w + 429115753159259811) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  have liveD : Live (59296646043258912 * (4 + 8 * w) + 38068054364006578) := by
    have h : 59296646043258912 * (4 + 8 * w) + 38068054364006578 = 2098 + 2304 * (205891132094649 * w + 119468159087257) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  refine swapped_of_floor_helper (i := 34) (j := 0) (k := 34) (l := 0) L liveB liveD (by omega) (by omega)
    goodB goodD
    floorB floorD (by omega) ?_ ?_
  · have up := cell18_class1_up_contact (4 + 8 * w)
    have e1 : 9 * (212986666247081951232 * (4 + 8 * w) + 136736030290606801714) - 1 = 1916879996223737561088 * (4 + 8 * w) + 1230624272615461215425  := by omega
    rw [e1]; exact up
  · have low := cell18_class1_low_contact (4 + 8 * w)
    have e2 : 9 * (59296646043258912 * (4 + 8 * w) + 38068054364006578) - 1 = 533669814389330208 * (4 + 8 * w) + 342612489276059201  := by omega
    rw [e2]; exact low
theorem cell18_class2_low_contact (z : ℕ) :
    shortcutStep^[34] (638959998741245853696*z+125405805408689046322) = 1601009443167990624*z+314222923317465953 := by
  have h1 : shortcutStep (638959998741245853696*z+125405805408689046322) = 319479999370622926848*z+62702902704344523161 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (319479999370622926848*z+62702902704344523161) = 479219999055934390272*z+94054354056516784742 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (479219999055934390272*z+94054354056516784742) = 239609999527967195136*z+47027177028258392371 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (239609999527967195136*z+47027177028258392371) = 359414999291950792704*z+70540765542387588557 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (359414999291950792704*z+70540765542387588557) = 539122498937926189056*z+105811148313581382836 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (539122498937926189056*z+105811148313581382836) = 269561249468963094528*z+52905574156790691418 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (269561249468963094528*z+52905574156790691418) = 134780624734481547264*z+26452787078395345709 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (134780624734481547264*z+26452787078395345709) = 202170937101722320896*z+39679180617593018564 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (202170937101722320896*z+39679180617593018564) = 101085468550861160448*z+19839590308796509282 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (101085468550861160448*z+19839590308796509282) = 50542734275430580224*z+9919795154398254641 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (50542734275430580224*z+9919795154398254641) = 75814101413145870336*z+14879692731597381962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (75814101413145870336*z+14879692731597381962) = 37907050706572935168*z+7439846365798690981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (37907050706572935168*z+7439846365798690981) = 56860576059859402752*z+11159769548698036472 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (56860576059859402752*z+11159769548698036472) = 28430288029929701376*z+5579884774349018236 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (28430288029929701376*z+5579884774349018236) = 14215144014964850688*z+2789942387174509118 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (14215144014964850688*z+2789942387174509118) = 7107572007482425344*z+1394971193587254559 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (7107572007482425344*z+1394971193587254559) = 10661358011223638016*z+2092456790380881839 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (10661358011223638016*z+2092456790380881839) = 15992037016835457024*z+3138685185571322759 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (15992037016835457024*z+3138685185571322759) = 23988055525253185536*z+4708027778356984139 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (23988055525253185536*z+4708027778356984139) = 35982083287879778304*z+7062041667535476209 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (35982083287879778304*z+7062041667535476209) = 53973124931819667456*z+10593062501303214314 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (53973124931819667456*z+10593062501303214314) = 26986562465909833728*z+5296531250651607157 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (26986562465909833728*z+5296531250651607157) = 40479843698864750592*z+7944796875977410736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (40479843698864750592*z+7944796875977410736) = 20239921849432375296*z+3972398437988705368 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (20239921849432375296*z+3972398437988705368) = 10119960924716187648*z+1986199218994352684 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (10119960924716187648*z+1986199218994352684) = 5059980462358093824*z+993099609497176342 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (5059980462358093824*z+993099609497176342) = 2529990231179046912*z+496549804748588171 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (2529990231179046912*z+496549804748588171) = 3794985346768570368*z+744824707122882257 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (3794985346768570368*z+744824707122882257) = 5692478020152855552*z+1117237060684323386 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (5692478020152855552*z+1117237060684323386) = 2846239010076427776*z+558618530342161693 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (2846239010076427776*z+558618530342161693) = 4269358515114641664*z+837927795513242540 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (4269358515114641664*z+837927795513242540) = 2134679257557320832*z+418963897756621270 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (2134679257557320832*z+418963897756621270) = 1067339628778660416*z+209481948878310635 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (1067339628778660416*z+209481948878310635) = 1601009443167990624*z+314222923317465953 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
theorem cell18_class2_up_contact (z : ℕ) :
    shortcutStep^[34] (5750639988671212683264*z+1128652248678201416897) = 177889938129776736*z+34913658146385106 := by
  have h1 : shortcutStep (5750639988671212683264*z+1128652248678201416897) = 8625959983006819024896*z+1692978373017302125346 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (8625959983006819024896*z+1692978373017302125346) = 4312979991503409512448*z+846489186508651062673 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4312979991503409512448*z+846489186508651062673) = 6469469987255114268672*z+1269733779762976594010 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6469469987255114268672*z+1269733779762976594010) = 3234734993627557134336*z+634866889881488297005 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3234734993627557134336*z+634866889881488297005) = 4852102490441335701504*z+952300334822232445508 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4852102490441335701504*z+952300334822232445508) = 2426051245220667850752*z+476150167411116222754 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2426051245220667850752*z+476150167411116222754) = 1213025622610333925376*z+238075083705558111377 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1213025622610333925376*z+238075083705558111377) = 1819538433915500888064*z+357112625558337167066 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1819538433915500888064*z+357112625558337167066) = 909769216957750444032*z+178556312779168583533 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (909769216957750444032*z+178556312779168583533) = 1364653825436625666048*z+267834469168752875300 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1364653825436625666048*z+267834469168752875300) = 682326912718312833024*z+133917234584376437650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (682326912718312833024*z+133917234584376437650) = 341163456359156416512*z+66958617292188218825 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (341163456359156416512*z+66958617292188218825) = 511745184538734624768*z+100437925938282328238 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (511745184538734624768*z+100437925938282328238) = 255872592269367312384*z+50218962969141164119 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (255872592269367312384*z+50218962969141164119) = 383808888404050968576*z+75328444453711746179 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (383808888404050968576*z+75328444453711746179) = 575713332606076452864*z+112992666680567619269 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (575713332606076452864*z+112992666680567619269) = 863569998909114679296*z+169489000020851428904 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (863569998909114679296*z+169489000020851428904) = 431784999454557339648*z+84744500010425714452 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (431784999454557339648*z+84744500010425714452) = 215892499727278669824*z+42372250005212857226 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (215892499727278669824*z+42372250005212857226) = 107946249863639334912*z+21186125002606428613 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (107946249863639334912*z+21186125002606428613) = 161919374795459002368*z+31779187503909642920 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (161919374795459002368*z+31779187503909642920) = 80959687397729501184*z+15889593751954821460 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (80959687397729501184*z+15889593751954821460) = 40479843698864750592*z+7944796875977410730 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (40479843698864750592*z+7944796875977410730) = 20239921849432375296*z+3972398437988705365 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (20239921849432375296*z+3972398437988705365) = 30359882774148562944*z+5958597656983058048 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (30359882774148562944*z+5958597656983058048) = 15179941387074281472*z+2979298828491529024 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (15179941387074281472*z+2979298828491529024) = 7589970693537140736*z+1489649414245764512 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (7589970693537140736*z+1489649414245764512) = 3794985346768570368*z+744824707122882256 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (3794985346768570368*z+744824707122882256) = 1897492673384285184*z+372412353561441128 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (1897492673384285184*z+372412353561441128) = 948746336692142592*z+186206176780720564 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (948746336692142592*z+186206176780720564) = 474373168346071296*z+93103088390360282 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (474373168346071296*z+93103088390360282) = 237186584173035648*z+46551544195180141 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (237186584173035648*z+46551544195180141) = 355779876259553472*z+69827316292770212 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (355779876259553472*z+69827316292770212) = 177889938129776736*z+34913658146385106 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- Cell-18 Floor class 2 (q = 1 mod 3^17, subclass s = 6+32*(1+8*w)):
crossed helper pays at Middle rank whenever both rows are Floor.
Exact Floor density of helper within class: 5.433e-07 (classify.md). -/
theorem cell18_class2_swapped_of_floor (L w : ℕ)
    (floorB : Row314StratifiedPrice.Floor LowDonors (638959998741245853696 * (1 + 8 * w) + 125405805408689046322))
    (floorD : Row314StratifiedPrice.Floor LowDonors (177889938129776736 * (1 + 8 * w) + 34913658146385106))
    (goodB : ¬ Row314OwnThreeFourFive.Raised (638959998741245853696 * (1 + 8 * w) + 125405805408689046322))
    (goodD : ¬ Row314OwnThreeFourFive.Raised (177889938129776736 * (1 + 8 * w) + 34913658146385106)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (638959998741245853696 * (1 + 8 * w) + 125405805408689046322) := by
  have liveB : Live (638959998741245853696 * (1 + 8 * w) + 125405805408689046322) := by
    have h : 638959998741245853696 * (1 + 8 * w) + 125405805408689046322 = 2098 + 2304 * (2218611106740436992 * w + 331755991384520355) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  have liveD : Live (177889938129776736 * (1 + 8 * w) + 34913658146385106) := by
    have h : 177889938129776736 * (1 + 8 * w) + 34913658146385106 = 2098 + 2304 * (617673396283947 * w + 92362671994861) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  refine swapped_of_floor_helper (i := 34) (j := 0) (k := 34) (l := 0) L liveB liveD (by omega) (by omega)
    goodB goodD
    floorB floorD (by omega) ?_ ?_
  · have up := cell18_class2_up_contact (1 + 8 * w)
    have e1 : 9 * (638959998741245853696 * (1 + 8 * w) + 125405805408689046322) - 1 = 5750639988671212683264 * (1 + 8 * w) + 1128652248678201416897  := by omega
    rw [e1]; exact up
  · have low := cell18_class2_low_contact (1 + 8 * w)
    have e2 : 9 * (177889938129776736 * (1 + 8 * w) + 34913658146385106) - 1 = 1601009443167990624 * (1 + 8 * w) + 314222923317465953  := by omega
    rw [e2]; exact low
theorem cell18_class3_low_contact (z : ℕ) :
    shortcutStep^[34] (638959998741245853696*z+255183835198101635890) = 1601009443167990624*z+639401106017330945 := by
  have h1 : shortcutStep (638959998741245853696*z+255183835198101635890) = 319479999370622926848*z+127591917599050817945 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (319479999370622926848*z+127591917599050817945) = 479219999055934390272*z+191387876398576226918 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (479219999055934390272*z+191387876398576226918) = 239609999527967195136*z+95693938199288113459 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (239609999527967195136*z+95693938199288113459) = 359414999291950792704*z+143540907298932170189 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (359414999291950792704*z+143540907298932170189) = 539122498937926189056*z+215311360948398255284 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (539122498937926189056*z+215311360948398255284) = 269561249468963094528*z+107655680474199127642 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (269561249468963094528*z+107655680474199127642) = 134780624734481547264*z+53827840237099563821 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (134780624734481547264*z+53827840237099563821) = 202170937101722320896*z+80741760355649345732 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (202170937101722320896*z+80741760355649345732) = 101085468550861160448*z+40370880177824672866 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (101085468550861160448*z+40370880177824672866) = 50542734275430580224*z+20185440088912336433 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (50542734275430580224*z+20185440088912336433) = 75814101413145870336*z+30278160133368504650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (75814101413145870336*z+30278160133368504650) = 37907050706572935168*z+15139080066684252325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (37907050706572935168*z+15139080066684252325) = 56860576059859402752*z+22708620100026378488 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (56860576059859402752*z+22708620100026378488) = 28430288029929701376*z+11354310050013189244 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (28430288029929701376*z+11354310050013189244) = 14215144014964850688*z+5677155025006594622 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (14215144014964850688*z+5677155025006594622) = 7107572007482425344*z+2838577512503297311 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (7107572007482425344*z+2838577512503297311) = 10661358011223638016*z+4257866268754945967 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (10661358011223638016*z+4257866268754945967) = 15992037016835457024*z+6386799403132418951 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (15992037016835457024*z+6386799403132418951) = 23988055525253185536*z+9580199104698628427 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (23988055525253185536*z+9580199104698628427) = 35982083287879778304*z+14370298657047942641 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (35982083287879778304*z+14370298657047942641) = 53973124931819667456*z+21555447985571913962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (53973124931819667456*z+21555447985571913962) = 26986562465909833728*z+10777723992785956981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (26986562465909833728*z+10777723992785956981) = 40479843698864750592*z+16166585989178935472 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (40479843698864750592*z+16166585989178935472) = 20239921849432375296*z+8083292994589467736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (20239921849432375296*z+8083292994589467736) = 10119960924716187648*z+4041646497294733868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (10119960924716187648*z+4041646497294733868) = 5059980462358093824*z+2020823248647366934 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (5059980462358093824*z+2020823248647366934) = 2529990231179046912*z+1010411624323683467 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (2529990231179046912*z+1010411624323683467) = 3794985346768570368*z+1515617436485525201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (3794985346768570368*z+1515617436485525201) = 5692478020152855552*z+2273426154728287802 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (5692478020152855552*z+2273426154728287802) = 2846239010076427776*z+1136713077364143901 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (2846239010076427776*z+1136713077364143901) = 4269358515114641664*z+1705069616046215852 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (4269358515114641664*z+1705069616046215852) = 2134679257557320832*z+852534808023107926 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (2134679257557320832*z+852534808023107926) = 1067339628778660416*z+426267404011553963 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (1067339628778660416*z+426267404011553963) = 1601009443167990624*z+639401106017330945 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
theorem cell18_class3_up_contact (z : ℕ) :
    shortcutStep^[34] (5750639988671212683264*z+2296654516782914723009) = 177889938129776736*z+71044567335258994 := by
  have h1 : shortcutStep (5750639988671212683264*z+2296654516782914723009) = 8625959983006819024896*z+3444981775174372084514 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (8625959983006819024896*z+3444981775174372084514) = 4312979991503409512448*z+1722490887587186042257 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4312979991503409512448*z+1722490887587186042257) = 6469469987255114268672*z+2583736331380779063386 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6469469987255114268672*z+2583736331380779063386) = 3234734993627557134336*z+1291868165690389531693 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3234734993627557134336*z+1291868165690389531693) = 4852102490441335701504*z+1937802248535584297540 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4852102490441335701504*z+1937802248535584297540) = 2426051245220667850752*z+968901124267792148770 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2426051245220667850752*z+968901124267792148770) = 1213025622610333925376*z+484450562133896074385 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1213025622610333925376*z+484450562133896074385) = 1819538433915500888064*z+726675843200844111578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1819538433915500888064*z+726675843200844111578) = 909769216957750444032*z+363337921600422055789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (909769216957750444032*z+363337921600422055789) = 1364653825436625666048*z+545006882400633083684 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1364653825436625666048*z+545006882400633083684) = 682326912718312833024*z+272503441200316541842 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (682326912718312833024*z+272503441200316541842) = 341163456359156416512*z+136251720600158270921 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (341163456359156416512*z+136251720600158270921) = 511745184538734624768*z+204377580900237406382 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (511745184538734624768*z+204377580900237406382) = 255872592269367312384*z+102188790450118703191 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (255872592269367312384*z+102188790450118703191) = 383808888404050968576*z+153283185675178054787 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (383808888404050968576*z+153283185675178054787) = 575713332606076452864*z+229924778512767082181 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (575713332606076452864*z+229924778512767082181) = 863569998909114679296*z+344887167769150623272 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (863569998909114679296*z+344887167769150623272) = 431784999454557339648*z+172443583884575311636 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (431784999454557339648*z+172443583884575311636) = 215892499727278669824*z+86221791942287655818 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (215892499727278669824*z+86221791942287655818) = 107946249863639334912*z+43110895971143827909 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (107946249863639334912*z+43110895971143827909) = 161919374795459002368*z+64666343956715741864 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (161919374795459002368*z+64666343956715741864) = 80959687397729501184*z+32333171978357870932 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (80959687397729501184*z+32333171978357870932) = 40479843698864750592*z+16166585989178935466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (40479843698864750592*z+16166585989178935466) = 20239921849432375296*z+8083292994589467733 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (20239921849432375296*z+8083292994589467733) = 30359882774148562944*z+12124939491884201600 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (30359882774148562944*z+12124939491884201600) = 15179941387074281472*z+6062469745942100800 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (15179941387074281472*z+6062469745942100800) = 7589970693537140736*z+3031234872971050400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (7589970693537140736*z+3031234872971050400) = 3794985346768570368*z+1515617436485525200 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (3794985346768570368*z+1515617436485525200) = 1897492673384285184*z+757808718242762600 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (1897492673384285184*z+757808718242762600) = 948746336692142592*z+378904359121381300 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (948746336692142592*z+378904359121381300) = 474373168346071296*z+189452179560690650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (474373168346071296*z+189452179560690650) = 237186584173035648*z+94726089780345325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (237186584173035648*z+94726089780345325) = 355779876259553472*z+142089134670517988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (355779876259553472*z+142089134670517988) = 177889938129776736*z+71044567335258994 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- Cell-18 Floor class 3 (q = 2 mod 3^17, subclass s = 12+32*(2+8*w)):
crossed helper pays at Middle rank whenever both rows are Floor.
Exact Floor density of helper within class: 5.433e-07 (classify.md). -/
theorem cell18_class3_swapped_of_floor (L w : ℕ)
    (floorB : Row314StratifiedPrice.Floor LowDonors (638959998741245853696 * (2 + 8 * w) + 255183835198101635890))
    (floorD : Row314StratifiedPrice.Floor LowDonors (177889938129776736 * (2 + 8 * w) + 71044567335258994))
    (goodB : ¬ Row314OwnThreeFourFive.Raised (638959998741245853696 * (2 + 8 * w) + 255183835198101635890))
    (goodD : ¬ Row314OwnThreeFourFive.Raised (177889938129776736 * (2 + 8 * w) + 71044567335258994)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (638959998741245853696 * (2 + 8 * w) + 255183835198101635890) := by
  have liveB : Live (638959998741245853696 * (2 + 8 * w) + 255183835198101635890) := by
    have h : 638959998741245853696 * (2 + 8 * w) + 255183835198101635890 = 2098 + 2304 * (2218611106740436992 * w + 665409649600951971) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  have liveD : Live (177889938129776736 * (2 + 8 * w) + 71044567335258994) := by
    have h : 177889938129776736 * (2 + 8 * w) + 71044567335258994 = 2098 + 2304 * (617673396283947 * w + 185253664754692) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  refine swapped_of_floor_helper (i := 34) (j := 0) (k := 34) (l := 0) L liveB liveD (by omega) (by omega)
    goodB goodD
    floorB floorD (by omega) ?_ ?_
  · have up := cell18_class3_up_contact (2 + 8 * w)
    have e1 : 9 * (638959998741245853696 * (2 + 8 * w) + 255183835198101635890) - 1 = 5750639988671212683264 * (2 + 8 * w) + 2296654516782914723009  := by omega
    rw [e1]; exact up
  · have low := cell18_class3_low_contact (2 + 8 * w)
    have e2 : 9 * (177889938129776736 * (2 + 8 * w) + 71044567335258994) - 1 = 1601009443167990624 * (2 + 8 * w) + 639401106017330945  := by omega
    rw [e2]; exact low
theorem cell18_class4_low_contact (z : ℕ) :
    shortcutStep^[34] (5750639988671212683264*z+1120071561280085541682) = 14409084988511915616*z+2806506119578741793 := by
  have h1 : shortcutStep (5750639988671212683264*z+1120071561280085541682) = 2875319994335606341632*z+560035780640042770841 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2875319994335606341632*z+560035780640042770841) = 4312979991503409512448*z+840053670960064156262 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4312979991503409512448*z+840053670960064156262) = 2156489995751704756224*z+420026835480032078131 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2156489995751704756224*z+420026835480032078131) = 3234734993627557134336*z+630040253220048117197 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3234734993627557134336*z+630040253220048117197) = 4852102490441335701504*z+945060379830072175796 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4852102490441335701504*z+945060379830072175796) = 2426051245220667850752*z+472530189915036087898 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2426051245220667850752*z+472530189915036087898) = 1213025622610333925376*z+236265094957518043949 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1213025622610333925376*z+236265094957518043949) = 1819538433915500888064*z+354397642436277065924 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1819538433915500888064*z+354397642436277065924) = 909769216957750444032*z+177198821218138532962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (909769216957750444032*z+177198821218138532962) = 454884608478875222016*z+88599410609069266481 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (454884608478875222016*z+88599410609069266481) = 682326912718312833024*z+132899115913603899722 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (682326912718312833024*z+132899115913603899722) = 341163456359156416512*z+66449557956801949861 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (341163456359156416512*z+66449557956801949861) = 511745184538734624768*z+99674336935202924792 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (511745184538734624768*z+99674336935202924792) = 255872592269367312384*z+49837168467601462396 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (255872592269367312384*z+49837168467601462396) = 127936296134683656192*z+24918584233800731198 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (127936296134683656192*z+24918584233800731198) = 63968148067341828096*z+12459292116900365599 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (63968148067341828096*z+12459292116900365599) = 95952222101012742144*z+18688938175350548399 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (95952222101012742144*z+18688938175350548399) = 143928333151519113216*z+28033407263025822599 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (143928333151519113216*z+28033407263025822599) = 215892499727278669824*z+42050110894538733899 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (215892499727278669824*z+42050110894538733899) = 323838749590918004736*z+63075166341808100849 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (323838749590918004736*z+63075166341808100849) = 485758124386377007104*z+94612749512712151274 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (485758124386377007104*z+94612749512712151274) = 242879062193188503552*z+47306374756356075637 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (242879062193188503552*z+47306374756356075637) = 364318593289782755328*z+70959562134534113456 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (364318593289782755328*z+70959562134534113456) = 182159296644891377664*z+35479781067267056728 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (182159296644891377664*z+35479781067267056728) = 91079648322445688832*z+17739890533633528364 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (91079648322445688832*z+17739890533633528364) = 45539824161222844416*z+8869945266816764182 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (45539824161222844416*z+8869945266816764182) = 22769912080611422208*z+4434972633408382091 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (22769912080611422208*z+4434972633408382091) = 34154868120917133312*z+6652458950112573137 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (34154868120917133312*z+6652458950112573137) = 51232302181375699968*z+9978688425168859706 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (51232302181375699968*z+9978688425168859706) = 25616151090687849984*z+4989344212584429853 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (25616151090687849984*z+4989344212584429853) = 38424226636031774976*z+7484016318876644780 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (38424226636031774976*z+7484016318876644780) = 19212113318015887488*z+3742008159438322390 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (19212113318015887488*z+3742008159438322390) = 9606056659007943744*z+1871004079719161195 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (9606056659007943744*z+1871004079719161195) = 14409084988511915616*z+2806506119578741793 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
theorem cell18_class4_up_contact (z : ℕ) :
    shortcutStep^[34] (51755759898040914149376*z+10080644051520769875137) = 1601009443167990624*z+311834013286526866 := by
  have h1 : shortcutStep (51755759898040914149376*z+10080644051520769875137) = 77633639847061371224064*z+15120966077281154812706 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (77633639847061371224064*z+15120966077281154812706) = 38816819923530685612032*z+7560483038640577406353 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (38816819923530685612032*z+7560483038640577406353) = 58225229885296028418048*z+11340724557960866109530 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (58225229885296028418048*z+11340724557960866109530) = 29112614942648014209024*z+5670362278980433054765 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (29112614942648014209024*z+5670362278980433054765) = 43668922413972021313536*z+8505543418470649582148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (43668922413972021313536*z+8505543418470649582148) = 21834461206986010656768*z+4252771709235324791074 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (21834461206986010656768*z+4252771709235324791074) = 10917230603493005328384*z+2126385854617662395537 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (10917230603493005328384*z+2126385854617662395537) = 16375845905239507992576*z+3189578781926493593306 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (16375845905239507992576*z+3189578781926493593306) = 8187922952619753996288*z+1594789390963246796653 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (8187922952619753996288*z+1594789390963246796653) = 12281884428929630994432*z+2392184086444870194980 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (12281884428929630994432*z+2392184086444870194980) = 6140942214464815497216*z+1196092043222435097490 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (6140942214464815497216*z+1196092043222435097490) = 3070471107232407748608*z+598046021611217548745 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (3070471107232407748608*z+598046021611217548745) = 4605706660848611622912*z+897069032416826323118 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (4605706660848611622912*z+897069032416826323118) = 2302853330424305811456*z+448534516208413161559 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (2302853330424305811456*z+448534516208413161559) = 3454279995636458717184*z+672801774312619742339 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (3454279995636458717184*z+672801774312619742339) = 5181419993454688075776*z+1009202661468929613509 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (5181419993454688075776*z+1009202661468929613509) = 7772129990182032113664*z+1513803992203394420264 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (7772129990182032113664*z+1513803992203394420264) = 3886064995091016056832*z+756901996101697210132 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (3886064995091016056832*z+756901996101697210132) = 1943032497545508028416*z+378450998050848605066 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (1943032497545508028416*z+378450998050848605066) = 971516248772754014208*z+189225499025424302533 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (971516248772754014208*z+189225499025424302533) = 1457274373159131021312*z+283838248538136453800 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (1457274373159131021312*z+283838248538136453800) = 728637186579565510656*z+141919124269068226900 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (728637186579565510656*z+141919124269068226900) = 364318593289782755328*z+70959562134534113450 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h24 : shortcutStep (364318593289782755328*z+70959562134534113450) = 182159296644891377664*z+35479781067267056725 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h25 : shortcutStep (182159296644891377664*z+35479781067267056725) = 273238944967337066496*z+53219671600900585088 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h26 : shortcutStep (273238944967337066496*z+53219671600900585088) = 136619472483668533248*z+26609835800450292544 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h27 : shortcutStep (136619472483668533248*z+26609835800450292544) = 68309736241834266624*z+13304917900225146272 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h28 : shortcutStep (68309736241834266624*z+13304917900225146272) = 34154868120917133312*z+6652458950112573136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h29 : shortcutStep (34154868120917133312*z+6652458950112573136) = 17077434060458566656*z+3326229475056286568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h30 : shortcutStep (17077434060458566656*z+3326229475056286568) = 8538717030229283328*z+1663114737528143284 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h31 : shortcutStep (8538717030229283328*z+1663114737528143284) = 4269358515114641664*z+831557368764071642 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h32 : shortcutStep (4269358515114641664*z+831557368764071642) = 2134679257557320832*z+415778684382035821 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h33 : shortcutStep (2134679257557320832*z+415778684382035821) = 3202018886335981248*z+623668026573053732 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h34 : shortcutStep (3202018886335981248*z+623668026573053732) = 1601009443167990624*z+311834013286526866 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- Cell-18 Floor class 4 (q = 7 mod 3^19, subclass s = 6+32*(7+8*w)):
crossed helper pays at Middle rank whenever both rows are Floor.
Exact Floor density of helper within class: 5.433e-07 (classify.md). -/
theorem cell18_class4_swapped_of_floor (L w : ℕ)
    (floorB : Row314StratifiedPrice.Floor LowDonors (5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682))
    (floorD : Row314StratifiedPrice.Floor LowDonors (1601009443167990624 * (7 + 8 * w) + 311834013286526866))
    (goodB : ¬ Row314OwnThreeFourFive.Raised (5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682))
    (goodD : ¬ Row314OwnThreeFourFive.Raised (1601009443167990624 * (7 + 8 * w) + 311834013286526866)) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682) := by
  have liveB : Live (5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682) := by
    have h : 5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682 = 2098 + 2304 * (19967499960663932928 * w + 17957704636275422883) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  have liveD : Live (1601009443167990624 * (7 + 8 * w) + 311834013286526866) := by
    have h : 1601009443167990624 * (7 + 8 * w) + 311834013286526866 = 2098 + 2304 * (5559060566555523 * w + 4999522619558359) := by ring
    rw [h]; exact Original54CrossedRank.h2live _
  refine swapped_of_floor_helper (i := 34) (j := 0) (k := 34) (l := 0) L liveB liveD (by omega) (by omega)
    goodB goodD
    floorB floorD (by omega) ?_ ?_
  · have up := cell18_class4_up_contact (7 + 8 * w)
    have e1 : 9 * (5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682) - 1 = 51755759898040914149376 * (7 + 8 * w) + 10080644051520769875137  := by omega
    rw [e1]; exact up
  · have low := cell18_class4_low_contact (7 + 8 * w)
    have e2 : 9 * (1601009443167990624 * (7 + 8 * w) + 311834013286526866) - 1 = 14409084988511915616 * (7 + 8 * w) + 2806506119578741793  := by omega
    rw [e2]; exact low
#print axioms middle_price_floor
#print axioms swapped_of_floor_helper
#print axioms cell18_class0_swapped_of_floor
#print axioms cell18_class1_swapped_of_floor
#print axioms cell18_class2_swapped_of_floor
#print axioms cell18_class3_swapped_of_floor
#print axioms cell18_class4_swapped_of_floor
end CollatzConjecture.Row314FloorKeptPayment
