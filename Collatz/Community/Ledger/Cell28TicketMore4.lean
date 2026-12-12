import Collatz.Community.Ledger.Cell28TicketMore3

/-!
# Cell-28 ticket: the remaining 93 straight-helper families (periods 2^40 to 2^43)

Instances of `Cell28TicketMore3.fam` for `H w = 571723570 + 301989888 w`: each `paidfN` gives
`Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (w₀ + 2^p u) - 82)/288)` for all `u`,
via a straight helper on an Interior gate (donor lemmas `g…` below; b124416_113842, b124416_27314, b124416_44722, b124416_51378, b124416_60594, b124416_8370, b124416_89266, b41472_1714, b41472_23218, b41472_35506, b41472_6834, b41472_9394, b4608_1202).
This finishes the list produced by the exhaustive straight-helper search up to period 2^43.
-/

namespace CollatzConjecture.Cell28TicketMore4

open ForwardLinkOnEGFourShadows (fastStep oddCount)
open Cell28TicketSelfReturn (H)
open Cell28TicketMore3 (fam)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000


theorem gb124416_113842_3 {v S : ℕ} (h : v % 309237645312 = 901431825202 % 309237645312 ∧ S % 309237645312 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_113842Path, Row314JointInterior.b124416_113842[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 309237645312 = 901431825202 % 309237645312)⟩

theorem gb124416_27314_2 {v S : ℕ} (h : v % 154618822656 = 343182656818 % 154618822656 ∧ S % 154618822656 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_27314Path, Row314JointInterior.b124416_27314[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 154618822656 = 343182656818 % 154618822656)⟩

theorem gb124416_44722_6 {v S : ℕ} (h : v % 154618822656 = 364816564786 % 154618822656 ∧ S % 154618822656 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 154618822656 = 364816564786 % 154618822656)⟩

theorem gb124416_44722_7 {v S : ℕ} (h : v % 38654705664 = 91204141618 % 38654705664 ∧ S % 38654705664 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 38654705664 = 91204141618 % 38654705664)⟩

theorem gb124416_51378_1 {v S : ℕ} (h : v % 309237645312 = 746176709170 % 309237645312 ∧ S % 309237645312 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_51378Path, Row314JointInterior.b124416_51378[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 309237645312 = 746176709170 % 309237645312)⟩

theorem gb124416_60594_3 {v S : ℕ} (h : v % 154618822656 = 384541604146 % 154618822656 ∧ S % 154618822656 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_60594Path, Row314JointInterior.b124416_60594[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 154618822656 = 384541604146 % 154618822656)⟩

theorem gb124416_8370_1 {v S : ℕ} (h : v % 38654705664 = 41255262514 % 38654705664 ∧ S % 38654705664 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_8370Path, Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 38654705664 = 41255262514 % 38654705664)⟩

theorem gb124416_89266_16 {v S : ℕ} (h : v % 154618822656 = 420173922610 % 154618822656 ∧ S % 154618822656 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b124416_89266Path, Row314JointInterior.b124416_89266[16]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 154618822656 = 420173922610 % 154618822656)⟩

theorem gb41472_1714_4 {v S : ℕ} (h : v % 18786186952704 = 38348918456626 % 18786186952704 ∧ S % 18786186952704 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b41472_1714Path, Row314JointInterior.b41472_1714[4]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 18786186952704 = 38348918456626 % 18786186952704)⟩

theorem gb41472_23218_9 {v S : ℕ} (h : v % 77309411328 = 120591431218 % 77309411328 ∧ S % 77309411328 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b41472_23218Path, Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 77309411328 = 120591431218 % 77309411328)⟩

theorem gb41472_35506_9 {v S : ℕ} (h : v % 309237645312 = 883229340466 % 309237645312 ∧ S % 309237645312 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b41472_35506Path, Row314JointInterior.b41472_35506[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 309237645312 = 883229340466 % 309237645312)⟩

theorem gb41472_6834_10 {v S : ℕ} (h : v % 309237645312 = 669435415858 % 309237645312 ∧ S % 309237645312 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b41472_6834Path, Row314JointInterior.b41472_6834[10]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 309237645312 = 669435415858 % 309237645312)⟩

theorem gb41472_9394_6 {v S : ℕ} (h : v % 38654705664 = 47410813234 % 38654705664 ∧ S % 38654705664 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b41472_9394Path, Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 38654705664 = 47410813234 % 38654705664)⟩

theorem gb4608_1202_8 {v S : ℕ} (h : v % 2087354105856 = 4719324777778 % 2087354105856 ∧ S % 2087354105856 = 0) (u : ℕ) :
    Row314JointInterior.Donors (v + S * u) :=
  ⟨_, .b4608_1202Path, Row314JointInterior.b4608_1202[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, h.1] : (v + S * u) % 2087354105856 = 4719324777778 % 2087354105856)⟩

theorem paidf0 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (157103374021 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 59) (j := 26) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 237754164013668658) (v2 := 209199572069096) (M := 38654705664) (N := 5184)
    (Q := 223154201664) (S := 1663958330055327744) (by decide +kernel) (gb41472_9394_6 (by decide +kernel)) u

theorem paidf1 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (232255567753 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 61) (j := 30) (o1 := 15) (o2 := 27) (o3 := 12) (v1 := 468648779336319538) (v2 := 2087589896706359) (M := 154618822656) (N := 1296)
    (Q := 18596183472) (S := 2218611106740436992) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf2 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (286766620661 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 30) (k := 55) (j := 25) (o1 := 14) (o2 := 22) (o3 := 8) (v1 := 385761334743387442) (v2 := 678861768700550) (M := 309237645312) (N := 82944)
    (Q := 396718580736) (S := 1479074071160291328) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf3 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (405298815750 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 32) (k := 63) (j := 31) (o1 := 16) (o2 := 25) (o3 := 9) (v1 := 1226727073357182514) (v2 := 101193329721692) (M := 77309411328) (N := 324)
    (Q := 13947137604) (S := 3327916660110655488) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf4 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (465345640329 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 52) (j := 21) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 938981435057358130) (v2 := 26438672427512141) (M := 154618822656) (N := 663552)
    (Q := 9521245937664) (S := 2218611106740436992) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf5 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (499093095850 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 17) (o2 := 29) (o3 := 12) (v1 := 4531849013706195250) (v2 := 20187062532862004) (M := 77309411328) (N := 648)
    (Q := 83682825624) (S := 9983749980331966464) (by decide +kernel) (gb41472_1714_4 (by decide +kernel)) u

theorem paidf6 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (572948125122 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 52) (j := 21) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 3468310043861435698) (v2 := 97656364336001357) (M := 154618822656) (N := 663552)
    (Q := 28563737812992) (S := 6655833320221310976) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf7 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (583446128401 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 59) (j := 26) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 2648894348097722674) (v2 := 2330758606803752) (M := 38654705664) (N := 5184)
    (Q := 669462604992) (S := 4991874990165983232) (by decide +kernel) (gb41472_9394_6 (by decide +kernel)) u

theorem paidf8 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (664106647237 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 1005033289146259762) (v2 := 497434191608036) (M := 38654705664) (N := 324)
    (Q := 13947137604) (S := 1663958330055327744) (by decide +kernel) (gb124416_8370_1 (by decide +kernel)) u

theorem paidf9 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (729761788292 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 32) (k := 60) (j := 28) (o1 := 16) (o2 := 27) (o3 := 11) (v1 := 2208786475580738866) (v2 := 13118680864972289) (M := 77309411328) (N := 2592)
    (Q := 111577100832) (S := 3327916660110655488) (by decide +kernel) (gb4608_1202_8 (by decide +kernel)) u

theorem paidf10 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (752447219473 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 3416173473230313778) (v2 := 1690811148646280) (M := 38654705664) (N := 324)
    (Q := 41841412812) (S := 4991874990165983232) (by decide +kernel) (gb124416_8370_1 (by decide +kernel)) u

theorem paidf11 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (807336280053 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 30) (k := 63) (j := 33) (o1 := 14) (o2 := 24) (o3 := 10) (v1 := 1086036862521901618) (v2 := 67190792906972) (M := 309237645312) (N := 324)
    (Q := 1549681956) (S := 1479074071160291328) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf12 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (885048117057 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 32) (k := 63) (j := 31) (o1 := 16) (o2 := 25) (o3 := 9) (v1 := 2678795111714731570) (v2 := 220975148330876) (M := 77309411328) (N := 324)
    (Q := 13947137604) (S := 3327916660110655488) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf13 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (927824213897 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 55) (j := 24) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 1872177659660155186) (v2 := 59303758599010262) (M := 154618822656) (N := 82944)
    (Q := 1190155742208) (S := 2218611106740436992) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf14 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (942426046149 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 1426231092367639090) (v2 := 705903096086300) (M := 38654705664) (N := 324)
    (Q := 13947137604) (S := 1663958330055327744) (by decide +kernel) (gb124416_44722_7 (by decide +kernel)) u

theorem paidf15 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1061909339989 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 32) (k := 63) (j := 31) (o1 := 15) (o2 := 24) (o3 := 9) (v1 := 1071368322325362226) (v2 := 88377708659960) (M := 77309411328) (N := 324)
    (Q := 4649045868) (S := 1109305553370218496) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf16 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1071717830118 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 30) (k := 60) (j := 30) (o1 := 15) (o2 := 29) (o3 := 14) (v1 := 4325056727240291122) (v2 := 173393180823592388) (M := 309237645312) (N := 2592)
    (Q := 37192366944) (S := 4437222213480873984) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf17 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1093611525570 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 55) (j := 24) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 6620117375204669746) (v2 := 209701168417700822) (M := 154618822656) (N := 82944)
    (Q := 3570467226624) (S := 6655833320221310976) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf18 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3364696452 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 53) (j := 21) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 10184002699248946) (v2 := 286748492902733) (M := 154618822656) (N := 663552)
    (Q := 28563737812992) (S := 6655833320221310976) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf19 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (75099686314 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 53) (j := 21) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 681917746787108146) (v2 := 19200592532173133) (M := 154618822656) (N := 663552)
    (Q := 85691213438976) (S := 19967499960663932928) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf20 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (81754933345 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 15) (o2 := 27) (o3 := 12) (v1 := 82483167331811890) (v2 := 367420196877671) (M := 154618822656) (N := 1296)
    (Q := 18596183472) (S := 2218611106740436992) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf21 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (185827161993 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 49) (j := 18) (o1 := 15) (o2 := 21) (o3 := 6) (v1 := 374964843591373618) (v2 := 9384705882274637) (M := 309237645312) (N := 10616832)
    (Q := 152339935002624) (S := 4437222213480873984) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf22 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (231358456268 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 64) (j := 33) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 466838574283162162) (v2 := 28882310580884) (M := 309237645312) (N := 324)
    (Q := 4649045868) (S := 4437222213480873984) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf23 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (283166347604 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 17) (o2 := 26) (o3 := 9) (v1 := 1285598963177567794) (v2 := 106049701352612) (M := 77309411328) (N := 324)
    (Q := 41841412812) (S := 9983749980331966464) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf24 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (407612822978 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 61) (j := 30) (o1 := 16) (o2 := 30) (o3 := 14) (v1 := 2467461862524072754) (v2 := 98921491181677316) (M := 309237645312) (N := 2592)
    (Q := 111577100832) (S := 13311666640442621952) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf25 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (422208619946 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 56) (j := 24) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 3833725078130342194) (v2 := 121438425138394070) (M := 154618822656) (N := 82944)
    (Q := 10711401679872) (S := 19967499960663932928) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf26 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (479775299010 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 49) (j := 18) (o1 := 16) (o2 := 22) (o3 := 6) (v1 := 2904293452395451186) (v2 := 72689320912042829) (M := 309237645312) (N := 10616832)
    (Q := 457019805007872) (S := 13311666640442621952) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf27 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (547935078497 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 53) (j := 21) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 552815823052850482) (v2 := 15565500991557965) (M := 154618822656) (N := 663552)
    (Q := 9521245937664) (S := 2218611106740436992) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf28 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (617319768524 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 56) (j := 25) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 1245637117664939314) (v2 := 2192068879634054) (M := 309237645312) (N := 82944)
    (Q := 1190155742208) (S := 4437222213480873984) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf29 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (912649880278 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 61) (j := 28) (o1 := 17) (o2 := 28) (o3 := 11) (v1 := 4143506987154230578) (v2 := 24609597363623585) (M := 77309411328) (N := 2592)
    (Q := 334731302496) (S := 9983749980331966464) (by decide +kernel) (gb4608_1202_8 (by decide +kernel)) u

theorem paidf30 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1044691497348 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 56) (j := 24) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 3161991334042482994) (v2 := 100160350594214870) (M := 154618822656) (N := 82944)
    (Q := 3570467226624) (S := 6655833320221310976) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf31 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1244981478826 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 17) (o2 := 29) (o3 := 12) (v1 := 11304640624768254514) (v2 := 50356374740979815) (M := 154618822656) (N := 1296)
    (Q := 167365651248) (S := 19967499960663932928) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf32 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1313986818436 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 16) (o2 := 28) (o3 := 12) (v1 := 3977073560459084338) (v2 := 17715822486575159) (M := 154618822656) (N := 1296)
    (Q := 55788550416) (S := 6655833320221310976) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf33 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1387340031953 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 16) (o2 := 25) (o3 := 9) (v1 := 2099546693707970098) (v2 := 173192656668968) (M := 77309411328) (N := 324)
    (Q := 13947137604) (S := 3327916660110655488) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf34 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1450625230609 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 17) (o2 := 26) (o3 := 9) (v1 := 6585960189832148530) (v2 := 543279149452316) (M := 77309411328) (N := 324)
    (Q := 41841412812) (S := 9983749980331966464) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf35 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1472892225633 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 32) (k := 56) (j := 24) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 1486012047655647538) (v2 := 47071440733561814) (M := 154618822656) (N := 82944)
    (Q := 1190155742208) (S := 2218611106740436992) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf36 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1491878503834 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 18) (o2 := 30) (o3 := 12) (v1 := 20319760528758636850) (v2 := 90514109187271604) (M := 77309411328) (N := 648)
    (Q := 251048476872) (S := 29951249940995899392) (by decide +kernel) (gb41472_1714_4 (by decide +kernel)) u

theorem paidf37 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1659129052869 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 16) (o2 := 25) (o3 := 9) (v1 := 2510861675692766770) (v2 := 207122235216176) (M := 77309411328) (N := 324)
    (Q := 13947137604) (S := 3327916660110655488) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf38 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1867089333260 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 16) (o2 := 25) (o3 := 9) (v1 := 2825580712886744626) (v2 := 233083565973560) (M := 77309411328) (N := 324)
    (Q := 13947137604) (S := 3327916660110655488) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf39 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2162356735618 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 33) (k := 64) (j := 31) (o1 := 17) (o2 := 26) (o3 := 9) (v1 := 9817280905151985202) (v2 := 809832411122024) (M := 77309411328) (N := 324)
    (Q := 41841412812) (S := 9983749980331966464) (by decide +kernel) (gb41472_23218_9 (by decide +kernel)) u

theorem paidf40 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2168362989449 + 2 ^ 41 * u) - 82) / 288) :=
  fam L (a := 31) (k := 61) (j := 30) (o1 := 15) (o2 := 29) (o3 := 14) (v1 := 4375355467200869170) (v2 := 175409676574562180) (M := 309237645312) (N := 2592)
    (Q := 37192366944) (S := 4437222213480873984) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf41 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (12984468906 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 50) (j := 18) (o1 := 17) (o2 := 23) (o3 := 6) (v1 := 117901155321123634) (v2 := 2950857086417741) (M := 309237645312) (N := 10616832)
    (Q := 1371059415023616) (S := 39934999921327865856) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf42 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (389595267798 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 1768795185505319218) (v2 := 56028978954561494) (M := 154618822656) (N := 82944)
    (Q := 10711401679872) (S := 19967499960663932928) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf43 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (635794014469 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 320728682278107442) (v2 := 10159514644060118) (M := 154618822656) (N := 82944)
    (Q := 1190155742208) (S := 2218611106740436992) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf44 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (675062419988 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 1021613331476592946) (v2 := 32360983520344022) (M := 154618822656) (N := 82944)
    (Q := 3570467226624) (S := 6655833320221310976) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf45 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1179372056301 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 594938670267971890) (v2 := 18845486752145366) (M := 154618822656) (N := 82944)
    (Q := 1190155742208) (S := 2218611106740436992) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf46 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1209216230810 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 18) (o2 := 26) (o3 := 8) (v1 := 16469829261839549746) (v2 := 463736986199552333) (M := 154618822656) (N := 663552)
    (Q := 257073640316928) (S := 59902499881991798784) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf47 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1213653062164 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 28) (o3 := 12) (v1 := 1836695557893194290) (v2 := 8181536491812071) (M := 154618822656) (N := 1296)
    (Q := 55788550416) (S := 6655833320221310976) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf48 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1259566866261 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 57) (j := 25) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 1270786487645228338) (v2 := 2236326673894022) (M := 309237645312) (N := 82944)
    (Q := 1190155742208) (S := 4437222213480873984) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf49 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1407075885513 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 2129414170415187250) (v2 := 59957398104117581) (M := 154618822656) (N := 663552)
    (Q := 28563737812992) (S := 6655833320221310976) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf50 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1754946521185 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 15) (o2 := 29) (o3 := 14) (v1 := 1770578748455924530) (v2 := 70983180211215620) (M := 309237645312) (N := 2592)
    (Q := 37192366944) (S := 4437222213480873984) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf51 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1944957435589 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 16) (o2 := 23) (o3 := 7) (v1 := 2943423284300038450) (v2 := 3453218967013220) (M := 154618822656) (N := 82944)
    (Q := 3570467226624) (S := 6655833320221310976) (by decide +kernel) (gb124416_89266_16 (by decide +kernel)) u

theorem paidf52 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1989137425818 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 18) (o2 := 30) (o3 := 12) (v1 := 27092552139820696114) (v2 := 120683421395389415) (M := 154618822656) (N := 1296)
    (Q := 502096953744) (S := 59902499881991798784) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf53 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2035140985558 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 17) (o2 := 29) (o3 := 12) (v1 := 9239710732143231538) (v2 := 41158171371378359) (M := 154618822656) (N := 1296)
    (Q := 167365651248) (S := 19967499960663932928) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf54 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2187921377377 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 50) (j := 18) (o1 := 15) (o2 := 21) (o3 := 6) (v1 := 2207410338327302962) (v2 := 55247570914327373) (M := 309237645312) (N := 10616832)
    (Q := 152339935002624) (S := 4437222213480873984) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf55 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2251565940997 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 15) (o2 := 27) (o3 := 12) (v1 := 1135810908694708786) (v2 := 5059454931084647) (M := 154618822656) (N := 1296)
    (Q := 18596183472) (S := 2218611106740436992) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf56 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2278909110033 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 17) (o2 := 24) (o3 := 7) (v1 := 10346438458550075698) (v2 := 12138423215129444) (M := 154618822656) (N := 82944)
    (Q := 10711401679872) (S := 19967499960663932928) (by decide +kernel) (gb124416_89266_16 (by decide +kernel)) u

theorem paidf57 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2779404247814 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 65) (j := 33) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 8412485568886800946) (v2 := 520462606010816) (M := 309237645312) (N := 324)
    (Q := 13947137604) (S := 13311666640442621952) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf58 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2795143982829 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 15) (o2 := 27) (o3 := 12) (v1 := 1410020896684573234) (v2 := 6280919758784135) (M := 154618822656) (N := 1296)
    (Q := 18596183472) (S := 2218611106740436992) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf59 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2896907158954 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 17) (o2 := 31) (o3 := 14) (v1 := 26304402846334989106) (v2 := 1054553585497465124) (M := 309237645312) (N := 2592)
    (Q := 334731302496) (S := 39934999921327865856) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf60 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2906637690266 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 18) (o2 := 28) (o3 := 10) (v1 := 39589136553846716722) (v2 := 1254039425808957398) (M := 154618822656) (N := 82944)
    (Q := 32134205039616) (S := 59902499881991798784) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf61 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2990455329300 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 4525639320354669874) (v2 := 127427328218280269) (M := 154618822656) (N := 663552)
    (Q := 28563737812992) (S := 6655833320221310976) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf62 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3036711789318 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 57) (j := 25) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 9191284112268578098) (v2 := 16174797282974342) (M := 309237645312) (N := 82944)
    (Q := 3570467226624) (S := 13311666640442621952) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf63 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3183926231301 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 1606143564415747378) (v2 := 45223794620125517) (M := 154618822656) (N := 663552)
    (Q := 9521245937664) (S := 2218611106740436992) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf64 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3259153549121 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 65) (j := 33) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 9864553607244350002) (v2 := 610298969967704) (M := 309237645312) (N := 324)
    (Q := 13947137604) (S := 13311666640442621952) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf65 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3489729487305 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 57) (j := 24) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 5281221501758421298) (v2 := 167289831406831574) (M := 154618822656) (N := 82944)
    (Q := 3570467226624) (S := 6655833320221310976) (by decide +kernel) (gb124416_60594_3 (by decide +kernel)) u

theorem paidf66 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3516461090625 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 57) (j := 25) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 10643352150626127154) (v2 := 18730142746636934) (M := 309237645312) (N := 82944)
    (Q := 3570467226624) (S := 13311666640442621952) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf67 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3727504273133 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 1880353552405611826) (v2 := 52944658716201293) (M := 154618822656) (N := 663552)
    (Q := 9521245937664) (S := 2218611106740436992) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf68 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4028320129481 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 28) (o3 := 12) (v1 := 6096303728175022642) (v2 := 27155905725849383) (M := 154618822656) (N := 1296)
    (Q := 55788550416) (S := 6655833320221310976) (by decide +kernel) (gb124416_44722_6 (by decide +kernel)) u

theorem paidf69 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4070740603268 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 16) (o2 := 30) (o3 := 14) (v1 := 12321002461804507954) (v2 := 493953708013158116) (M := 309237645312) (N := 2592)
    (Q := 111577100832) (S := 13311666640442621952) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf70 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4093423911638 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 33) (k := 54) (j := 21) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 18584487814826018098) (v2 := 523278913964110157) (M := 154618822656) (N := 663552)
    (Q := 85691213438976) (S := 19967499960663932928) (by decide +kernel) (gb124416_27314_2 (by decide +kernel)) u

theorem paidf71 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4215065555332 + 2 ^ 42 * u) - 82) / 288) :=
  fam L (a := 32) (k := 50) (j := 18) (o1 := 16) (o2 := 22) (o3 := 6) (v1 := 12757834051675886386) (v2 := 319305989124471629) (M := 309237645312) (N := 10616832)
    (Q := 457019805007872) (S := 13311666640442621952) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf72 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (80054931074 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 66) (j := 33) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 363456100128326194) (v2 := 22486256587820) (M := 309237645312) (N := 324)
    (Q := 41841412812) (S := 39934999921327865856) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf73 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (324885233349 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 491668734272195890) (v2 := 243347998531862) (M := 309237645312) (N := 2592)
    (Q := 111577100832) (S := 13311666640442621952) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf74 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (399887798612 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 66) (j := 33) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 1815524138485875250) (v2 := 112322620544708) (M := 309237645312) (N := 324)
    (Q := 41841412812) (S := 39934999921327865856) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf75 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (940945834710 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 17) (o2 := 31) (o3 := 14) (v1 := 4271972993046033202) (v2 := 171265033587056708) (M := 309237645312) (N := 2592)
    (Q := 334731302496) (S := 39934999921327865856) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf76 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2329114120724 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 30) (o3 := 14) (v1 := 3524791139017306930) (v2 := 141310226865625220) (M := 309237645312) (N := 2592)
    (Q := 111577100832) (S := 13311666640442621952) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf77 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2617764024852 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 16) (o2 := 22) (o3 := 6) (v1 := 3961622728888685362) (v2 := 99152399918512973) (M := 309237645312) (N := 10616832)
    (Q := 457019805007872) (S := 13311666640442621952) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf78 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3090421212570 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 18) (o2 := 32) (o3 := 14) (v1 := 42092314361387430706) (v2 := 1687497005387151524) (M := 309237645312) (N := 2592)
    (Q := 1004193907488) (S := 119804999763983597568) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf79 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3204900546321 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 14550517228743544114) (v2 := 7201676654220278) (M := 309237645312) (N := 2592)
    (Q := 334731302496) (S := 39934999921327865856) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf80 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3936527640529 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 66) (j := 33) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 5957388529126933042) (v2 := 368570969126624) (M := 309237645312) (N := 324)
    (Q := 13947137604) (S := 13311666640442621952) (by decide +kernel) (gb124416_51378_1 (by decide +kernel)) u

theorem paidf81 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3969193476822 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 17) (o2 := 23) (o3 := 6) (v1 := 18020471223360033586) (v2 := 451020476137028429) (M := 309237645312) (N := 10616832)
    (Q := 1371059415023616) (S := 39934999921327865856) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf82 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4099837093274 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 18) (o2 := 24) (o3 := 6) (v1 := 55840812591701431090) (v2 := 1397596631676304205) (M := 309237645312) (N := 10616832)
    (Q := 4113178245070848) (S := 119804999763983597568) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf83 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4451142723537 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 6736187072508710194) (v2 := 11854324056046214) (M := 309237645312) (N := 82944)
    (Q := 3570467226624) (S := 13311666640442621952) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf84 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4930892024844 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 7462221091687484722) (v2 := 13131996787877510) (M := 309237645312) (N := 82944)
    (Q := 3570467226624) (S := 13311666640442621952) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf85 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (5143781188041 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 30) (o3 := 14) (v1 := 7784399309299135282) (v2 := 312079549971961028) (M := 309237645312) (N := 2592)
    (Q := 111577100832) (S := 13311666640442621952) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf86 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (5432431092169 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 16) (o2 := 22) (o3 := 6) (v1 := 8221230899170513714) (v2 := 205762847631293261) (M := 309237645312) (N := 10616832)
    (Q := 457019805007872) (S := 13311666640442621952) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf87 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (5597949116677 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 15) (o2 := 29) (o3 := 14) (v1 := 2823906489818821426) (v2 := 113211492819078404) (M := 309237645312) (N := 2592)
    (Q := 37192366944) (S := 4437222213480873984) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf88 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (6115655306882 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 27765587924395347250) (v2 := 48861807624924806) (M := 309237645312) (N := 82944)
    (Q := 10711401679872) (S := 39934999921327865856) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf89 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (6141527158509 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 15) (o2 := 29) (o3 := 14) (v1 := 3098116477808685874) (v2 := 124204676268373796) (M := 309237645312) (N := 2592)
    (Q := 37192366944) (S := 4437222213480873984) (by decide +kernel) (gb41472_35506_9 (by decide +kernel)) u

theorem paidf90 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (6435488174420 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 29217655962752896306) (v2 := 51417153088587398) (M := 309237645312) (N := 82944)
    (Q := 10711401679872) (S := 39934999921327865856) (by decide +kernel) (gb41472_6834_10 (by decide +kernel)) u

theorem paidf91 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (6463898829061 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 15) (o2 := 21) (o3 := 6) (v1 := 3260738079690199858) (v2 := 81610498584165197) (M := 309237645312) (N := 10616832)
    (Q := 152339935002624) (S := 4437222213480873984) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

theorem paidf92 (L u : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (7007476870893 + 2 ^ 43 * u) - 82) / 288) :=
  fam L (a := 33) (k := 51) (j := 18) (o1 := 15) (o2 := 21) (o3 := 6) (v1 := 3534948067680064306) (v2 := 88473488891788109) (M := 309237645312) (N := 10616832)
    (Q := 152339935002624) (S := 4437222213480873984) (by decide +kernel) (gb124416_113842_3 (by decide +kernel)) u

#print axioms paidf0
#print axioms paidf92

end CollatzConjecture.Cell28TicketMore4
