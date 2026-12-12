import Collatz.Community.Ledger.Cell28TicketMore2

/-!
# Cell-28 ticket: one generic straight-helper lemma, and twenty more families

`H w = 571723570 + 301989888 w` (Interior ticket `b41472_37042[0]`, fee 1 at
`Row314MiddleFootprints.weight L`). `fam` packages the straight-helper argument of
`Cell28TicketMore`/`Cell28TicketMore2` once: if the closed numeral data of a family
`w = w₀ + P u` (two-arm odd counts and endpoints, slopes, residues, size) check by `decide`, and the
helper `v₁ + S u` is an Interior donor, then
`Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (w₀ + P u) - 82)/288)` for every `u`.
Each family is then one `decide +kernel` plus its gate residue. The twenty families below
(periods 2^38 to 2^40) come from the same exhaustive search as the earlier batches.
-/

namespace CollatzConjecture.Cell28TicketMore3

open ForwardLinkOnEGFourShadows (fastStep oddCount)
open Cell28TicketSelfReturn (H weight_ticket)
open Cell28TicketHelpers (arm)
open Cell28TicketMore (paid_of)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- Generic straight helper: closed numeral checks give `Paid` on a whole residue class of `w`. -/
theorem fam (L : ℕ) {w0 P a k j o1 o2 o3 v1 v2 M N Q S : ℕ}
    (hyp : oddCount a (H w0) = o1 ∧ fastStep^[a] (H w0) = v1 ∧
      oddCount k (9 * H w0 - 1) = o2 ∧ fastStep^[k] (9 * H w0 - 1) = v2 ∧
      oddCount j (9 * v1 - 1) = o3 ∧ fastStep^[j] (9 * v1 - 1) = v2 ∧
      301989888 * P = 2 ^ a * M ∧ 9 * (301989888 * P) = 2 ^ k * N ∧
      3 ^ o1 * M = S ∧ 9 * S = 2 ^ j * Q ∧ 3 ^ o2 * N = 3 ^ o3 * Q ∧
      v1 % 9 = 1 ∧ v1 % 2304 = 2098 ∧ v1 % 9437184 ≠ 6010930 ∧
      S % 9 = 0 ∧ S % 2304 = 0 ∧ S % 9437184 = 0 ∧ v1 < H w0 ∧ S ≤ 301989888 * P)
    (don : ∀ u, Row314JointInterior.Donors (v1 + S * u)) (u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (w0 + P * u) - 82) / 288) := by
  obtain ⟨hc1, hv1, hc2, hv2, hc3, hv3, hM, hN, hS, hQ, hNQ, h9, h5, hsp, hS9, hS5, hSsp, hlt, hle⟩ :=
    hyp
  have eH : H (w0 + P * u) = H w0 + 301989888 * P * u := by unfold H; ring
  have hH1 : 1 ≤ H w0 := by unfold H; omega
  have hv1pos : 0 < v1 := by omega
  have mfix : ∀ {m r : ℕ}, v1 % m = r → S % m = 0 → (v1 + S * u) % m = r := by
    intro m r hv hs
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hs
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left, hv]
  have low : shortcutStep^[a] (H (w0 + P * u)) = shortcutStep^[0] (v1 + S * u) := by
    have e1 : H (w0 + P * u) = 2 ^ a * (M * u) + H w0 := by rw [eH, hM]; ring
    rw [e1, arm hc1 hv1, Function.iterate_zero_apply, ← hS]; ring
  have up : shortcutStep^[k] (9 * H (w0 + P * u) - 1) = shortcutStep^[j] (9 * (v1 + S * u) - 1) := by
    have e2 : 9 * H (w0 + P * u) - 1 = 2 ^ k * (N * u) + (9 * H w0 - 1) := by
      have h : 9 * H (w0 + P * u) = 9 * H w0 + 2 ^ k * (N * u) := by
        calc 9 * H (w0 + P * u) = 9 * H w0 + (9 * (301989888 * P)) * u := by rw [eH]; ring
          _ = 9 * H w0 + 2 ^ k * (N * u) := by rw [hN]; ring
      generalize 2 ^ k * (N * u) = X at h ⊢
      omega
    have e3 : 9 * (v1 + S * u) - 1 = 2 ^ j * (Q * u) + (9 * v1 - 1) := by
      have h : 9 * (v1 + S * u) = 9 * v1 + 2 ^ j * (Q * u) := by
        calc 9 * (v1 + S * u) = 9 * v1 + (9 * S) * u := by ring
          _ = 9 * v1 + 2 ^ j * (Q * u) := by rw [hQ]; ring
      generalize 2 ^ j * (Q * u) = X at h ⊢
      omega
    rw [e2, e3, arm hc2 hv2, arm hc3 hv3, ← mul_assoc, hNQ, mul_assoc]
  have cheap : Row314MiddleFootprints.weight L (v1 + S * u) <
      Row314MiddleFootprints.weight L (H (w0 + P * u)) := by
    rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (mfix h5 hS5)
      (by rw [mfix (r := v1 % 9437184) rfl hSsp]; exact hsp) (don u), eH]
    exact Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right u hle)
  exact paid_of (c := v1 + S * u) (Nat.lt_of_lt_of_le hv1pos (Nat.le_add_right _ _))
    (mfix h9 hS9) cheap ⟨a, 0, low⟩ ⟨k, j, up⟩

theorem paidf0 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (37959631388 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 29) (k := 53) (j := 24) (o1 := 14) (o2 := 24) (o3 := 10) (v1 := 102127353856473394) (v2 := 3235022012045270)
    (M := 154618822656) (N := 82944) (Q := 396718580736) (S := 739537035580145664) (by decide +kernel)
    (fun u => ⟨_, .b124416_60594Path, Row314JointInterior.b124416_60594[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (102127353856473394 + 739537035580145664 * u) % 154618822656 = 384541604146 % 154618822656)⟩) u

theorem paidf1 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (66038960668 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 29) (k := 59) (j := 30) (o1 := 14) (o2 := 26) (o3 := 12) (v1 := 177672544692929074) (v2 := 791440041193175)
    (M := 154618822656) (N := 1296) (Q := 6198727824) (S := 739537035580145664) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (177672544692929074 + 739537035580145664 * u) % 154618822656 = 364816564786 % 154618822656)⟩) u

theorem paidf2 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (138523475957 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 30) (k := 61) (j := 31) (o1 := 14) (o2 := 23) (o3 := 9) (v1 := 186343169423521330) (v2 := 15371541229016)
    (M := 77309411328) (N := 324) (Q := 1549681956) (S := 369768517790072832) (by decide +kernel)
    (fun u => ⟨_, .b41472_23218Path, Row314JointInterior.b41472_23218[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (186343169423521330 + 369768517790072832 * u) % 77309411328 = 120591431218 % 77309411328)⟩) u

theorem paidf3 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (228155320273 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 16) (o2 := 24) (o3 := 8) (v1 := 345281428706448178) (v2 := 607625337949010)
    (M := 9663676416) (N := 2592) (Q := 111577100832) (S := 415989582513831936) (by decide +kernel)
    (fun u => ⟨_, .b124416_42162Path, Row314JointInterior.b124416_42162[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (345281428706448178 + 415989582513831936 * u) % 28991029248 = 67806581554 % 28991029248)⟩) u

theorem paidf4 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (232247173229 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 28) (k := 46) (j := 18) (o1 := 13) (o2 := 19) (o3 := 6) (v1 := 416561636212871986) (v2 := 10425799923678029)
    (M := 309237645312) (N := 10616832) (Q := 16926659444736) (S := 493024690386763776) (by decide +kernel)
    (fun u => ⟨_, .b124416_113842Path, Row314JointInterior.b124416_113842[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (416561636212871986 + 493024690386763776 * u) % 309237645312 = 901431825202 % 309237645312)⟩) u

theorem paidf5 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (240856515100 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 29) (k := 50) (j := 21) (o1 := 14) (o2 := 22) (o3 := 8) (v1 := 648005200413967666) (v2 := 18245725192663373)
    (M := 154618822656) (N := 663552) (Q := 3173748645888) (S := 739537035580145664) (by decide +kernel)
    (fun u => ⟨_, .b124416_27314Path, Row314JointInterior.b124416_27314[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (648005200413967666 + 739537035580145664 * u) % 154618822656 = 343182656818 % 154618822656)⟩) u

theorem paidf6 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (263275319636 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 33) (k := 58) (j := 25) (o1 := 17) (o2 := 25) (o3 := 8) (v1 := 1195292028231373618) (v2 := 2103471725435090)
    (M := 9663676416) (N := 2592) (Q := 334731302496) (S := 1247968747541495808) (by decide +kernel)
    (fun u => ⟨_, .b124416_42162Path, Row314JointInterior.b124416_42162[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (1195292028231373618 + 1247968747541495808 * u) % 28991029248 = 67806581554 % 28991029248)⟩) u

theorem paidf7 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (263576723565 + 2 ^ 38 * u) - 82) / 288) :=
  fam L (a := 28) (k := 58) (j := 30) (o1 := 13) (o2 := 27) (o3 := 14) (v1 := 472754736728257330) (v2 := 18952918474906820)
    (M := 309237645312) (N := 2592) (Q := 4132485216) (S := 493024690386763776) (by decide +kernel)
    (fun u => ⟨_, .b41472_35506Path, Row314JointInterior.b41472_35506[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (472754736728257330 + 493024690386763776 * u) % 309237645312 = 883229340466 % 309237645312)⟩) u

theorem paidf8 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (31217656348 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 29) (k := 47) (j := 18) (o1 := 14) (o2 := 20) (o3 := 6) (v1 := 83988608947983154) (v2 := 2102086117964621)
    (M := 309237645312) (N := 10616832) (Q := 50779978334208) (S := 1479074071160291328) (by decide +kernel)
    (fun u => ⟨_, .b124416_113842Path, Row314JointInterior.b124416_113842[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (83988608947983154 + 1479074071160291328 * u) % 309237645312 = 901431825202 % 309237645312)⟩) u

theorem paidf9 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (103664119270 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 30) (k := 60) (j := 30) (o1 := 15) (o2 := 27) (o3 := 12) (v1 := 418350039375741490) (v2 := 1863534813265271)
    (M := 154618822656) (N := 1296) (Q := 18596183472) (S := 2218611106740436992) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (418350039375741490 + 2218611106740436992 * u) % 154618822656 = 364816564786 % 154618822656)⟩) u

theorem paidf10 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (220209155558 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 30) (k := 51) (j := 21) (o1 := 15) (o2 := 23) (o3 := 8) (v1 := 888682695096780082) (v2 := 25022423011193165)
    (M := 154618822656) (N := 663552) (Q := 9521245937664) (S := 2218611106740436992) (by decide +kernel)
    (fun u => ⟨_, .b124416_27314Path, Row314JointInterior.b124416_27314[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (888682695096780082 + 2218611106740436992 * u) % 154618822656 = 343182656818 % 154618822656)⟩) u

theorem paidf11 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (418607899164 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 29) (k := 59) (j := 30) (o1 := 14) (o2 := 28) (o3 := 14) (v1 := 1126231090236896050) (v2 := 45151035788425700)
    (M := 309237645312) (N := 2592) (Q := 12397455648) (S := 1479074071160291328) (by decide +kernel)
    (fun u => ⟨_, .b41472_35506Path, Row314JointInterior.b41472_35506[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (1126231090236896050 + 1479074071160291328 * u) % 309237645312 = 883229340466 % 309237645312)⟩) u

theorem paidf12 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (451448442342 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 30) (k := 54) (j := 24) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 1821878919699577138) (v2 := 57710478005651414)
    (M := 154618822656) (N := 82944) (Q := 1190155742208) (S := 2218611106740436992) (by decide +kernel)
    (fun u => ⟨_, .b124416_60594Path, Row314JointInterior.b124416_60594[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (1821878919699577138 + 2218611106740436992 * u) % 154618822656 = 384541604146 % 154618822656)⟩) u

theorem paidf13 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (455429650313 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 31) (k := 59) (j := 28) (o1 := 15) (o2 := 26) (o3 := 11) (v1 := 918972801198411058) (v2 := 5458069865871425)
    (M := 77309411328) (N := 2592) (Q := 37192366944) (S := 1109305553370218496) (by decide +kernel)
    (fun u => ⟨_, .b4608_1202Path, Row314JointInterior.b4608_1202[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (918972801198411058 + 1109305553370218496 * u) % 2087354105856 = 4719324777778 % 2087354105856)⟩) u

theorem paidf14 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (518491005388 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 31) (k := 62) (j := 31) (o1 := 15) (o2 := 24) (o3 := 9) (v1 := 1046218952345073202) (v2 := 86303124554024)
    (M := 77309411328) (N := 324) (Q := 4649045868) (S := 1109305553370218496) (by decide +kernel)
    (fun u => ⟨_, .b41472_23218Path, Row314JointInterior.b41472_23218[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (1046218952345073202 + 1109305553370218496 * u) % 77309411328 = 120591431218 % 77309411328)⟩) u

theorem paidf15 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (536610643797 + 2 ^ 39 * u) - 82) / 288) :=
  fam L (a := 32) (k := 62) (j := 30) (o1 := 15) (o2 := 25) (o3 := 10) (v1 := 541390515685343794) (v2 := 267957446208536)
    (M := 38654705664) (N := 324) (Q := 4649045868) (S := 554652776685109248) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (541390515685343794 + 554652776685109248 * u) % 38654705664 = 91204141618 % 38654705664)⟩) u

theorem paidf16 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (50874698764 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 16) (o2 := 26) (o3 := 10) (v1 := 76991799506289202) (v2 := 38106552252008)
    (M := 38654705664) (N := 324) (Q := 13947137604) (S := 1663958330055327744) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (76991799506289202 + 1663958330055327744 * u) % 38654705664 = 91204141618 % 38654705664)⟩) u

theorem paidf17 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (80449916390 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 30) (k := 48) (j := 18) (o1 := 15) (o2 := 21) (o3 := 6) (v1 := 324666103630795570) (v2 := 8125817512213325)
    (M := 309237645312) (N := 10616832) (Q := 152339935002624) (S := 4437222213480873984) (by decide +kernel)
    (fun u => ⟨_, .b124416_113842Path, Row314JointInterior.b124416_113842[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (324666103630795570 + 4437222213480873984 * u) % 309237645312 = 901431825202 % 309237645312)⟩) u

theorem paidf18 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (112212600593 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 33) (k := 63) (j := 30) (o1 := 17) (o2 := 27) (o3 := 10) (v1 := 509454616341037618) (v2 := 252150996367352)
    (M := 38654705664) (N := 324) (Q := 41841412812) (S := 4991874990165983232) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (509454616341037618 + 4991874990165983232 * u) % 38654705664 = 91204141618 % 38654705664)⟩) u

theorem paidf19 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (128747558338 + 2 ^ 40 * u) - 82) / 288) :=
  fam L (a := 31) (k := 61) (j := 30) (o1 := 16) (o2 := 28) (o3 := 12) (v1 := 779366281399960114) (v2 := 3471676971373415)
    (M := 154618822656) (N := 1296) (Q := 55788550416) (S := 6655833320221310976) (by decide +kernel)
    (fun u => ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by omega : (779366281399960114 + 6655833320221310976 * u) % 154618822656 = 364816564786 % 154618822656)⟩) u

#print axioms fam
#print axioms paidf0
#print axioms paidf19

end CollatzConjecture.Cell28TicketMore3
