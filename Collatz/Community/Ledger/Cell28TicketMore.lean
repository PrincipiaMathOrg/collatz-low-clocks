import Collatz.Community.Ledger.Cell28TicketHelpers

/-!
# Eleven more straight Interior helper families for the cell-28 ticket

`H w = 571723570 + 301989888 w` (Interior ticket `b41472_37042[0]`, fee 1 at
`Row314MiddleFootprints.weight L`). For each family `w = w₀ + 2^p u` (all `u`) there is a helper
`c u` on a listed Interior gate with `T^a (H w) = c u` and `T^k (9 H w - 1) = T^(k-a) (9 c u - 1)`,
`0 < c u < H w`, `c u ≡ 2098 mod 2304`, non-special; so `paidfN`:
`Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H w - 82)/288)`.

Families (period, residue, gate): 2^29 73622044; 2^30 631426534, 751092252;
2^31 420378505, 725159398, 2077038018; 2^32 336644193, 607844233, 3756606890, 4083822980,
4287010242. Found by an exhaustive straight-helper search (`c = T^a H`, second arm compared at the
deepest forced clock; same grammar as n-751a229589 §3), each replayed in exact integers.
Together with `Cell28TicketSelfReturn` (2^28) and `Cell28TicketHelpers.paidA` (2^29) these are the
13 coarsest straight families; total measure about 2^-26 of `w`.
-/

namespace CollatzConjecture.Cell28TicketMore

open ForwardLinkOnEGFourShadows (fastStep oddCount)
open Cell28TicketSelfReturn (H weight_ticket)
open Cell28TicketHelpers (arm)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem paid_of {L w c : ℕ} (pos : 0 < c) (nine : c % 9 = 1)
    (cheap : Row314MiddleFootprints.weight L c < Row314MiddleFootprints.weight L (H w))
    (m1 : Row314SmallerTransfers.Meets (H w) c)
    (m2 : Row314SmallerTransfers.Meets (9 * H w - 1) (9 * c - 1)) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H w - 82) / 288) := by
  have e : Row314CommonRank.parent ((H w - 82) / 288) = H w :=
    Cell28FloorPaid.parent_of (Cell28TicketSelfReturn.five _)
  unfold Row314CommonRank.Paid
  rw [e]
  exact Or.inr (Or.inr (Or.inl ⟨c, pos, nine, cheap, m1, m2⟩))

/-- `w = 73622044 + 2^29 u`: helper on gate `b41472_37042[0]`, clocks 29/0 and 52/23. -/
def cf0 (u : ℕ) : ℕ := 198074229313330 + 1444408272617472 * u

theorem lowf0 (u : ℕ) :
    shortcutStep^[29] (H (73622044 + 2 ^ 29 * u)) = shortcutStep^[0] (cf0 u) := by
  rw [show H (73622044 + 2 ^ 29 * u) = 2 ^ 29 * (301989888 * u) + 22233113393614642 by unfold H; ring,
    arm (o := 14) (v := 198074229313330) (by decide +kernel) (by decide +kernel)]
  show _ = cf0 u
  unfold cf0; ring

theorem upf0 (u : ℕ) :
    shortcutStep^[52] (9 * H (73622044 + 2 ^ 29 * u) - 1) = shortcutStep^[23] (9 * cf0 u - 1) := by
  rw [show 9 * H (73622044 + 2 ^ 29 * u) - 1 = 2 ^ 52 * (324 * u) + 200098020542531777 by unfold H; omega,
    show 9 * cf0 u - 1 = 2 ^ 23 * (1549681956 * u) + 1782668063819969 by unfold cf0; omega,
    arm (o := 23) (v := 4182846009752) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 4182846009752) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf0 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (73622044 + 2 ^ 29 * u) - 82) / 288) :=
  paid_of (c := cf0 u) (by unfold cf0; omega) (by unfold cf0; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf0; omega) (by unfold cf0; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf0; omega : cf0 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf0 H; omega)
    ⟨29, 0, lowf0 u⟩ ⟨52, 23, upf0 u⟩

/-- `w = 631426534 + 2^30 u`: helper on gate `b41472_37042[0]`, clocks 30/0 and 53/23. -/
def cf1 (u : ℕ) : ℕ := 2548203930242866 + 4333224817852416 * u

theorem lowf1 (u : ℕ) :
    shortcutStep^[30] (H (631426534 + 2 ^ 30 * u)) = shortcutStep^[0] (cf1 u) := by
  rw [show H (631426534 + 2 ^ 30 * u) = 2 ^ 30 * (301989888 * u) + 190684428854611762 by unfold H; ring,
    arm (o := 15) (v := 2548203930242866) (by decide +kernel) (by decide +kernel)]
  show _ = cf1 u
  unfold cf1; ring

theorem upf1 (u : ℕ) :
    shortcutStep^[53] (9 * H (631426534 + 2 ^ 30 * u) - 1) = shortcutStep^[23] (9 * cf1 u - 1) := by
  rw [show 9 * H (631426534 + 2 ^ 30 * u) - 1 = 2 ^ 53 * (324 * u) + 1716159859691505857 by unfold H; omega,
    show 9 * cf1 u - 1 = 2 ^ 23 * (4649045868 * u) + 22933835372185793 by unfold cf1; omega,
    arm (o := 24) (v := 53811869815676) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 53811869815676) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf1 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (631426534 + 2 ^ 30 * u) - 82) / 288) :=
  paid_of (c := cf1 u) (by unfold cf1; omega) (by unfold cf1; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf1; omega) (by unfold cf1; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf1; omega : cf1 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf1 H; omega)
    ⟨30, 0, lowf1 u⟩ ⟨53, 23, upf1 u⟩

/-- `w = 751092252 + 2^30 u`: helper on gate `b41472_28338[0]`, clocks 29/0 and 50/21. -/
def cf2 (u : ℕ) : ℕ := 2020753668662578 + 2888816545234944 * u

theorem lowf2 (u : ℕ) :
    shortcutStep^[29] (H (751092252 + 2 ^ 30 * u)) = shortcutStep^[0] (cf2 u) := by
  rw [show H (751092252 + 2 ^ 30 * u) = 2 ^ 29 * (603979776 * u) + 226822265630871346 by unfold H; ring,
    arm (o := 14) (v := 2020753668662578) (by decide +kernel) (by decide +kernel)]
  show _ = cf2 u
  unfold cf2; ring

theorem upf2 (u : ℕ) :
    shortcutStep^[50] (9 * H (751092252 + 2 ^ 30 * u) - 1) = shortcutStep^[21] (9 * cf2 u - 1) := by
  rw [show 9 * H (751092252 + 2 ^ 30 * u) - 1 = 2 ^ 50 * (2592 * u) + 2041400390677842113 by unfold H; omega,
    show 9 * cf2 u - 1 = 2 ^ 21 * (12397455648 * u) + 18186783017963201 by unfold cf2; omega,
    arm (o := 22) (v := 56897870722226) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 56897870722226) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf2 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (751092252 + 2 ^ 30 * u) - 82) / 288) :=
  paid_of (c := cf2 u) (by unfold cf2; omega) (by unfold cf2; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf2; omega) (by unfold cf2; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf2; omega : cf2 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf2 H; omega)
    ⟨29, 0, lowf2 u⟩ ⟨50, 21, upf2 u⟩

/-- `w = 420378505 + 2^31 u`: helper on gate `b41472_37042[0]`, clocks 31/0 and 54/23. -/
def cf3 (u : ℕ) : ℕ := 848246076591922 + 4333224817852416 * u

theorem lowf3 (u : ℕ) :
    shortcutStep^[31] (H (420378505 + 2 ^ 31 * u)) = shortcutStep^[0] (cf3 u) := by
  rw [show H (420378505 + 2 ^ 31 * u) = 2 ^ 31 * (301989888 * u) + 126950058214281010 by unfold H; ring,
    arm (o := 15) (v := 848246076591922) (by decide +kernel) (by decide +kernel)]
  show _ = cf3 u
  unfold cf3; ring

theorem upf3 (u : ℕ) :
    shortcutStep^[54] (9 * H (420378505 + 2 ^ 31 * u) - 1) = shortcutStep^[23] (9 * cf3 u - 1) := by
  rw [show 9 * H (420378505 + 2 ^ 31 * u) - 1 = 2 ^ 54 * (324 * u) + 1142550523928529089 by unfold H; omega,
    show 9 * cf3 u - 1 = 2 ^ 23 * (4649045868 * u) + 7634214689327297 by unfold cf3; omega,
    arm (o := 24) (v := 17912894216780) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 17912894216780) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf3 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (420378505 + 2 ^ 31 * u) - 82) / 288) :=
  paid_of (c := cf3 u) (by unfold cf3; omega) (by unfold cf3; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf3; omega) (by unfold cf3; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf3; omega : cf3 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf3 H; omega)
    ⟨31, 0, lowf3 u⟩ ⟨54, 23, upf3 u⟩

/-- `w = 725159398 + 2^31 u`: helper on gate `b41472_28338[0]`, clocks 30/0 and 51/21. -/
def cf4 (u : ℕ) : ℕ := 2926475096974642 + 8666449635704832 * u

theorem lowf4 (u : ℕ) :
    shortcutStep^[30] (H (725159398 + 2 ^ 31 * u)) = shortcutStep^[0] (cf4 u) := by
  rw [show H (725159398 + 2 ^ 31 * u) = 2 ^ 30 * (603979776 * u) + 218990805955890994 by unfold H; ring,
    arm (o := 15) (v := 2926475096974642) (by decide +kernel) (by decide +kernel)]
  show _ = cf4 u
  unfold cf4; ring

theorem upf4 (u : ℕ) :
    shortcutStep^[51] (9 * H (725159398 + 2 ^ 31 * u) - 1) = shortcutStep^[21] (9 * cf4 u - 1) := by
  rw [show 9 * H (725159398 + 2 ^ 31 * u) - 1 = 2 ^ 51 * (2592 * u) + 1970917253603018945 by unfold H; omega,
    show 9 * cf4 u - 1 = 2 ^ 21 * (37192366944 * u) + 26338275872771777 by unfold cf4; omega,
    arm (o := 23) (v := 82400049210194) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 82400049210194) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf4 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (725159398 + 2 ^ 31 * u) - 82) / 288) :=
  paid_of (c := cf4 u) (by unfold cf4; omega) (by unfold cf4; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf4; omega) (by unfold cf4; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf4; omega : cf4 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf4 H; omega)
    ⟨30, 0, lowf4 u⟩ ⟨51, 21, upf4 u⟩

/-- `w = 2077038018 + 2^31 u`: helper on gate `b41472_37042[0]`, clocks 31/0 and 54/23. -/
def cf5 (u : ℕ) : ℕ := 12573235708415794 + 12999674453557248 * u

theorem lowf5 (u : ℕ) :
    shortcutStep^[31] (H (2077038018 + 2 ^ 31 * u)) = shortcutStep^[0] (cf5 u) := by
  rw [show H (2077038018 + 2 ^ 31 * u) = 2 ^ 31 * (301989888 * u) + 627244478999285554 by unfold H; ring,
    arm (o := 16) (v := 12573235708415794) (by decide +kernel) (by decide +kernel)]
  show _ = cf5 u
  unfold cf5; ring

theorem upf5 (u : ℕ) :
    shortcutStep^[54] (9 * H (2077038018 + 2 ^ 31 * u) - 1) = shortcutStep^[23] (9 * cf5 u - 1) := by
  rw [show 9 * H (2077038018 + 2 ^ 31 * u) - 1 = 2 ^ 54 * (324 * u) + 5645200310993569985 by unfold H; omega,
    show 9 * cf5 u - 1 = 2 ^ 23 * (13947137604 * u) + 113159121375742145 by unfold cf5; omega,
    arm (o := 25) (v := 265516160254328) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 265516160254328) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf5 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2077038018 + 2 ^ 31 * u) - 82) / 288) :=
  paid_of (c := cf5 u) (by unfold cf5; omega) (by unfold cf5; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf5; omega) (by unfold cf5; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf5; omega : cf5 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf5 H; omega)
    ⟨31, 0, lowf5 u⟩ ⟨54, 23, upf5 u⟩

/-- `w = 336644193 + 2^32 u`: helper on gate `b41472_37042[0]`, clocks 32/0 and 55/23. -/
def cf6 (u : ℕ) : ℕ := 339642860949298 + 4333224817852416 * u

theorem lowf6 (u : ℕ) :
    shortcutStep^[32] (H (336644193 + 2 ^ 32 * u)) = shortcutStep^[0] (cf6 u) := by
  rw [show H (336644193 + 2 ^ 32 * u) = 2 ^ 32 * (301989888 * u) + 101663142711643954 by unfold H; ring,
    arm (o := 15) (v := 339642860949298) (by decide +kernel) (by decide +kernel)]
  show _ = cf6 u
  unfold cf6; ring

theorem upf6 (u : ℕ) :
    shortcutStep^[55] (9 * H (336644193 + 2 ^ 32 * u) - 1) = shortcutStep^[23] (9 * cf6 u - 1) := by
  rw [show 9 * H (336644193 + 2 ^ 32 * u) - 1 = 2 ^ 55 * (324 * u) + 914968284404795585 by unfold H; omega,
    show 9 * cf6 u - 1 = 2 ^ 23 * (4649045868 * u) + 3056785748543681 by unfold cf6; omega,
    arm (o := 24) (v := 7172431217264) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 7172431217264) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf6 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (336644193 + 2 ^ 32 * u) - 82) / 288) :=
  paid_of (c := cf6 u) (by unfold cf6; omega) (by unfold cf6; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf6; omega) (by unfold cf6; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf6; omega : cf6 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf6 H; omega)
    ⟨32, 0, lowf6 u⟩ ⟨55, 23, upf6 u⟩

/-- `w = 607844233 + 2^32 u`: helper on gate `b41472_28338[0]`, clocks 31/0 and 52/21. -/
def cf7 (u : ℕ) : ℕ := 1226517243323698 + 8666449635704832 * u

theorem lowf7 (u : ℕ) :
    shortcutStep^[31] (H (607844233 + 2 ^ 32 * u)) = shortcutStep^[0] (cf7 u) := by
  rw [show H (607844233 + 2 ^ 32 * u) = 2 ^ 31 * (603979776 * u) + 183562812416839474 by unfold H; ring,
    arm (o := 15) (v := 1226517243323698) (by decide +kernel) (by decide +kernel)]
  show _ = cf7 u
  unfold cf7; ring

theorem upf7 (u : ℕ) :
    shortcutStep^[52] (9 * H (607844233 + 2 ^ 32 * u) - 1) = shortcutStep^[21] (9 * cf7 u - 1) := by
  rw [show 9 * H (607844233 + 2 ^ 32 * u) - 1 = 2 ^ 52 * (2592 * u) + 1652065311751555265 by unfold H; omega,
    show 9 * cf7 u - 1 = 2 ^ 21 * (37192366944 * u) + 11038655189913281 by unfold cf7; omega,
    arm (o := 23) (v := 34534748411666) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 34534748411666) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf7 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (607844233 + 2 ^ 32 * u) - 82) / 288) :=
  paid_of (c := cf7 u) (by unfold cf7; omega) (by unfold cf7; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf7; omega) (by unfold cf7; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf7; omega : cf7 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf7 H; omega)
    ⟨31, 0, lowf7 u⟩ ⟨52, 21, upf7 u⟩

/-- `w = 3756606890 + 2^32 u`: helper on gate `b41472_37042[0]`, clocks 32/0 and 55/23. -/
def cf8 (u : ℕ) : ℕ := 34110620602453810 + 38999023360671744 * u

theorem lowf8 (u : ℕ) :
    shortcutStep^[32] (H (3756606890 + 2 ^ 32 * u)) = shortcutStep^[0] (cf8 u) := by
  rw [show H (3756606890 + 2 ^ 32 * u) = 2 ^ 32 * (301989888 * u) + 1134457294542851890 by unfold H; ring,
    arm (o := 17) (v := 34110620602453810) (by decide +kernel) (by decide +kernel)]
  show _ = cf8 u
  unfold cf8; ring

theorem upf8 (u : ℕ) :
    shortcutStep^[55] (9 * H (3756606890 + 2 ^ 32 * u) - 1) = shortcutStep^[23] (9 * cf8 u - 1) := by
  rw [show 9 * H (3756606890 + 2 ^ 32 * u) - 1 = 2 ^ 55 * (324 * u) + 10210115650885667009 by unfold H; omega,
    show 9 * cf8 u - 1 = 2 ^ 23 * (41841412812 * u) + 306995585422084289 by unfold cf8; omega,
    arm (o := 26) (v := 720333350642072) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 720333350642072) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf8 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3756606890 + 2 ^ 32 * u) - 82) / 288) :=
  paid_of (c := cf8 u) (by unfold cf8; omega) (by unfold cf8; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf8; omega) (by unfold cf8; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf8; omega : cf8 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf8 H; omega)
    ⟨32, 0, lowf8 u⟩ ⟨55, 23, upf8 u⟩

/-- `w = 4083822980 + 2^32 u`: helper on gate `b41472_37042[0]`, clocks 32/0 and 55/23. -/
def cf9 (u : ℕ) : ℕ := 12360599192457010 + 12999674453557248 * u

theorem lowf9 (u : ℕ) :
    shortcutStep^[32] (H (4083822980 + 2 ^ 32 * u)) = shortcutStep^[0] (cf9 u) := by
  rw [show H (4083822980 + 2 ^ 32 * u) = 2 ^ 32 * (301989888 * u) + 1233273244913749810 by unfold H; ring,
    arm (o := 16) (v := 12360599192457010) (by decide +kernel) (by decide +kernel)]
  show _ = cf9 u
  unfold cf9; ring

theorem upf9 (u : ℕ) :
    shortcutStep^[55] (9 * H (4083822980 + 2 ^ 32 * u) - 1) = shortcutStep^[23] (9 * cf9 u - 1) := by
  rw [show 9 * H (4083822980 + 2 ^ 32 * u) - 1 = 2 ^ 55 * (324 * u) + 11099459204223748289 by unfold H; omega,
    show 9 * cf9 u - 1 = 2 ^ 23 * (13947137604 * u) + 111245392732113089 by unfold cf9; omega,
    arm (o := 25) (v := 261025794165872) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 261025794165872) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf9 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4083822980 + 2 ^ 32 * u) - 82) / 288) :=
  paid_of (c := cf9 u) (by unfold cf9; omega) (by unfold cf9; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf9; omega) (by unfold cf9; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf9; omega : cf9 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf9 H; omega)
    ⟨32, 0, lowf9 u⟩ ⟨55, 23, upf9 u⟩

/-- `w = 4287010242 + 2^32 u`: helper on gate `b41472_28338[0]`, clocks 31/0 and 52/21. -/
def cf10 (u : ℕ) : ℕ := 25951181328704818 + 25999348907114496 * u

theorem lowf10 (u : ℕ) :
    shortcutStep^[31] (H (4287010242 + 2 ^ 32 * u)) = shortcutStep^[0] (cf10 u) := by
  rw [show H (4287010242 + 2 ^ 32 * u) = 2 ^ 31 * (603979776 * u) + 1294633743408156466 by unfold H; ring,
    arm (o := 16) (v := 25951181328704818) (by decide +kernel) (by decide +kernel)]
  show _ = cf10 u
  unfold cf10; ring

theorem upf10 (u : ℕ) :
    shortcutStep^[52] (9 * H (4287010242 + 2 ^ 32 * u) - 1) = shortcutStep^[21] (9 * cf10 u - 1) := by
  rw [show 9 * H (4287010242 + 2 ^ 32 * u) - 1 = 2 ^ 52 * (2592 * u) + 11651703690673408193 by unfold H; omega,
    show 9 * cf10 u - 1 = 2 ^ 21 * (111577100832 * u) + 233560631958343361 by unfold cf10; omega,
    arm (o := 24) (v := 730701115741106) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 730701115741106) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf10 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (4287010242 + 2 ^ 32 * u) - 82) / 288) :=
  paid_of (c := cf10 u) (by unfold cf10; omega) (by unfold cf10; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf10; omega) (by unfold cf10; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf10; omega : cf10 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf10 H; omega)
    ⟨31, 0, lowf10 u⟩ ⟨52, 21, upf10 u⟩

#print axioms paidf0
#print axioms paidf10

end CollatzConjecture.Cell28TicketMore
