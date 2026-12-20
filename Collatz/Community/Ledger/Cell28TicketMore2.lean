import Collatz.Community.Ledger.Cell28TicketMore

/-!
# Twenty more straight Interior helper families for the cell-28 ticket (periods 2^33 to 2^37)

`H w = 571723570 + 301989888 w` (Interior ticket `b41472_37042[0]`, fee 1 at
`Row314MiddleFootprints.weight L`). For each family `w = w₀ + 2^p u` (all `u`) there is a helper
`c u` on a listed Interior gate with `T^a (H w) = c u` and `T^k (9 H w - 1) = T^(k-a) (9 c u - 1)`,
`0 < c u < H w`, `c u ≡ 2098 mod 2304`, non-special; so `paidfN`:
`Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H w - 82)/288)`.

Families (period, residue): 2^33 1375256837; 2^33 2596344340; 2^33 3787419373; 2^33 5006542945; 2^33 5229921706; 2^33 7739631002; 2^33 7957775062; 2^33 8354800073; 2^33 8503767428; 2^34 2125119749; 2^34 2314470102; 2^34 8604754377; 2^34 11436233236; 2^34 11585152410; 2^34 13127216877; 2^36 54513635437; 2^37 9601222765; 2^37 30577854273; 2^37 104921182317; 2^37 134388600941.
Found by an exhaustive straight-helper search (`c = T^a H`, second arm compared at the
deepest forced clock; same grammar as n-751a229589 §3), each replayed in exact integers.
Continues `Cell28TicketMore` (same search, next coarsest classes).
-/

namespace CollatzConjecture.Cell28TicketMore2

open ForwardLinkOnEGFourShadows (fastStep oddCount)
open Cell28TicketSelfReturn (H weight_ticket)
open Cell28TicketHelpers (arm)
open Cell28TicketMore (paid_of)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000


/-- `w = 1375256837 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf0 (u : ℕ) : ℕ := 693753485709106 + 4333224817852416 * u

theorem lowf0 (u : ℕ) :
    shortcutStep^[33] (H (1375256837 + 2 ^ 33 * u)) = shortcutStep^[0] (cf0 u) := by
  rw [show H (1375256837 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 415313658748587826 by unfold H; ring,
    arm (o := 15) (v := 693753485709106) (by decide +kernel) (by decide +kernel)]
  show _ = cf0 u
  unfold cf0; ring

theorem upf0 (u : ℕ) :
    shortcutStep^[56] (9 * H (1375256837 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf0 u - 1) := by
  rw [show 9 * H (1375256837 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 3737822928737290433 by unfold H; omega,
    show 9 * cf0 u - 1 = 2 ^ 23 * (4649045868 * u) + 6243781371381953 by unfold cf0; omega,
    arm (o := 24) (v := 14650386420836) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 14650386420836) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf0 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (1375256837 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf0 u) (by unfold cf0; omega) (by unfold cf0; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf0; omega) (by unfold cf0; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf0; omega : cf0 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf0 H; omega)
    ⟨33, 0, lowf0 u⟩ ⟨56, 23, upf0 u⟩

/-- `w = 2596344340 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf1 (u : ℕ) : ℕ := 3929207009955634 + 12999674453557248 * u

theorem lowf1 (u : ℕ) :
    shortcutStep^[33] (H (2596344340 + 2 ^ 33 * u)) = shortcutStep^[0] (cf1 u) := by
  rw [show H (2596344340 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 784069737017757490 by unfold H; ring,
    arm (o := 16) (v := 3929207009955634) (by decide +kernel) (by decide +kernel)]
  show _ = cf1 u
  unfold cf1; ring

theorem upf1 (u : ℕ) :
    shortcutStep^[56] (9 * H (2596344340 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf1 u - 1) := by
  rw [show 9 * H (2596344340 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 7056627633159817409 by unfold H; omega,
    show 9 * cf1 u - 1 = 2 ^ 23 * (13947137604 * u) + 35362863089600705 by unfold cf1; omega,
    arm (o := 25) (v := 82975296281888) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 82975296281888) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf1 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2596344340 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf1 u) (by unfold cf1; omega) (by unfold cf1; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf1; omega) (by unfold cf1; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf1; omega : cf1 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf1 H; omega)
    ⟨33, 0, lowf1 u⟩ ⟨56, 23, upf1 u⟩

/-- `w = 3787419373 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf2 (u : ℕ) : ℕ := 1910577950871346 + 4333224817852416 * u

theorem lowf2 (u : ℕ) :
    shortcutStep^[33] (H (3787419373 + 2 ^ 33 * u)) = shortcutStep^[0] (cf2 u) := by
  rw [show H (3787419373 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 1143762352833023794 by unfold H; ring,
    arm (o := 15) (v := 1910577950871346) (by decide +kernel) (by decide +kernel)]
  show _ = cf2 u
  unfold cf2; ring

theorem upf2 (u : ℕ) :
    shortcutStep^[56] (9 * H (3787419373 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf2 u - 1) := by
  rw [show 9 * H (3787419373 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 10293861175497214145 by unfold H; omega,
    show 9 * cf2 u - 1 = 2 ^ 23 * (4649045868 * u) + 17195201557842113 by unfold cf2; omega,
    arm (o := 24) (v := 40346759827496) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 40346759827496) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf2 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (3787419373 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf2 u) (by unfold cf2; omega) (by unfold cf2; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf2; omega) (by unfold cf2; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf2; omega : cf2 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf2 H; omega)
    ⟨33, 0, lowf2 u⟩ ⟨56, 23, upf2 u⟩

/-- `w = 5006542945 + 2^33 u`: helper on gate `b41472_28338[0]`, clocks 32/0 and 53/21. -/
def cf3 (u : ℕ) : ℕ := 5051138845533490 + 8666449635704832 * u

theorem lowf3 (u : ℕ) :
    shortcutStep^[32] (H (5006542945 + 2 ^ 33 * u)) = shortcutStep^[0] (cf3 u) := by
  rw [show H (5006542945 + 2 ^ 33 * u) = 2 ^ 32 * (603979776 * u) + 1511925343799463730 by unfold H; ring,
    arm (o := 15) (v := 5051138845533490) (by decide +kernel) (by decide +kernel)]
  show _ = cf3 u
  unfold cf3; ring

theorem upf3 (u : ℕ) :
    shortcutStep^[53] (9 * H (5006542945 + 2 ^ 33 * u) - 1) = shortcutStep^[21] (9 * cf3 u - 1) := by
  rw [show 9 * H (5006542945 + 2 ^ 33 * u) - 1 = 2 ^ 53 * (2592 * u) + 13607328094195173569 by unfold H; omega,
    show 9 * cf3 u - 1 = 2 ^ 21 * (37192366944 * u) + 45460249609801409 by unfold cf3; omega,
    arm (o := 23) (v := 142223690838770) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 142223690838770) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf3 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (5006542945 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf3 u) (by unfold cf3; omega) (by unfold cf3; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf3; omega) (by unfold cf3; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf3; omega : cf3 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf3 H; omega)
    ⟨32, 0, lowf3 u⟩ ⟨53, 21, upf3 u⟩

/-- `w = 5229921706 + 2^33 u`: helper on gate `b41472_28338[0]`, clocks 32/0 and 53/21. -/
def cf4 (u : ℕ) : ℕ := 47488566222742834 + 77998046721343488 * u

theorem lowf4 (u : ℕ) :
    shortcutStep^[32] (H (5229921706 + 2 ^ 33 * u)) = shortcutStep^[0] (cf4 u) := by
  rw [show H (5229921706 + 2 ^ 33 * u) = 2 ^ 32 * (603979776 * u) + 1579383470815432498 by unfold H; ring,
    arm (o := 17) (v := 47488566222742834) (by decide +kernel) (by decide +kernel)]
  show _ = cf4 u
  unfold cf4; ring

theorem upf4 (u : ℕ) :
    shortcutStep^[53] (9 * H (5229921706 + 2 ^ 33 * u) - 1) = shortcutStep^[21] (9 * cf4 u - 1) := by
  rw [show 9 * H (5229921706 + 2 ^ 33 * u) - 1 = 2 ^ 53 * (2592 * u) + 14214451237338892481 by unfold H; omega,
    show 9 * cf4 u - 1 = 2 ^ 21 * (334731302496 * u) + 427397096004685505 by unfold cf4; omega,
    arm (o := 25) (v := 1337124036258098) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 1337124036258098) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf4 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (5229921706 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf4 u) (by unfold cf4; omega) (by unfold cf4; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf4; omega) (by unfold cf4; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf4; omega : cf4 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf4 H; omega)
    ⟨32, 0, lowf4 u⟩ ⟨53, 21, upf4 u⟩

/-- `w = 7739631002 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf5 (u : ℕ) : ℕ := 105415721304182578 + 116997070082015232 * u

theorem lowf5 (u : ℕ) :
    shortcutStep^[33] (H (7739631002 + 2 ^ 33 * u)) = shortcutStep^[0] (cf5 u) := by
  rw [show H (7739631002 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 2337290300027031346 by unfold H; ring,
    arm (o := 18) (v := 105415721304182578) (by decide +kernel) (by decide +kernel)]
  show _ = cf5 u
  unfold cf5; ring

theorem upf5 (u : ℕ) :
    shortcutStep^[56] (9 * H (7739631002 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf5 u - 1) := by
  rw [show 9 * H (7739631002 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 21035612700243282113 by unfold H; omega,
    show 9 * cf5 u - 1 = 2 ^ 23 * (125524238436 * u) + 948741491737643201 by unfold cf5; omega,
    arm (o := 27) (v := 2226123664602284) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 2226123664602284) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf5 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (7739631002 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf5 u) (by unfold cf5; omega) (by unfold cf5; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf5; omega) (by unfold cf5; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf5; omega : cf5 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf5 H; omega)
    ⟨33, 0, lowf5 u⟩ ⟨56, 23, upf5 u⟩

/-- `w = 7957775062 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf6 (u : ℕ) : ℕ := 36128966093033266 + 38999023360671744 * u

theorem lowf6 (u : ℕ) :
    shortcutStep^[33] (H (7957775062 + 2 ^ 33 * u)) = shortcutStep^[0] (cf6 u) := by
  rw [show H (7957775062 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 2403167600274296626 by unfold H; ring,
    arm (o := 17) (v := 36128966093033266) (by decide +kernel) (by decide +kernel)]
  show _ = cf6 u
  unfold cf6; ring

theorem upf6 (u : ℕ) :
    shortcutStep^[56] (9 * H (7957775062 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf6 u - 1) := by
  rw [show 9 * H (7957775062 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 21628508402468669633 by unfold H; omega,
    show 9 * cf6 u - 1 = 2 ^ 23 * (41841412812 * u) + 325160694837299393 by unfold cf6; omega,
    arm (o := 26) (v := 762955898819276) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 762955898819276) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf6 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (7957775062 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf6 u) (by unfold cf6; omega) (by unfold cf6; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf6; omega) (by unfold cf6; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf6; omega : cf6 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf6 H; omega)
    ⟨33, 0, lowf6 u⟩ ⟨56, 23, upf6 u⟩

/-- `w = 8354800073 + 2^33 u`: helper on gate `b41472_37042[0]`, clocks 33/0 and 56/23. -/
def cf7 (u : ℕ) : ℕ := 12643830978563890 + 12999674453557248 * u

theorem lowf7 (u : ℕ) :
    shortcutStep^[33] (H (8354800073 + 2 ^ 33 * u)) = shortcutStep^[0] (cf7 u) := by
  rw [show H (8354800073 + 2 ^ 33 * u) = 2 ^ 33 * (301989888 * u) + 2523065138879385394 by unfold H; ring,
    arm (o := 16) (v := 12643830978563890) (by decide +kernel) (by decide +kernel)]
  show _ = cf7 u
  unfold cf7; ring

theorem upf7 (u : ℕ) :
    shortcutStep^[56] (9 * H (8354800073 + 2 ^ 33 * u) - 1) = shortcutStep^[23] (9 * cf7 u - 1) := by
  rw [show 9 * H (8354800073 + 2 ^ 33 * u) - 1 = 2 ^ 56 * (324 * u) + 22707586249914468545 by unfold H; omega,
    show 9 * cf7 u - 1 = 2 ^ 23 * (13947137604 * u) + 113794478807075009 by unfold cf7; omega,
    arm (o := 25) (v := 267006960673292) (by decide +kernel) (by decide +kernel),
    arm (o := 9) (v := 267006960673292) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf7 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (8354800073 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf7 u) (by unfold cf7; omega) (by unfold cf7; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf7; omega) (by unfold cf7; omega)
        ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf7; omega : cf7 u % 301989888 = 571723570 % 301989888)⟩]
      unfold cf7 H; omega)
    ⟨33, 0, lowf7 u⟩ ⟨56, 23, upf7 u⟩

/-- `w = 8503767428 + 2^33 u`: helper on gate `b41472_28338[0]`, clocks 32/0 and 53/21. -/
def cf8 (u : ℕ) : ℕ := 25738544812746034 + 25999348907114496 * u

theorem lowf8 (u : ℕ) :
    shortcutStep^[32] (H (8503767428 + 2 ^ 33 * u)) = shortcutStep^[0] (cf8 u) := by
  rw [show H (8503767428 + 2 ^ 33 * u) = 2 ^ 32 * (603979776 * u) + 2568051773731491634 by unfold H; ring,
    arm (o := 16) (v := 25738544812746034) (by decide +kernel) (by decide +kernel)]
  show _ = cf8 u
  unfold cf8; ring

theorem upf8 (u : ℕ) :
    shortcutStep^[53] (9 * H (8503767428 + 2 ^ 33 * u) - 1) = shortcutStep^[21] (9 * cf8 u - 1) := by
  rw [show 9 * H (8503767428 + 2 ^ 33 * u) - 1 = 2 ^ 53 * (2592 * u) + 23112465963583424705 by unfold H; omega,
    show 9 * cf8 u - 1 = 2 ^ 21 * (111577100832 * u) + 231646903314714305 by unfold cf8; omega,
    arm (o := 24) (v := 724713960956498) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 724713960956498) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf8 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (8503767428 + 2 ^ 33 * u) - 82) / 288) :=
  paid_of (c := cf8 u) (by unfold cf8; omega) (by unfold cf8; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf8; omega) (by unfold cf8; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf8; omega : cf8 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf8 H; omega)
    ⟨32, 0, lowf8 u⟩ ⟨53, 21, upf8 u⟩

/-- `w = 2125119749 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf9 (u : ℕ) : ℕ := 1072024652440882 + 8666449635704832 * u

theorem lowf9 (u : ℕ) :
    shortcutStep^[33] (H (2125119749 + 2 ^ 34 * u)) = shortcutStep^[0] (cf9 u) := by
  rw [show H (2125119749 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 641764675558821682 by unfold H; ring,
    arm (o := 15) (v := 1072024652440882) (by decide +kernel) (by decide +kernel)]
  show _ = cf9 u
  unfold cf9; ring

theorem upf9 (u : ℕ) :
    shortcutStep^[54] (9 * H (2125119749 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf9 u - 1) := by
  rw [show 9 * H (2125119749 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 5775882080029395137 by unfold H; omega,
    show 9 * cf9 u - 1 = 2 ^ 21 * (37192366944 * u) + 9648221871967937 by unfold cf9; omega,
    arm (o := 23) (v := 30184738017074) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 30184738017074) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf9 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2125119749 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf9 u) (by unfold cf9; omega) (by unfold cf9; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf9; omega) (by unfold cf9; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf9; omega : cf9 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf9 H; omega)
    ⟨33, 0, lowf9 u⟩ ⟨54, 21, upf9 u⟩

/-- `w = 2314470102 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf10 (u : ℕ) : ℕ := 10507888352650546 + 77998046721343488 * u

theorem lowf10 (u : ℕ) :
    shortcutStep^[33] (H (2314470102 + 2 ^ 34 * u)) = shortcutStep^[0] (cf10 u) := by
  rw [show H (2314470102 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 698946567454052146 by unfold H; ring,
    arm (o := 17) (v := 10507888352650546) (by decide +kernel) (by decide +kernel)]
  show _ = cf10 u
  unfold cf10; ring

theorem upf10 (u : ℕ) :
    shortcutStep^[54] (9 * H (2314470102 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf10 u - 1) := by
  rw [show 9 * H (2314470102 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 6290519107086469313 by unfold H; omega,
    show 9 * cf10 u - 1 = 2 ^ 21 * (334731302496 * u) + 94570995173854913 by unfold cf10; omega,
    arm (o := 25) (v := 295868062656242) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 295868062656242) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf10 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (2314470102 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf10 u) (by unfold cf10; omega) (by unfold cf10; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf10; omega) (by unfold cf10; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf10; omega : cf10 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf10 H; omega)
    ⟨33, 0, lowf10 u⟩ ⟨54, 21, upf10 u⟩

/-- `w = 8604754377 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf11 (u : ℕ) : ℕ := 13022102145295666 + 25999348907114496 * u

theorem lowf11 (u : ℕ) :
    shortcutStep^[33] (H (8604754377 + 2 ^ 34 * u)) = shortcutStep^[0] (cf11 u) := by
  rw [show H (8604754377 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 2598548811149463346 by unfold H; ring,
    arm (o := 16) (v := 13022102145295666) (by decide +kernel) (by decide +kernel)]
  show _ = cf11 u
  unfold cf11; ring

theorem upf11 (u : ℕ) :
    shortcutStep^[54] (9 * H (8604754377 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf11 u - 1) := by
  rw [show 9 * H (8604754377 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 23386939300345170113 by unfold H; omega,
    show 9 * cf11 u - 1 = 2 ^ 21 * (111577100832 * u) + 117198919307660993 by unfold cf11; omega,
    arm (o := 24) (v := 366660170353682) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 366660170353682) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf11 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (8604754377 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf11 u) (by unfold cf11; omega) (by unfold cf11; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf11; omega) (by unfold cf11; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf11; omega : cf11 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf11 H; omega)
    ⟨33, 0, lowf11 u⟩ ⟨54, 21, upf11 u⟩

/-- `w = 11436233236 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf12 (u : ℕ) : ℕ := 17307152630244658 + 25999348907114496 * u

theorem lowf12 (u : ℕ) :
    shortcutStep^[33] (H (11436233236 + 2 ^ 34 * u)) = shortcutStep^[0] (cf12 u) := by
  rw [show H (11436233236 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 3453626794653241138 by unfold H; ring,
    arm (o := 16) (v := 17307152630244658) (by decide +kernel) (by decide +kernel)]
  show _ = cf12 u
  unfold cf12; ring

theorem upf12 (u : ℕ) :
    shortcutStep^[54] (9 * H (11436233236 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf12 u - 1) := by
  rw [show 9 * H (11436233236 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 31082641151879170241 by unfold H; omega,
    show 9 * cf12 u - 1 = 2 ^ 21 * (111577100832 * u) + 155764373672201921 by unfold cf12; omega,
    arm (o := 24) (v := 487313297111186) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 487313297111186) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf12 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (11436233236 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf12 u) (by unfold cf12; omega) (by unfold cf12; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf12; omega) (by unfold cf12; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf12; omega : cf12 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf12 H; omega)
    ⟨33, 0, lowf12 u⟩ ⟨54, 21, upf12 u⟩

/-- `w = 11585152410 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf13 (u : ℕ) : ℕ := 157792690285143346 + 233994140164030464 * u

theorem lowf13 (u : ℕ) :
    shortcutStep^[33] (H (11585152410 + 2 ^ 34 * u)) = shortcutStep^[0] (cf13 u) := by
  rw [show H (11585152410 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 3498598879330553650 by unfold H; ring,
    arm (o := 18) (v := 157792690285143346) (by decide +kernel) (by decide +kernel)]
  show _ = cf13 u
  unfold cf13; ring

theorem upf13 (u : ℕ) :
    shortcutStep^[54] (9 * H (11585152410 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf13 u - 1) := by
  rw [show 9 * H (11585152410 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 31487389913974982849 by unfold H; omega,
    show 9 * cf13 u - 1 = 2 ^ 21 * (1004193907488 * u) + 1420134212566290113 by unfold cf13; omega,
    arm (o := 26) (v := 4442930492709842) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 4442930492709842) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf13 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (11585152410 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf13 u) (by unfold cf13; omega) (by unfold cf13; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf13; omega) (by unfold cf13; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf13; omega : cf13 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf13 H; omega)
    ⟨33, 0, lowf13 u⟩ ⟨54, 21, upf13 u⟩

/-- `w = 13127216877 + 2^34 u`: helper on gate `b41472_28338[0]`, clocks 33/0 and 54/21. -/
def cf14 (u : ℕ) : ℕ := 6622073935455538 + 8666449635704832 * u

theorem lowf14 (u : ℕ) :
    shortcutStep^[33] (H (13127216877 + 2 ^ 34 * u)) = shortcutStep^[0] (cf14 u) := by
  rw [show H (13127216877 + 2 ^ 34 * u) = 2 ^ 33 * (603979776 * u) + 3964286755008663346 by unfold H; ring,
    arm (o := 15) (v := 6622073935455538) (by decide +kernel) (by decide +kernel)]
  show _ = cf14 u
  unfold cf14; ring

theorem upf14 (u : ℕ) :
    shortcutStep^[54] (9 * H (13127216877 + 2 ^ 34 * u) - 1) = shortcutStep^[21] (9 * cf14 u - 1) := by
  rw [show 9 * H (13127216877 + 2 ^ 34 * u) - 1 = 2 ^ 54 * (2592 * u) + 35678580795077970113 by unfold H; omega,
    show 9 * cf14 u - 1 = 2 ^ 21 * (37192366944 * u) + 59598665419099841 by unfold cf14; omega,
    arm (o := 23) (v := 186456128985746) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 186456128985746) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf14 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (13127216877 + 2 ^ 34 * u) - 82) / 288) :=
  paid_of (c := cf14 u) (by unfold cf14; omega) (by unfold cf14; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf14; omega) (by unfold cf14; omega)
        ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf14; omega : cf14 u % 603979776 = 1620665650 % 603979776)⟩]
      unfold cf14 H; omega)
    ⟨33, 0, lowf14 u⟩ ⟨54, 21, upf14 u⟩

/-- `w = 54513635437 + 2^36 u`: helper on gate `b4608_1202[8]`, clocks 28/0 and 56/28. -/
def cf15 (u : ℕ) : ℕ := 97776385643072818 + 123256172596690944 * u

theorem lowf15 (u : ℕ) :
    shortcutStep^[28] (H (54513635437 + 2 ^ 36 * u)) = shortcutStep^[0] (cf15 u) := by
  rw [show H (54513635437 + 2 ^ 36 * u) = 2 ^ 28 * (77309411328 * u) + 16462566660664184626 by unfold H; ring,
    arm (o := 13) (v := 97776385643072818) (by decide +kernel) (by decide +kernel)]
  show _ = cf15 u
  unfold cf15; ring

theorem upf15 (u : ℕ) :
    shortcutStep^[56] (9 * H (54513635437 + 2 ^ 36 * u) - 1) = shortcutStep^[28] (9 * cf15 u - 1) := by
  rw [show 9 * H (54513635437 + 2 ^ 36 * u) - 1 = 2 ^ 56 * (2592 * u) + 148163099945977661633 by unfold H; omega,
    show 9 * cf15 u - 1 = 2 ^ 28 * (4132485216 * u) + 879987470787655361 by unfold cf15; omega,
    arm (o := 24) (v := 580724852113505) (by decide +kernel) (by decide +kernel),
    arm (o := 11) (v := 580724852113505) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf15 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (54513635437 + 2 ^ 36 * u) - 82) / 288) :=
  paid_of (c := cf15 u) (by unfold cf15; omega) (by unfold cf15; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf15; omega) (by unfold cf15; omega)
        ⟨_, .b4608_1202Path, Row314JointInterior.b4608_1202[8]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf15; omega : cf15 u % 2087354105856 = 4719324777778 % 2087354105856)⟩]
      unfold cf15 H; omega)
    ⟨28, 0, lowf15 u⟩ ⟨56, 28, upf15 u⟩

/-- `w = 9601222765 + 2^37 u`: helper on gate `b124416_44722[6]`, clocks 28/0 and 58/30. -/
def cf16 (u : ℕ) : ℕ := 17220881571054130 + 246512345193381888 * u

theorem lowf16 (u : ℕ) :
    shortcutStep^[28] (H (9601222765 + 2 ^ 37 * u)) = shortcutStep^[0] (cf16 u) := by
  rw [show H (9601222765 + 2 ^ 37 * u) = 2 ^ 28 * (154618822656 * u) + 2899472188037123890 by unfold H; ring,
    arm (o := 13) (v := 17220881571054130) (by decide +kernel) (by decide +kernel)]
  show _ = cf16 u
  unfold cf16; ring

theorem upf16 (u : ℕ) :
    shortcutStep^[58] (9 * H (9601222765 + 2 ^ 37 * u) - 1) = shortcutStep^[30] (9 * cf16 u - 1) := by
  rw [show 9 * H (9601222765 + 2 ^ 37 * u) - 1 = 2 ^ 58 * (1296 * u) + 26095249692334115009 by unfold H; omega,
    show 9 * cf16 u - 1 = 2 ^ 30 * (2066242608 * u) + 154987934139487169 by unfold cf16; omega,
    arm (o := 25) (v := 76710193145111) (by decide +kernel) (by decide +kernel),
    arm (o := 12) (v := 76710193145111) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf16 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (9601222765 + 2 ^ 37 * u) - 82) / 288) :=
  paid_of (c := cf16 u) (by unfold cf16; omega) (by unfold cf16; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf16; omega) (by unfold cf16; omega)
        ⟨_, .b124416_44722Path, Row314JointInterior.b124416_44722[6]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf16; omega : cf16 u % 154618822656 = 364816564786 % 154618822656)⟩]
      unfold cf16 H; omega)
    ⟨28, 0, lowf16 u⟩ ⟨58, 30, upf16 u⟩

/-- `w = 30577854273 + 2^37 u`: helper on gate `b124416_42162[0]`, clocks 32/0 and 57/25. -/
def cf17 (u : ℕ) : ℕ := 92550681685545778 + 415989582513831936 * u

theorem lowf17 (u : ℕ) :
    shortcutStep^[32] (H (30577854273 + 2 ^ 37 * u)) = shortcutStep^[0] (cf17 u) := by
  rw [show H (30577854273 + 2 ^ 37 * u) = 2 ^ 32 * (9663676416 * u) + 9234202787755314994 by unfold H; ring,
    arm (o := 16) (v := 92550681685545778) (by decide +kernel) (by decide +kernel)]
  show _ = cf17 u
  unfold cf17; ring

theorem upf17 (u : ℕ) :
    shortcutStep^[57] (9 * H (30577854273 + 2 ^ 37 * u) - 1) = shortcutStep^[25] (9 * cf17 u - 1) := by
  rw [show 9 * H (30577854273 + 2 ^ 37 * u) - 1 = 2 ^ 57 * (2592 * u) + 83107825089797834945 by unfold H; omega,
    show 9 * cf17 u - 1 = 2 ^ 25 * (111577100832 * u) + 832956135169912001 by unfold cf17; omega,
    arm (o := 24) (v := 162870442952210) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 162870442952210) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf17 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (30577854273 + 2 ^ 37 * u) - 82) / 288) :=
  paid_of (c := cf17 u) (by unfold cf17; omega) (by unfold cf17; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf17; omega) (by unfold cf17; omega)
        ⟨_, .b124416_42162Path, Row314JointInterior.b124416_42162[0]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf17; omega : cf17 u % 28991029248 = 67806581554 % 28991029248)⟩]
      unfold cf17 H; omega)
    ⟨32, 0, lowf17 u⟩ ⟨57, 25, upf17 u⟩

/-- `w = 104921182317 + 2^37 u`: helper on gate `b124416_60594[3]`, clocks 28/0 and 52/24. -/
def cf18 (u : ℕ) : ℕ := 188188035927980338 + 246512345193381888 * u

theorem lowf18 (u : ℕ) :
    shortcutStep^[28] (H (104921182317 + 2 ^ 37 * u)) = shortcutStep^[0] (cf18 u) := by
  rw [show H (104921182317 + 2 ^ 37 * u) = 2 ^ 28 * (154618822656 * u) + 31685136097310134066 by unfold H; ring,
    arm (o := 13) (v := 188188035927980338) (by decide +kernel) (by decide +kernel)]
  show _ = cf18 u
  unfold cf18; ring

theorem upf18 (u : ℕ) :
    shortcutStep^[52] (9 * H (104921182317 + 2 ^ 37 * u) - 1) = shortcutStep^[24] (9 * cf18 u - 1) := by
  rw [show 9 * H (104921182317 + 2 ^ 37 * u) - 1 = 2 ^ 52 * (82944 * u) + 285166224875791206593 by unfold H; omega,
    show 9 * cf18 u - 1 = 2 ^ 24 * (132239526912 * u) + 1693692323351823041 by unfold cf18; omega,
    arm (o := 23) (v := 5961110472774614) (by decide +kernel) (by decide +kernel),
    arm (o := 10) (v := 5961110472774614) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf18 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (104921182317 + 2 ^ 37 * u) - 82) / 288) :=
  paid_of (c := cf18 u) (by unfold cf18; omega) (by unfold cf18; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf18; omega) (by unfold cf18; omega)
        ⟨_, .b124416_60594Path, Row314JointInterior.b124416_60594[3]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf18; omega : cf18 u % 154618822656 = 384541604146 % 154618822656)⟩]
      unfold cf18 H; omega)
    ⟨28, 0, lowf18 u⟩ ⟨52, 24, upf18 u⟩

/-- `w = 134388600941 + 2^37 u`: helper on gate `b124416_27314[2]`, clocks 28/0 and 49/21. -/
def cf19 (u : ℕ) : ℕ := 241041192098710834 + 246512345193381888 * u

theorem lowf19 (u : ℕ) :
    shortcutStep^[28] (H (134388600941 + 2 ^ 37 * u)) = shortcutStep^[0] (cf19 u) := by
  rw [show H (134388600941 + 2 ^ 37 * u) = 2 ^ 28 * (154618822656 * u) + 40583998547221008178 by unfold H; ring,
    arm (o := 13) (v := 241041192098710834) (by decide +kernel) (by decide +kernel)]
  show _ = cf19 u
  unfold cf19; ring

theorem upf19 (u : ℕ) :
    shortcutStep^[49] (9 * H (134388600941 + 2 ^ 37 * u) - 1) = shortcutStep^[21] (9 * cf19 u - 1) := by
  rw [show 9 * H (134388600941 + 2 ^ 37 * u) - 1 = 2 ^ 49 * (663552 * u) + 365255986924989073601 by unfold H; omega,
    show 9 * cf19 u - 1 = 2 ^ 21 * (1057916215296 * u) + 2169370728888397505 by unfold cf19; omega,
    arm (o := 21) (v := 6786938358419789) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 6786938358419789) (by decide +kernel) (by decide +kernel)]
  ring

theorem paidf19 (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H (134388600941 + 2 ^ 37 * u) - 82) / 288) :=
  paid_of (c := cf19 u) (by unfold cf19; omega) (by unfold cf19; omega)
    (by
      rw [weight_ticket, Cell28FloorPaid.donor_middle L _ (by unfold cf19; omega) (by unfold cf19; omega)
        ⟨_, .b124416_27314Path, Row314JointInterior.b124416_27314[2]'(by decide +kernel),
          List.getElem_mem (by decide +kernel), (by unfold cf19; omega : cf19 u % 154618822656 = 343182656818 % 154618822656)⟩]
      unfold cf19 H; omega)
    ⟨28, 0, lowf19 u⟩ ⟨49, 21, upf19 u⟩

#print axioms paidf0
#print axioms paidf19

end CollatzConjecture.Cell28TicketMore2
