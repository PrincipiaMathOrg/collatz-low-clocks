import Collatz.Community.Ledger.Cell28TicketSelfReturn
import Collatz.Community.Ledger.TriplingRankWall

/-!
# The Interior ticket `H w = 571723570 + 301989888 w`: universal row link and three helper families

Source: n-751a229589, sections 1 and 3 (exact identities replayed there; here Lean-checked).
`T` = `shortcutStep`, `H` = `Cell28TicketSelfReturn.H`, weights at `Row314MiddleFootprints.weight L`.

* `row_link`: for every `w`, with `C w := 22612114 + 11943936 w = 82 + 288 (37042 + 41472 (w+1))`,
  `T^11 (H w) = C w` and `T^19 (9 H w - 1) = T^8 (9 C w - 1)`; hence `q_iff_row`: for every
  shortcut-invariant `P`, `Q P (H w) ↔ Q P (C w)`. The ticket's own callback is the callback of the
  book row `b41472_37042` at `t = w + 1`.
* Family A (straight, `w = 253120621 + 2^29 u`): helper `cA u = 454000534709554 + 962938848411648 u`
  on gate `b41472_28338[0]`, `T^28 (H w) = cA u`, `T^49 (9 H w - 1) = T^21 (9 cA u - 1)`, so `paidA`:
  `Row314CommonRank.Paid (weight L) ((H w - 82)/288)`.
* Families B (`w = 1001449557 + 2^30 u`, gate `b124416_32946[2]`) and C (`w = 25320789 + 2^30 u`,
  gate `b41472_29874[0]`), exchanged: helper `c` with `T^a (H w) = T^b (9 c - 1)` and
  `T^33 (9 H w - 1) = T^10 c`; `callbackB`, `callbackC`: the callback at these callers on the
  current rank for every shortcut-invariant `P` (fee 1 at both ends, `c < H w`).
-/

namespace CollatzConjecture.Cell28TicketHelpers

open ForwardLinkOnEGFourShadows (fastStep oddCount iterate_add_pow_two iterate_shortcutStep_eq_fast)
open Cell28TicketSelfReturn (H weight_ticket)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem arm {a x0 o v : ℕ} (hc : oddCount a x0 = o) (hv : fastStep^[a] x0 = v) (A : ℕ) :
    shortcutStep^[a] (2 ^ a * A + x0) = 3 ^ o * A + v := by
  rw [iterate_shortcutStep_eq_fast, iterate_add_pow_two, hc, hv]

/-! ## Section 1: the universal row link -/

def C (w : ℕ) : ℕ := 22612114 + 11943936 * w

theorem C_parent (w : ℕ) : C w = Row314CommonRank.parent (37042 + 41472 * (w + 1)) := by
  unfold C Row314CommonRank.parent; ring

theorem row_link (w : ℕ) :
    shortcutStep^[11] (H w) = C w ∧
      shortcutStep^[19] (9 * H w - 1) = shortcutStep^[8] (9 * C w - 1) := by
  constructor
  · rw [show H w = 2 ^ 11 * (147456 * w) + 571723570 by unfold H; ring,
      arm (o := 4) (v := 22612114) (by decide +kernel) (by decide +kernel)]
    unfold C; ring
  · rw [show 9 * H w - 1 = 2 ^ 19 * (5184 * w) + 5145512129 by unfold H; omega,
      show 9 * C w - 1 = 2 ^ 8 * (419904 * w) + 203509025 by unfold C; omega,
      arm (o := 8) (v := 64391528) (by decide +kernel) (by decide +kernel),
      arm (o := 4) (v := 64391528) (by decide +kernel) (by decide +kernel)]
    ring

theorem q_iff_row {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ) :
    ThreeLowPairRank.Q P (H w) ↔ ThreeLowPairRank.Q P (C w) := by
  have a : P (H w) ↔ P (C w) := TriplingRankWall.meets_label inv ⟨11, 0, (row_link w).1⟩
  have b : P (9 * H w - 1) ↔ P (9 * C w - 1) :=
    TriplingRankWall.meets_label inv ⟨19, 8, (row_link w).2⟩
  exact iff_congr a b

/-! ## Family A: straight helper on gate `b41472_28338[0]` -/

def cA (u : ℕ) : ℕ := 454000534709554 + 962938848411648 * u

theorem lowA (u : ℕ) : shortcutStep^[28] (H (253120621 + 2 ^ 29 * u)) = shortcutStep^[0] (cA u) := by
  rw [show H (253120621 + 2 ^ 29 * u) = 2 ^ 28 * (603979776 * u) + 76439868558004018 by unfold H; ring,
    arm (o := 13) (v := 454000534709554) (by decide +kernel) (by decide +kernel)]
  show _ = cA u
  unfold cA; ring

theorem upA (u : ℕ) :
    shortcutStep^[49] (9 * H (253120621 + 2 ^ 29 * u) - 1) = shortcutStep^[21] (9 * cA u - 1) := by
  rw [show 9 * H (253120621 + 2 ^ 29 * u) - 1 = 2 ^ 49 * (2592 * u) + 687958817022036161 by
      unfold H; omega,
    show 9 * cA u - 1 = 2 ^ 21 * (4132485216 * u) + 4086004812385985 by unfold cA; omega,
    arm (o := 21) (v := 12783182894738) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 12783182894738) (by decide +kernel) (by decide +kernel)]
  ring

theorem weightA (L u : ℕ) : Row314MiddleFootprints.weight L (cA u) = cA u :=
  Cell28FloorPaid.donor_middle L _ (by unfold cA; omega) (by unfold cA; omega)
    ⟨_, .b41472_28338Path, Row314JointInterior.b41472_28338[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), (by unfold cA; omega : cA u % 603979776 = 1620665650 % 603979776)⟩

theorem paidA (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L)
      ((H (253120621 + 2 ^ 29 * u) - 82) / 288) := by
  have e : Row314CommonRank.parent ((H (253120621 + 2 ^ 29 * u) - 82) / 288) =
      H (253120621 + 2 ^ 29 * u) := Cell28FloorPaid.parent_of (Cell28TicketSelfReturn.five _)
  unfold Row314CommonRank.Paid
  rw [e]
  refine Or.inr (Or.inr (Or.inl ⟨cA u, by unfold cA; omega, by unfold cA; omega, ?_,
    ⟨28, 0, lowA u⟩, ⟨49, 21, upA u⟩⟩))
  rw [weightA, weight_ticket]
  unfold cA H; omega

/-! ## Exchanged helpers -/

/-- An exchanged pair: `H ~ 9c-1`, `9H-1 ~ c`, `c` cheaper, gives the callback at `H`. -/
theorem exchanged {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b c : ℕ}
    (pos : 0 < c) (nine : c % 9 = 1)
    (cheap : Row314MiddleFootprints.weight L c < Row314MiddleFootprints.weight L b)
    (m1 : LinkReachWall.Meets b (9 * c - 1)) (m2 : LinkReachWall.Meets (9 * b - 1) c)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P b) :
    ThreeLowPairRank.Q P b :=
  (TriplingRankWall.meets_label inv m1).trans
    ((below c pos nine cheap).symm.trans (TriplingRankWall.meets_label inv m2).symm)

/-! ## Family B: exchanged helper on gate `b124416_32946[2]` -/

def cB (u : ℕ) : ℕ := 236538380012338 + 253613523861504 * u

theorem lowB (u : ℕ) :
    shortcutStep^[41] (H (1001449557 + 2 ^ 30 * u)) = shortcutStep^[18] (9 * cB u - 1) := by
  rw [show H (1001449557 + 2 ^ 30 * u) = 2 ^ 41 * (147456 * u) + 302427640127803186 by unfold H; ring,
    show 9 * cB u - 1 = 2 ^ 18 * (8707129344 * u) + 2128845420111041 by unfold cB; omega,
    arm (o := 18) (v := 53281230168719) (by decide +kernel) (by decide +kernel),
    arm (o := 8) (v := 53281230168719) (by decide +kernel) (by decide +kernel)]
  ring

theorem upB (u : ℕ) :
    shortcutStep^[33] (9 * H (1001449557 + 2 ^ 30 * u) - 1) = shortcutStep^[10] (cB u) := by
  rw [show 9 * H (1001449557 + 2 ^ 30 * u) - 1 = 2 ^ 33 * (339738624 * u) + 2721848761150228673 by
      unfold H; omega,
    show cB u = 2 ^ 10 * (247669456896 * u) + 236538380012338 by unfold cB; ring,
    arm (o := 10) (v := 18710555450195) (by decide +kernel) (by decide +kernel),
    arm (o := 4) (v := 18710555450195) (by decide +kernel) (by decide +kernel)]
  ring

theorem weightB (L u : ℕ) : Row314MiddleFootprints.weight L (cB u) = cB u :=
  Cell28FloorPaid.donor_middle L _ (by unfold cB; omega) (by unfold cB; omega)
    ⟨_, .b124416_32946Path, Row314JointInterior.b124416_32946[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),
      (by unfold cB; omega : cB u % 38654705664 = 87545465650 % 38654705664)⟩

theorem callbackB (L u : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Row314CommonRank.parent ((H (1001449557 + 2 ^ 30 * u) - 82) / 288))) :
    ThreeLowPairRank.Q P (Row314CommonRank.parent ((H (1001449557 + 2 ^ 30 * u) - 82) / 288)) := by
  have e : Row314CommonRank.parent ((H (1001449557 + 2 ^ 30 * u) - 82) / 288) =
      H (1001449557 + 2 ^ 30 * u) := Cell28FloorPaid.parent_of (Cell28TicketSelfReturn.five _)
  rw [e] at below ⊢
  refine exchanged inv (c := cB u) (by unfold cB; omega) (by unfold cB; omega) ?_
    ⟨41, 18, lowB u⟩ ⟨33, 10, upB u⟩ below
  rw [weightB, weight_ticket]
  unfold cB H; omega

/-! ## Family C: exchanged helper on gate `b41472_29874[0]` -/

def cC (u : ℕ) : ℕ := 5980669525810 + 253613523861504 * u

theorem lowC (u : ℕ) :
    shortcutStep^[55] (H (25320789 + 2 ^ 30 * u)) = shortcutStep^[32] (9 * cC u - 1) := by
  rw [show H (25320789 + 2 ^ 30 * u) = 2 ^ 55 * (9 * u) + 7646622805905202 by unfold H; ring,
    show 9 * cC u - 1 = 2 ^ 32 * (531441 * u) + 53826025732289 by unfold cC; omega,
    arm (o := 26) (v := 539476497155) (by decide +kernel) (by decide +kernel),
    arm (o := 16) (v := 539476497155) (by decide +kernel) (by decide +kernel)]
  ring

theorem upC (u : ℕ) :
    shortcutStep^[33] (9 * H (25320789 + 2 ^ 30 * u) - 1) = shortcutStep^[10] (cC u) := by
  rw [show 9 * H (25320789 + 2 ^ 30 * u) - 1 = 2 ^ 33 * (339738624 * u) + 68819605253146817 by
      unfold H; omega,
    show cC u = 2 ^ 10 * (247669456896 * u) + 5980669525810 by unfold cC; ring,
    arm (o := 10) (v := 473080304288) (by decide +kernel) (by decide +kernel),
    arm (o := 4) (v := 473080304288) (by decide +kernel) (by decide +kernel)]
  ring

theorem weightC (L u : ℕ) : Row314MiddleFootprints.weight L (cC u) = cC u :=
  Cell28FloorPaid.donor_middle L _ (by unfold cC; omega) (by unfold cC; omega)
    ⟨_, .b41472_29874Path, Row314JointInterior.b41472_29874[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),
      (by unfold cC; omega : cC u % 38654705664 = 105154264882 % 38654705664)⟩

theorem callbackC (L u : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Row314CommonRank.parent ((H (25320789 + 2 ^ 30 * u) - 82) / 288))) :
    ThreeLowPairRank.Q P (Row314CommonRank.parent ((H (25320789 + 2 ^ 30 * u) - 82) / 288)) := by
  have e : Row314CommonRank.parent ((H (25320789 + 2 ^ 30 * u) - 82) / 288) =
      H (25320789 + 2 ^ 30 * u) := Cell28FloorPaid.parent_of (Cell28TicketSelfReturn.five _)
  rw [e] at below ⊢
  refine exchanged inv (c := cC u) (by unfold cC; omega) (by unfold cC; omega) ?_
    ⟨55, 32, lowC u⟩ ⟨33, 10, upC u⟩ below
  rw [weightC, weight_ticket]
  unfold cC H; omega

#print axioms q_iff_row
#print axioms paidA
#print axioms callbackB
#print axioms callbackC

end CollatzConjecture.Cell28TicketHelpers
