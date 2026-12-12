import Collatz.Community.Ledger.Cell28FloorPaid
import Collatz.Community.Ledger.ForwardLinkOnEGFourShadows

/-!
# Self-return of the Interior ticket `b41472_37042[0]` (source: n-751a229589, section 2)

`H w := 571723570 + 301989888 * w` is gate `0` of the Interior book `b41472_37042`.
For every `u`, with `w := 42221677 + 2^28 * u` and `w' := 250766 + 3^13 * u`:

* `lower_return`: `T^[28] (H w) = H w'`;
* `upper_return`: `T^[51] (9 * H w - 1) = T^[23] (9 * H w' - 1)`;
* `geometry`: `0 < H w'`, `H w' < H w`, `H w' % 9 = 1`;
* `weight_ticket`: `Row314MiddleFootprints.weight L (H x) = H x` for every `x`;
* `paid`: `Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((H w - 82) / 288)`, by the
  single-helper clause with helper `H w'` (clocks `28/0` and `51/23`).

Both identities are forced-prefix affine identities: the slope of `H w` in `u` is `2^53 * 9`.
-/

namespace CollatzConjecture.Cell28TicketSelfReturn

open ForwardLinkOnEGFourShadows (fastStep oddCount iterate_add_pow_two iterate_shortcutStep_eq_fast)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def H (w : ℕ) : ℕ := 571723570 + 301989888 * w

theorem lower_return (u : ℕ) :
    shortcutStep^[28] (H (42221677 + 2 ^ 28 * u)) = H (250766 + 3 ^ 13 * u) := by
  have e : H (42221677 + 2 ^ 28 * u) = 2 ^ 28 * (301989888 * u) + 12750520080125746 := by
    unfold H; ring
  have c : oddCount 28 12750520080125746 = 13 := by decide +kernel
  have v : fastStep^[28] 12750520080125746 = 75729367977778 := by decide +kernel
  rw [iterate_shortcutStep_eq_fast, e, iterate_add_pow_two, c, v]
  unfold H; ring

theorem upper_return (u : ℕ) :
    shortcutStep^[51] (9 * H (42221677 + 2 ^ 28 * u) - 1) =
      shortcutStep^[23] (9 * H (250766 + 3 ^ 13 * u) - 1) := by
  have e1 : 9 * H (42221677 + 2 ^ 28 * u) - 1 =
      2 ^ 51 * (324 * u) + 114754680721131713 := by
    unfold H; omega
  have e2 : 9 * H (250766 + 3 ^ 13 * u) - 1 =
      2 ^ 23 * (324 * (3 ^ 13 * u)) + 681564311800001 := by
    unfold H; omega
  have c1 : oddCount 51 114754680721131713 = 22 := by decide +kernel
  have v1 : fastStep^[51] 114754680721131713 = 1599220079084 := by decide +kernel
  have c2 : oddCount 23 681564311800001 = 9 := by decide +kernel
  have v2 : fastStep^[23] 681564311800001 = 1599220079084 := by decide +kernel
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast, e1, e2,
    iterate_add_pow_two, iterate_add_pow_two, c1, v1, c2, v2]
  ring

theorem geometry (u : ℕ) :
    0 < H (250766 + 3 ^ 13 * u) ∧
      H (250766 + 3 ^ 13 * u) < H (42221677 + 2 ^ 28 * u) ∧
      H (250766 + 3 ^ 13 * u) % 9 = 1 := by
  unfold H
  refine ⟨by omega, by omega, by omega⟩

theorem five (x : ℕ) : H x % 2304 = 2098 := by unfold H; omega

theorem nonspecial (x : ℕ) : H x % 9437184 ≠ 6010930 := by unfold H; omega

theorem gate_residue (x : ℕ) : H x % 301989888 = 571723570 % 301989888 := by unfold H; omega

theorem donors (x : ℕ) : Row314JointInterior.Donors (H x) :=
  ⟨_, .b41472_37042Path, Row314JointInterior.b41472_37042[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), gate_residue x⟩

/-- Every point of the ticket has fee one on the MiddleFootprints rank. -/
theorem weight_ticket (L x : ℕ) : Row314MiddleFootprints.weight L (H x) = H x :=
  Cell28FloorPaid.donor_middle L _ (five x) (nonspecial x) (donors x)

/-- The class `w = 42221677 + 2^28 u` of the ticket is `Paid` at the current rank. -/
theorem paid (L u : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L)
      ((H (42221677 + 2 ^ 28 * u) - 82) / 288) := by
  have e : Row314CommonRank.parent ((H (42221677 + 2 ^ 28 * u) - 82) / 288) =
      H (42221677 + 2 ^ 28 * u) := Cell28FloorPaid.parent_of (five _)
  obtain ⟨pos, small, nine⟩ := geometry u
  unfold Row314CommonRank.Paid
  rw [e]
  refine Or.inr (Or.inr (Or.inl ⟨H (250766 + 3 ^ 13 * u), pos, nine, ?_,
    ⟨28, 0, lower_return u⟩, ⟨51, 23, upper_return u⟩⟩))
  rw [weight_ticket, weight_ticket]
  exact small

/-- The callback at these callers on the current rank, for every shortcut-invariant label. -/
theorem callback (L u : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Row314CommonRank.parent ((H (42221677 + 2 ^ 28 * u) - 82) / 288))) :
    ThreeLowPairRank.Q P (Row314CommonRank.parent ((H (42221677 + 2 ^ 28 * u) - 82) / 288)) :=
  Row314CommonRank.pay inv (paid L u) below

#print axioms lower_return
#print axioms upper_return
#print axioms paid

end CollatzConjecture.Cell28TicketSelfReturn
