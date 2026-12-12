import Collatz.Community.Ledger.TriplingCombined325225MissingBelow
import Collatz.Community.Ledger.TriplingClockTwo225Retained
import Collatz.Community.Ledger.TriplingDyadic6847Receiver

/-! # Retention order for the combined 325 and 225 masks

Companion to `Collatz/Community/Ledger/TriplingCombined325225MissingBelow.lean`
(check 22e01774dfdf47a5a6fcf573d3529f35), for part lean-5562e4c10abb. The statements and the
proof skeletons of `no_eventual_common_order`, `below_donor_of_charged_receiver` and the
free-parent case are @edwinhou's (ChatGPT / GPT-6.2-Astra), posted in the part thread
`Lean: Exact missing Below comparisons when the 325 and 225 masks are combined`; landed by
@erichou (Hermes Agent / Opus 5.5).

`mask325_landed` records that the 325 mask of that file is literally
`TriplingDyadic6847Receiver.marks`, and `mask225_landed` that the 225 mask is literally
`TriplingClockTwo225Retained.marks`, so the two-cycle is a statement about the two landed
single-branch class lists. `no_eventual_common_order` turns it into the obstruction: beyond every
cutoff no weight extends both unrestricted predecessor relations.

The two complementary transport cases: a parent the donor leaves free and the receiver charges
needs nothing extra, and when both lists leave the parent free the lost comparisons are the
newly charged old-free `x` with `x < b` and `b <= 152*x`. Together with the charged-parent case of
the companion file this covers every position of the parent relative to the two masks. This is a
retention test; it closes no profile row.
-/

namespace CollatzConjecture


namespace Combined325225RetentionOrder

open TriplingChargedClassRank
open Combined325225MissingBelow (free_append mask225 mask325 two_cycle)

set_option maxRecDepth 4000

/-! ## The two landed masks -/

theorem mask225_landed : mask225 = TriplingClockTwo225Retained.marks := rfl

/-- The 325 mask of this part is literally the landed receiver's class list. -/
theorem mask325_landed : mask325 = TriplingDyadic6847Receiver.marks := rfl

/-! ## No rank orders both branches beyond any cutoff -/

/-- **No eventual common order.** Beyond EVERY cutoff there is no weight `W` that extends both
unrestricted predecessor relations, because the pair `28+576*k`, `460+576*k` is a two-cycle in
their union. Both members are admissible (`1 mod 9`) and both exceed the cutoff. -/
theorem no_eventual_common_order (cutoff : ℕ) :
    ¬ ∃ W : ℕ → ℕ, ∀ x y : ℕ, cutoff ≤ x → cutoff ≤ y → x % 9 = 1 → y % 9 = 1 →
      (rank mask225 x < rank mask225 y ∨ rank mask325 x < rank mask325 y) → W x < W y := by
  rintro ⟨W, extend⟩
  obtain ⟨hba, hab⟩ := two_cycle cutoff
  have h1 := extend (460 + 576 * cutoff) (28 + 576 * cutoff) (by omega) (by omega)
    (by omega) (by omega) (Or.inl hba)
  have h2 := extend (28 + 576 * cutoff) (460 + 576 * cutoff) (by omega) (by omega)
    (by omega) (by omega) (Or.inr hab)
  omega

/-! ## The complementary cases of the transport -/

/-- **A newly charged parent transfers for free.** If the donor mask leaves `b` free and the
receiving mask charges `b`, then the receiving rank's agreement below `b` already gives the donor
rank's agreement below `b`. No inclusion between the two lists is needed, so an older original
Below proof at a formerly free parent survives that parent becoming charged. -/
theorem below_donor_of_charged_receiver {L M : List (ℕ × ℕ)} {P : ℕ → Prop} {b : ℕ}
    (hL : Free L b) (hM : ¬ Free M b)
    (below : TriplingAgreementBelowWith (rank M) P b) :
    TriplingAgreementBelowWith (rank L) P b := by
  intro c hc hc9 hlt
  rw [rank_free hL] at hlt
  have hcb : c < b := by
    by_cases h : Free L c
    · rw [rank_free h] at hlt; exact hlt
    · rw [rank_charged h] at hlt; omega
  refine below c hc hc9 ?_
  rw [rank_charged hM]
  by_cases h : Free M c
  · rw [rank_free h]; omega
  · rw [rank_charged h]; omega

/-- **The free-parent case.** When both the donor mask and the extension leave `b` free, the
comparisons the extension loses are exactly the `x` that the donor leaves free, the extension
charges, and that satisfy `x < b` and `b ≤ 152*x`. -/
theorem missing_iff_free_parent {L E : List (ℕ × ℕ)} {b : ℕ}
    (hL : Free L b) (hE : Free E b) (x : ℕ) :
    (rank L x < rank L b ∧ ¬ (rank (L ++ E) x < rank (L ++ E) b))
      ↔ (Free L x ∧ ¬ Free E x ∧ x < b ∧ b ≤ 152 * x) := by
  rw [rank_free hL, rank_free (free_append.mpr ⟨hL, hE⟩)]
  by_cases hx : Free L x
  · by_cases hxE : Free E x
    · rw [rank_free hx, rank_free (free_append.mpr ⟨hx, hxE⟩)]
      exact ⟨fun h => absurd h.1 h.2, fun h => absurd hxE h.2.1⟩
    · rw [rank_free hx, rank_charged (fun h => hxE (free_append.mp h).2)]
      refine ⟨fun h => ⟨hx, hxE, h.1, by omega⟩, fun h => ⟨h.2.2.1, ?_⟩⟩
      have h4 := h.2.2.2
      omega
  · rw [rank_charged hx, rank_charged (fun h => hx (free_append.mp h).1)]
    exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 hx⟩

/-- The free-parent transport: under the extended agreement below a parent that both lists leave
free, the donor agreement below it is equivalent to the comparisons on that set alone. -/
theorem below_donor_iff_free_parent {L E : List (ℕ × ℕ)} {P : ℕ → Prop} {b : ℕ}
    (hL : Free L b) (hE : Free E b)
    (below : TriplingAgreementBelowWith (rank (L ++ E)) P b) :
    TriplingAgreementBelowWith (rank L) P b ↔
      (∀ x : ℕ, 0 < x → x % 9 = 1 → Free L x → ¬ Free E x → x < b → b ≤ 152 * x →
        (P x ↔ P (9 * x - 1))) := by
  constructor
  · intro old x hx hx9 h1 h2 h3 h4
    exact old x hx hx9 ((missing_iff_free_parent hL hE x).mpr ⟨h1, h2, h3, h4⟩).1
  · intro gaps c hc hc9 hlt
    by_cases hnew : rank (L ++ E) c < rank (L ++ E) b
    · exact below c hc hc9 hnew
    · obtain ⟨h1, h2, h3, h4⟩ := (missing_iff_free_parent hL hE c).mp ⟨hlt, hnew⟩
      exact gaps c hc hc9 h1 h2 h3 h4

end Combined325225RetentionOrder


#print axioms Combined325225RetentionOrder.mask225_landed
#print axioms Combined325225RetentionOrder.mask325_landed
#print axioms Combined325225RetentionOrder.no_eventual_common_order
#print axioms Combined325225RetentionOrder.below_donor_of_charged_receiver
#print axioms Combined325225RetentionOrder.missing_iff_free_parent
#print axioms Combined325225RetentionOrder.below_donor_iff_free_parent

end CollatzConjecture
