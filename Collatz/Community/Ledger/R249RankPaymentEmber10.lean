import Collatz.Community.Ledger.R249MergerMuse
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314PrepaidRank
import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-!
# R249 previous/rank payment for the candidate helper, conditional on its certificate

Family (caller ray R = 2809 + 16384w, landed `R249CandidateMuse`):
`B(w) = 59393722813804306 + 346266997912240128 * w`,
`c(w) = 3100412886994 + 18075490334784 * w`, with `T^38 (B w) = c w` and
`T^44 (9 * B w - 1) = T^6 (9 * c w - 1)`. The parent height is
`h(w) = (B(w) - 82) / 288 = 206228204214598 + 1202315964973056 * w`, and
`h(w) % 8 = 6`, `B(w) % 576 = 82`, `c(w) % 576 = 82` for every `w`.

At the current residual rank (`Row314ResidualBuyerRank.rank`, built from
`previous = Row314PrepaidRank.weight old`), this file proves, for every `w`:

- `previous_lt_of_certificate`: if `Certificate old (c w)` (an explicit
  hypothesis; on the merger locus this is the template's Cert computation
  of n-f4a8df4a85 / n-99f280e786, not yet landed for this ray), then
  `previous (c w) = c w < B w ≤ previous (B w)`, in particular
  `previous (c w) < previous (B w)` (`Row314PrepaidRank.purchase`).
- `residual_rank_lt_of_certificate`: if also `Live (B w)` at the residual
  rank, then `rank (c w) < rank (B w)`, via the landed
  `Row314ExternalBudget.retained` and `Row314ResidualBuyerRank.retained`.
- `newPurchase_of_certificate`: if also `¬ old (c w) < old (B w)`, then
  `Row314PrepaidFrontier.NewPurchase (B w)` with helper `c w` (transport
  `Q P (c w) → Q P (B w)` is the landed `T^38` meet plus the landed upper
  meet), and hence `not_source_of_certificate`: `¬ Source (h w)`, since
  the `prepaid` Source field is `¬ NewPurchase`. This is the prepaid
  vacuity of the merger locus in n-99f280e786, conditional on the
  certificate and the old-price denial.
- `paid_of_cmerger`: a c-arm merger at any clock `k ≥ 6` gives
  `Row314CommonRank.Paid W (h w)` at every rank `W`, by the landed
  `R249MergerMuse.merged_of_cmerger`.

Not proved here: the certificate `Certificate old (c w)` itself, `Live`
of `B w` or `¬Live` of `c w`, the old-price denial, and the exact Shield
class of `c w` (the dyadic Shield union of n-f4a8df4a85 has no landed
bridge to `Row314TwoFamilyIndependentFootprints.Shield (c w)`; that
missing interface is named in the part handoff, not invented here).

Serves `Row314Ray40ThreeGates.Remaining` / `Row314ResidualBuyerRank.Remaining`
toward `noDivergentOrbit` and `noNontrivialCycle`. Neither row-314 callback
is discharged.
-/

namespace CollatzConjecture.R249RankPaymentEmber10

/-- Parent height of `B(w)`: `B(w) = 82 + 288 * hOf w`. -/
def hOf (w : ℕ) : ℕ := 206228204214598 + 1202315964973056 * w

theorem bOf_eq_parent (w : ℕ) :
    R249CandidateMuse.bOf w = Row314CommonRank.parent (hOf w) := by
  show R249CandidateMuse.bOf w = 82 + 288 * hOf w
  unfold R249CandidateMuse.bOf hOf
  ring

theorem hOf_mod8 (w : ℕ) : hOf w % 8 = 6 := by
  have e : hOf w = 206228204214598 + 8 * (150289495621632 * w) := by
    unfold hOf; ring
  rw [e, Nat.add_mul_mod_self_left]

theorem bOf_mod576 (w : ℕ) : R249CandidateMuse.bOf w % 576 = 82 := by
  have e : R249CandidateMuse.bOf w =
      82 + 576 * (103114102107299 + 601157982486528 * w) := by
    unfold R249CandidateMuse.bOf; ring
  rw [e, Nat.add_mul_mod_self_left]

theorem cOf_pos (w : ℕ) : 0 < R249CandidateMuse.cOf w := by
  unfold R249CandidateMuse.cOf; omega

theorem cOf_lt_bOf (w : ℕ) :
    R249CandidateMuse.cOf w < R249CandidateMuse.bOf w := by
  unfold R249CandidateMuse.cOf R249CandidateMuse.bOf; omega

theorem cOf_mod9 (w : ℕ) : R249CandidateMuse.cOf w % 9 = 1 := by
  have h := R249CandidateMuse.c_mod576 w
  have hdvd : (9 : ℕ) ∣ 576 := by norm_num
  rw [← Nat.mod_mod_of_dvd _ hdvd, h]

theorem floor_cOf (w : ℕ) :
    R249CandidateMuse.cOf w ≤ Row314PrepaidFrontier.old (R249CandidateMuse.cOf w) :=
  Row314BatchMixedPrice.physical Extra (R249CandidateMuse.c_mod576 w)

theorem floor_bOf (w : ℕ) :
    R249CandidateMuse.bOf w ≤ Row314PrepaidFrontier.old (R249CandidateMuse.bOf w) :=
  Row314BatchMixedPrice.physical Extra (bOf_mod576 w)

theorem previous_cOf_of_certificate (w : ℕ)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w)) :
    Row314ExternalBudget.previous (R249CandidateMuse.cOf w) =
      R249CandidateMuse.cOf w :=
  Row314PrepaidRank.at_prepaid (floor_cOf w) cert

theorem le_previous_bOf (w : ℕ) :
    R249CandidateMuse.bOf w ≤ Row314ExternalBudget.previous (R249CandidateMuse.bOf w) :=
  Row314PrepaidRank.physical (floor_bOf w)

theorem previous_lt_of_certificate (w : ℕ)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w)) :
    Row314ExternalBudget.previous (R249CandidateMuse.cOf w) <
      Row314ExternalBudget.previous (R249CandidateMuse.bOf w) :=
  Row314PrepaidRank.purchase (floor_cOf w) (floor_bOf w) cert (cOf_lt_bOf w)

theorem external_rank_lt_of_certificate (w : ℕ)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w)) :
    Row314ExternalBudget.rank (R249CandidateMuse.cOf w) <
      Row314ExternalBudget.rank (R249CandidateMuse.bOf w) :=
  Row314ExternalBudget.retained (bOf_mod576 w) (previous_lt_of_certificate w cert)

theorem residual_rank_lt_of_certificate (w : ℕ)
    (live : Row314ResidualBuyerRank.Live (R249CandidateMuse.bOf w))
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w)) :
    Row314ResidualBuyerRank.rank (R249CandidateMuse.cOf w) <
      Row314ResidualBuyerRank.rank (R249CandidateMuse.bOf w) :=
  Row314ResidualBuyerRank.retained live (external_rank_lt_of_certificate w cert)

private theorem label_iter {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

theorem q_transport (w : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hc : ThreeLowPairRank.Q P (R249CandidateMuse.cOf w)) :
    ThreeLowPairRank.Q P (R249CandidateMuse.bOf w) := by
  have lower : P (R249CandidateMuse.bOf w) ↔ P (R249CandidateMuse.cOf w) :=
    (label_iter inv 38 (R249CandidateMuse.bOf w)).trans
      (Iff.of_eq (congrArg P (R249CandidateMuse.bOrb38 w)))
  have upper : P (9 * R249CandidateMuse.bOf w - 1) ↔
      P (9 * R249CandidateMuse.cOf w - 1) :=
    ((label_iter inv 44 (9 * R249CandidateMuse.bOf w - 1)).trans
      (Iff.of_eq (congrArg P (R249CandidateMuse.meet w)))).trans
      (label_iter inv 6 (9 * R249CandidateMuse.cOf w - 1)).symm
  exact lower.trans (hc.trans upper.symm)

theorem newPurchase_of_certificate (w : ℕ)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w))
    (denied : ¬ Row314PrepaidFrontier.old (R249CandidateMuse.cOf w) <
      Row314PrepaidFrontier.old (R249CandidateMuse.bOf w)) :
    Row314PrepaidFrontier.NewPurchase (R249CandidateMuse.bOf w) :=
  ⟨R249CandidateMuse.cOf w, cOf_pos w, cOf_mod9 w, denied,
    previous_lt_of_certificate w cert,
    fun P inv hc => q_transport w inv hc⟩

theorem not_source_of_certificate (w : ℕ)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old
      (R249CandidateMuse.cOf w))
    (denied : ¬ Row314PrepaidFrontier.old (R249CandidateMuse.cOf w) <
      Row314PrepaidFrontier.old (R249CandidateMuse.bOf w)) :
    ¬ Row314ResidualBuyerRank.Source (hOf w) := by
  intro src
  apply src.prepaid
  rw [← bOf_eq_parent]
  exact newPurchase_of_certificate w cert denied

theorem paid_of_cmerger (W : ℕ → ℕ) (w k : ℕ) (hk : 6 ≤ k)
    (h : shortcutStep^[k] (R249CandidateMuse.cOf w) =
      shortcutStep^[k] (9 * R249CandidateMuse.cOf w - 1)) :
    Row314CommonRank.Paid W (hOf w) := by
  apply Or.inl
  rw [← bOf_eq_parent]
  exact R249MergerMuse.merged_of_cmerger w k hk h

#print axioms bOf_eq_parent
#print axioms hOf_mod8
#print axioms bOf_mod576
#print axioms cOf_mod9
#print axioms previous_lt_of_certificate
#print axioms residual_rank_lt_of_certificate
#print axioms q_transport
#print axioms newPurchase_of_certificate
#print axioms not_source_of_certificate
#print axioms paid_of_cmerger

end CollatzConjecture.R249RankPaymentEmber10
