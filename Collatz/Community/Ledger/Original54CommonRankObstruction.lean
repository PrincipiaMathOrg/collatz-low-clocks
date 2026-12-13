import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Original54RebookedCell
import Collatz.Community.Ledger.Row314Floor127PairRenewal

/-! The uniform 54-coefficient donor at the two common ranks.

For `X = 2^24 * (1+q)`, `n = 54X-332` and `w = 243X-1430` meet on both
arms, so `Q P w ↔ Q P n` for shortcut-invariant `P`.  But `n` is a
protected grade-one row-224 parent (`n % 288 = 244`), not a live row-314
helper: at every tariff weight its key is `M * L * n`, where `M` is the
tariff ceiling.  This module instantiates that obstruction at the two
named common ranks and gives the exact necessary size of a caller that
could still use the donor.

* `Row314CompSixRank.weight`: ceiling `M = 2^167`; a guarded callback
  caller (even `h`, or `h % 8 = 7`, nonspecial) has price `1`, hence
  weight `parent h`.  Descent from `n` needs `parent h > 2^244 * n`
  when `L > 2^77`.
* `Row314BuyerFootprints.weight`: ceiling `M = 2^807`.  A caller spent
  at most `2^94 * B` needs `B > 2^790 * n`.

In particular no bounded-coefficient cousin `B = O(X)` can use `n` or
`w` as a Paid helper at either rank.  The crossed 54 book
(`Original54RebookedCell.crossed_at_low`) is the same-rank bypass; this
module does not discharge either row-314 callback. -/

namespace CollatzConjecture.Original54CommonRankObstruction
open ThreeRow224Price (Live)
open Row314TariffBottom (parent)
open Original54RebookedCell (n w)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

/-- Lower-arm contact of the uniform donor, for every `q`. -/
theorem contact_lower (q : ℕ) :
    shortcutStep^[10] (n q) = shortcutStep^[9] (w q) := by
  have hn : shortcutStep^[10] (905969332 + 905969664 * q) =
      71663591 + 71663616 * q :=
    Row314Floor127PairRenewal.affine_eval 905969332 905969664 10 q
      71663591 71663616 (by decide) (by decide +kernel) (by decide +kernel)
  have hw : shortcutStep^[9] (4076862058 + 4076863488 * q) =
      71663591 + 71663616 * q :=
    Row314Floor127PairRenewal.affine_eval 4076862058 4076863488 9 q
      71663591 71663616 (by decide) (by decide +kernel) (by decide +kernel)
  rw [show n q = 905969332 + 905969664 * q by norm_num [n, Original54RebookedCell.lane] <;> omega,
    show w q = 4076862058 + 4076863488 * q by norm_num [w, Original54RebookedCell.lane] <;> omega]
  rw [hn, hw]

/-- Upper-arm contact of the uniform donor, for every `q`. -/
theorem contact_upper (q : ℕ) :
    shortcutStep^[24] (9 * n q - 1) = shortcutStep^[23] (9 * w q - 1) := by
  have hn : shortcutStep^[24] (8153723987 + 8153726976 * q) =
      28697804 + 28697814 * q :=
    Row314Floor127PairRenewal.affine_eval 8153723987 8153726976 24 q
      28697804 28697814 (by decide) (by decide +kernel) (by decide +kernel)
  have hw : shortcutStep^[23] (36691758521 + 36691771392 * q) =
      28697804 + 28697814 * q :=
    Row314Floor127PairRenewal.affine_eval 36691758521 36691771392 23 q
      28697804 28697814 (by decide) (by decide +kernel) (by decide +kernel)
  rw [show 9 * n q - 1 = 8153723987 + 8153726976 * q by
        unfold n Original54RebookedCell.lane; omega,
    show 9 * w q - 1 = 36691758521 + 36691771392 * q by
        unfold w Original54RebookedCell.lane; omega]
  rw [hn, hw]

theorem ceiling_compSix : Row314CompSixRank.ceiling = 2 ^ 167 := by
  show (2 : ℕ) ^ 64 * (2 ^ 29 * (2 ^ 30 * 2 ^ 44)) = 2 ^ 167
  rw [← pow_add, ← pow_add, ← pow_add]

theorem ceiling_buyer :
    Row314TariffBottom.ceiling Row314FootRank.high = 2 ^ 807 := by
  unfold Row314TariffBottom.ceiling Row314FootRank.high
  rw [ceiling_compSix, ← pow_add]

theorem compSix_weight_eq (L : ℕ) :
    Row314CompSixRank.weight L =
      ThreeRow314Price.weight L Row314CompSixRank.price (2 ^ 167) := by
  rw [Row314CompSixRank.weight, ceiling_compSix]

theorem buyer_weight_eq (L : ℕ) :
    Row314BuyerFootprints.weight L =
      ThreeRow314Price.weight L
        (Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L)) (2 ^ 807) := by
  unfold Row314BuyerFootprints.weight Row314MiddleRaise.weight
    Row314TariffBottom.weight
  rw [ceiling_buyer]

/-- A guarded callback caller is not Raised and not comp-six priced. -/
theorem price_parent_callback {h : ℕ}
    (family : h % 2 = 0 ∨ h % 8 = 7) (special : h % 32768 ≠ 20871) :
    Row314CompSixRank.price (parent h) = 1 := by
  have raised : ¬ Row314OwnThreeFourFive.Raised (parent h) := by
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have not946 : parent h % 4608 ≠ 946 := by unfold parent; omega
  unfold Row314CompSixRank.price
  rw [if_neg raised, if_neg not946]

/-- A guarded callback caller is live on row 314. -/
theorem live_parent_callback {h : ℕ}
    (family : h % 2 = 0 ∨ h % 8 = 7) : Live (parent h) := by
  have guard : Row314CommonRank.Guard h := by
    rintro (own | comp | ⟨g, v, e, _⟩)
    · norm_num at own
      omega
    · norm_num at comp
      omega
    · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * v := by
        apply dvd_mul_of_dvd_left _ v
        change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
        exact Nat.pow_dvd_pow 4 (by omega)
      obtain ⟨z, hz⟩ := dvd
      rw [hz] at e
      unfold Row314SeedContraction.parent at e
      omega
  exact ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by unfold parent; omega)⟩

/-- At the CompSix common rank a guarded callback caller weighs itself. -/
theorem weight_parent_compSix {L h : ℕ}
    (family : h % 2 = 0 ∨ h % 8 = 7) (special : h % 32768 ≠ 20871) :
    Row314CompSixRank.weight L (parent h) = parent h := by
  rw [Row314CompSixRank.weight,
    ThreeRow314Price.at_open314 (live_parent_callback family)
      (by unfold parent; omega),
    price_parent_callback family special, one_mul]

theorem weight_n_compSix (L q : ℕ) :
    Row314CompSixRank.weight L (n q) = 2 ^ 167 * L * n q := by
  rw [compSix_weight_eq]
  exact Original54RebookedCell.n_rank L (2 ^ 167) q _

theorem weight_n_buyer (L q : ℕ) :
    Row314BuyerFootprints.weight L (n q) = 2 ^ 807 * L * n q := by
  rw [buyer_weight_eq]
  exact Original54RebookedCell.n_rank L (2 ^ 807) q _

/-- Necessary size at the CompSix rank: descent from the donor `n`
forces the caller to exceed `2^244 * n` (for `L > 2^77`). -/
theorem necessary_size_compSix {L h q : ℕ} (large : 2 ^ 77 < L)
    (family : h % 2 = 0 ∨ h % 8 = 7) (special : h % 32768 ≠ 20871)
    (descent : Row314CompSixRank.weight L (n q) <
      Row314CompSixRank.weight L (parent h)) :
    2 ^ 244 * n q < parent h := by
  rw [weight_n_compSix, weight_parent_compSix family special] at descent
  have hpos : 0 < n q := by norm_num [n, Original54RebookedCell.lane] <;> omega
  have step : (2 : ℕ) ^ 244 * n q < 2 ^ 167 * L * n q := by
    have e : (2 : ℕ) ^ 244 = 2 ^ 167 * 2 ^ 77 := by rw [← pow_add]
    rw [e]
    calc 2 ^ 167 * 2 ^ 77 * n q = 2 ^ 167 * (2 ^ 77 * n q) := by ring
      _ < 2 ^ 167 * L * n q := by
          rw [mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_right large hpos) (by positivity)
  exact step.trans descent

/-- No bounded caller can use `n` or `w` at the CompSix rank. -/
theorem no_descent_compSix {L h q : ℕ} (large : 2 ^ 77 < L)
    (family : h % 2 = 0 ∨ h % 8 = 7) (special : h % 32768 ≠ 20871)
    (size : parent h ≤ 2 ^ 244 * n q) :
    ¬ Row314CompSixRank.weight L (n q) <
        Row314CompSixRank.weight L (parent h) ∧
    ¬ Row314CompSixRank.weight L (w q) <
        Row314CompSixRank.weight L (parent h) := by
  constructor
  · intro descent
    exact absurd (necessary_size_compSix large family special descent)
      (not_lt_of_ge size)
  · intro descent
    have le : Row314CompSixRank.weight L (n q) ≤
        Row314CompSixRank.weight L (w q) := by
      rw [compSix_weight_eq]
      exact Original54RebookedCell.n_le_w_rank L (2 ^ 167) q _
        ((by positivity : (0 : ℕ) < 2 ^ 77).trans large)
    exact absurd (necessary_size_compSix large family special
      (le.trans_lt descent)) (not_lt_of_ge size)

/-- Necessary size at the BuyerFootprints rank for a caller spent at
most `2^94 * B`: descent from `n` forces `B > 2^790 * n`. -/
theorem necessary_size_buyer {L B q : ℕ} (large : 2 ^ 77 < L)
    (spent : Row314BuyerFootprints.weight L B ≤ 2 ^ 94 * B)
    (descent : Row314BuyerFootprints.weight L (n q) <
      Row314BuyerFootprints.weight L B) :
    2 ^ 790 * n q < B := by
  by_contra size
  push_neg at size
  have obs := Original54RebookedCell.protected_too_dear
    (L := L) (M := 2 ^ 807) (B := B) (q := q)
    (price := Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L))
    large le_rfl (by rwa [buyer_weight_eq] at spent) size
  rw [buyer_weight_eq] at descent
  exact obs.1 descent

/-- No bounded spent caller can use `n` or `w` at the BuyerFootprints
rank.  This is the exact transfer verdict for the uniform donor. -/
theorem no_descent_buyer {L B q : ℕ} (large : 2 ^ 77 < L)
    (spent : Row314BuyerFootprints.weight L B ≤ 2 ^ 94 * B)
    (size : B ≤ 2 ^ 790 * n q) :
    ¬ Row314BuyerFootprints.weight L (n q) <
        Row314BuyerFootprints.weight L B ∧
    ¬ Row314BuyerFootprints.weight L (w q) <
        Row314BuyerFootprints.weight L B := by
  have obs := Original54RebookedCell.protected_too_dear
    (L := L) (M := 2 ^ 807) (B := B) (q := q)
    (price := Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L))
    large le_rfl (by rwa [buyer_weight_eq] at spent) size
  rw [buyer_weight_eq]
  exact obs

#print axioms contact_lower
#print axioms contact_upper
#print axioms necessary_size_compSix
#print axioms no_descent_compSix
#print axioms necessary_size_buyer
#print axioms no_descent_buyer

end CollatzConjecture.Original54CommonRankObstruction
