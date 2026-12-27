import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Tiered helper discounts: a successor rank for acyclic row eliminations

For a class list `bl` with an accepted 38-interval cover, a level function `lvl : ℕ → ℕ` with
values at most `L`, and a factor `K`, put

  `rank bl lvl K n = K ^ (lvl n) * TriplingChargedClassRank.rank bl n`.

Rows eliminated later sit on higher levels; the numbers charged at `bl` and every row that is not
a helper sit on the top level `L`.

* `below_old`, `interval_old`, `charged_closed`: a parent on the top level keeps its whole `Below`
  of `rank bl`, hence the old 38-interval, and every profile closed at `rank bl` stays closed.
* `lower_helper`: a parent `B` has every number `c` of a strictly lower level whose old price is
  below `K` times the old price of `B`.  This is what a relative cover with helpers above the
  parent needs: its helper rows must lie on lower levels and its gates below `K B`.
* `same_helper`: numbers of the same level compare as at the old rank.
* `higher_helper_iff`: a number `c` of a higher level is below `B` exactly when
  `K ^ (lvl c - lvl B)` times its old price is below the old price of `B`.  This is the cost, and
  it falls on the lower levels only.
* `agreement_of`, `collatz_of`: with the accepted cover, the comparisons at the free parents, each
  under `Below` at the new rank, give every comparison and `ReachesOne n` for all positive `n`.

`TriplingHelperDiscountRank` is the case of two levels.  No certificate and no row comparison is
proved here. -/

namespace CollatzConjecture.TriplingHelperTierRank
open TriplingLowClockTree (NCover)

/-- A number of level `l` costs `K ^ l` times its old price. -/
def rank (bl : List (ℕ × ℕ)) (lvl : ℕ → ℕ) (K n : ℕ) : ℕ :=
  K ^ (lvl n) * TriplingChargedClassRank.rank bl n

section
variable {bl : List (ℕ × ℕ)} {lvl : ℕ → ℕ} {K L : ℕ}

private theorem rank_eq (n : ℕ) :
    rank bl lvl K n = K ^ (lvl n) * TriplingChargedClassRank.rank bl n := rfl

/-- The new rank is at most `K ^ L` times the old one. -/
theorem rank_le (hK : 0 < K) (top : ∀ n, lvl n ≤ L) (n : ℕ) :
    rank bl lvl K n ≤ K ^ L * TriplingChargedClassRank.rank bl n := by
  rw [rank_eq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (top n))

/-- A parent on the top level keeps every helper of the old rank. -/
theorem below_old (hK : 0 < K) (top : ∀ n, lvl n ≤ L)
    {P : ℕ → Prop} {B : ℕ} (hB : lvl B = L)
    (below : TriplingAgreementBelowWith (rank bl lvl K) P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P B := by
  intro c pc ac lt
  apply below c pc ac
  calc rank bl lvl K c ≤ K ^ L * TriplingChargedClassRank.rank bl c := rank_le hK top c
    _ < K ^ L * TriplingChargedClassRank.rank bl B :=
        Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos hK)
    _ = rank bl lvl K B := by rw [rank_eq, hB]

/-- A number of a strictly lower level is below `B` as soon as its old price is below `K` times
the old price of `B`. -/
theorem lower_helper (hK : 0 < K) {B c : ℕ} (lower : lvl c < lvl B)
    (price : TriplingChargedClassRank.rank bl c < K * TriplingChargedClassRank.rank bl B) :
    rank bl lvl K c < rank bl lvl K B := by
  rw [rank_eq, rank_eq]
  calc K ^ (lvl c) * TriplingChargedClassRank.rank bl c
      < K ^ (lvl c) * (K * TriplingChargedClassRank.rank bl B) :=
        Nat.mul_lt_mul_of_pos_left price (Nat.pow_pos hK)
    _ = K ^ (lvl c + 1) * TriplingChargedClassRank.rank bl B := by rw [pow_succ, Nat.mul_assoc]
    _ ≤ K ^ (lvl B) * TriplingChargedClassRank.rank bl B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK lower)

/-- Numbers of the same level compare as at the old rank. -/
theorem same_helper (hK : 0 < K) {B c : ℕ} (same : lvl c = lvl B)
    (price : TriplingChargedClassRank.rank bl c < TriplingChargedClassRank.rank bl B) :
    rank bl lvl K c < rank bl lvl K B := by
  rw [rank_eq, rank_eq, same]
  exact Nat.mul_lt_mul_of_pos_left price (Nat.pow_pos hK)

/-- A number of a higher level is below `B` exactly when `K ^ (lvl c - lvl B)` times its old
price is below the old price of `B`. -/
theorem higher_helper_iff (hK : 0 < K) {B c : ℕ} (higher : lvl B ≤ lvl c) :
    rank bl lvl K c < rank bl lvl K B ↔
      K ^ (lvl c - lvl B) * TriplingChargedClassRank.rank bl c
        < TriplingChargedClassRank.rank bl B := by
  rw [rank_eq, rank_eq]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le higher
  rw [hd, Nat.add_sub_cancel_left, pow_add, Nat.mul_assoc]
  exact Nat.mul_lt_mul_left (Nat.pow_pos hK)

/-- The old 38-interval at every parent on the top level. -/
theorem interval_old {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (top : ∀ n, lvl n ≤ L)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ} (hB : lvl B = L)
    (below : TriplingAgreementBelowWith (rank bl lvl K) P B)
    (pos : 0 < n) (fee : 38*n < TriplingChargedClassRank.rank bl B) : P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of ht hp (TriplingChargedClassRank.prices bl)
    (below_old hK top hB below) pos fee

/-- Every profile closed at `rank bl` stays closed, with `Below` at the same parent. -/
theorem charged_closed {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (top : ∀ n, lvl n ≤ L)
    (heavy : ∀ n, ¬TriplingChargedClassRank.Free bl n → lvl n = L)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B)
    (charged : ¬TriplingChargedClassRank.Free bl B)
    (below : TriplingAgreementBelowWith (rank bl lvl K) P B) : P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).ge
    (fun _ pn fee => interval_old ht hK top hp (heavy B charged) below pn fee)

/-- With the accepted cover of `bl`, the comparisons at the free parents under `Below` at the
tiered rank give every comparison. -/
theorem agreement_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (top : ∀ n, lvl n ≤ L)
    (heavy : ∀ n, ¬TriplingChargedClassRank.Free bl n → lvl n = L)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b →
      TriplingAgreementBelowWith (rank bl lvl K) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0 < b) (adm : b%9 = 1) : P b ↔ P (9*b-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V := rank bl lvl K) ?_ pos adm
  intro c pc ac below
  by_cases free : TriplingChargedClassRank.Free bl c
  · exact callback c pc ac free below
  · exact charged_closed ht hK top heavy hp pc free below

/-- With the accepted cover of `bl`, the whole conjecture from the free parents at the tiered
rank. -/
theorem collatz_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (top : ∀ n, lvl n ≤ L)
    (heavy : ∀ n, ¬TriplingChargedClassRank.Free bl n → lvl n = L)
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b →
      TriplingAgreementBelowWith (rank bl lvl K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement_of ht hK top heavy hp callback hb hb9) n pos

end

#print axioms below_old
#print axioms lower_helper
#print axioms higher_helper_iff
#print axioms charged_closed
#print axioms agreement_of
#print axioms collatz_of
end CollatzConjecture.TriplingHelperTierRank
