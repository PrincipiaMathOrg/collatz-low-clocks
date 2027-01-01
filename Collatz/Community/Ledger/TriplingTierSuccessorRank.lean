import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # A one-row tier successor of any charged-class rank

For a class list `bl` with an accepted 38-interval cover and a decidable target row `T` of
`bl`-free numbers, put

  `rank bl T K n = K n` on `T`, `n` on the other free numbers, `K (152 n)` on the charged ones.

* `below_charged`, `charged_closed`: every parent charged at `bl` keeps its whole old `Below`
  and closes by the old interval, so every profile closed at `rank bl` stays closed.
* `free_helper`, `own_helper`, `cheap_helper`: at a target parent `B` the new `Below` contains
  every free helper outside `T` below `K B`, every target helper below `B`, and every number
  below `B / 152`.
* `charged_helper_iff`: a helper charged at `bl` is below a target parent `B` exactly when
  `152 c < B`.  A relative cover of the row `T` therefore composes at this successor exactly when
  its helper rows above `B / 152` are free at `bl`.
* `agreement_of`, `collatz_of`: with the accepted cover, the comparisons at the target parents and
  at the other free parents, each under `Below` at `rank bl T K`, give every comparison and
  `ReachesOne n` for all positive `n`.

No certificate and no row comparison is proved here. -/

namespace CollatzConjecture.TriplingTierSuccessorRank
open TriplingLowClockTree (NCover)

/-- The target row costs `K n`, the other free numbers `n`, the charged numbers `K (152 n)`. -/
def rank (bl : List (ℕ × ℕ)) (T : ℕ → Prop) [DecidablePred T] (K n : ℕ) : ℕ :=
  if T n then K*n else if TriplingChargedClassRank.Free bl n then n else K*(152*n)

section
variable {bl : List (ℕ × ℕ)} {T : ℕ → Prop} [DecidablePred T] {K : ℕ}

theorem rank_target {n : ℕ} (h : T n) : rank bl T K n = K*n := by
  unfold rank; rw [if_pos h]

theorem rank_free {n : ℕ} (nt : ¬T n) (free : TriplingChargedClassRank.Free bl n) :
    rank bl T K n = n := by
  unfold rank; rw [if_neg nt, if_pos free]

theorem rank_charged {n : ℕ} (nt : ¬T n) (charged : ¬TriplingChargedClassRank.Free bl n) :
    rank bl T K n = K*(152*n) := by
  unfold rank; rw [if_neg nt, if_neg charged]

/-- The new rank is at most `K` times the old one. -/
theorem rank_le (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n) (n : ℕ) :
    rank bl T K n ≤ K * TriplingChargedClassRank.rank bl n := by
  by_cases t : T n
  · rw [rank_target t, TriplingChargedClassRank.rank_free (hT n t)]
  · by_cases free : TriplingChargedClassRank.Free bl n
    · rw [rank_free t free, TriplingChargedClassRank.rank_free free]
      exact Nat.le_mul_of_pos_left n hK
    · rw [rank_charged t free, TriplingChargedClassRank.rank_charged free]

/-- A parent charged at `bl` keeps every helper of the old rank. -/
theorem below_charged (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} {B : ℕ} (charged : ¬TriplingChargedClassRank.Free bl B)
    (below : TriplingAgreementBelowWith (rank bl T K) P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P B := by
  have nt : ¬T B := fun t => charged (hT B t)
  intro c pc ac lt
  apply below c pc ac
  calc rank bl T K c ≤ K * TriplingChargedClassRank.rank bl c := rank_le hK hT c
    _ < K * TriplingChargedClassRank.rank bl B := Nat.mul_lt_mul_of_pos_left lt hK
    _ = rank bl T K B := by
        rw [rank_charged nt charged, TriplingChargedClassRank.rank_charged charged]

/-- Every profile closed at `rank bl` stays closed at the successor, with `Below` at the same
parent and the same accepted cover. -/
theorem charged_closed {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B)
    (charged : ¬TriplingChargedClassRank.Free bl B)
    (below : TriplingAgreementBelowWith (rank bl T K) P B) : P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).ge
    (fun _ pn fee => TriplingChargedClassRank.interval_of ht hp
      (TriplingChargedClassRank.prices bl) (below_charged hK hT charged below) pn fee)

/-- A free helper outside the target row is below a target parent up to the factor `K`. -/
theorem free_helper {B c : ℕ} (tB : T B) (nt : ¬T c)
    (free : TriplingChargedClassRank.Free bl c) (lt : c < K*B) :
    rank bl T K c < rank bl T K B := by
  rw [rank_free nt free, rank_target tB]; exact lt

/-- A target helper is below a target parent exactly as numbers. -/
theorem own_helper (hK : 0 < K) {B c : ℕ} (tB : T B) (tc : T c) (lt : c < B) :
    rank bl T K c < rank bl T K B := by
  rw [rank_target tc, rank_target tB]; exact Nat.mul_lt_mul_of_pos_left lt hK

/-- Every number below `B / 152` is below a target parent `B`, whatever its class. -/
theorem cheap_helper (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    {B c : ℕ} (tB : T B) (lt : 152*c < B) : rank bl T K c < rank bl T K B := by
  rw [rank_target tB]
  have step : K * TriplingChargedClassRank.rank bl c < K*B := by
    apply Nat.mul_lt_mul_of_pos_left _ hK
    by_cases free : TriplingChargedClassRank.Free bl c
    · rw [TriplingChargedClassRank.rank_free free]; omega
    · rw [TriplingChargedClassRank.rank_charged free]; exact lt
  exact (rank_le hK hT c).trans_lt step

/-- A helper charged at `bl` is below a target parent exactly when `152 c < B`: the factor
`K` buys nothing at the classes that were closed by charging. -/
theorem charged_helper_iff (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    {B c : ℕ} (tB : T B) (charged : ¬TriplingChargedClassRank.Free bl c) :
    rank bl T K c < rank bl T K B ↔ 152*c < B := by
  have nt : ¬T c := fun t => charged (hT c t)
  rw [rank_charged nt charged, rank_target tB]
  exact Nat.mul_lt_mul_left hK

/-- With the accepted cover of `bl`: the comparisons at the target parents and at the other
free parents, each under `Below` at the successor rank, give every comparison. -/
theorem agreement_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (target : ∀ b, 0 < b → b%9 = 1 → T b →
      TriplingAgreementBelowWith (rank bl T K) P b → (P b ↔ P (9*b-1)))
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b → ¬T b →
      TriplingAgreementBelowWith (rank bl T K) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0 < b) (adm : b%9 = 1) : P b ↔ P (9*b-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V := rank bl T K) ?_ pos adm
  intro c pc ac below
  by_cases tc : T c
  · exact target c pc ac tc below
  · by_cases free : TriplingChargedClassRank.Free bl c
    · exact callback c pc ac free tc below
    · exact charged_closed ht hK hT hp pc free below

/-- With the accepted cover of `bl`, the whole conjecture from the target row and the other
free rows at the successor rank. -/
theorem collatz_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hT : ∀ n, T n → TriplingChargedClassRank.Free bl n)
    (target : ∀ b, 0 < b → b%9 = 1 → T b →
      TriplingAgreementBelowWith (rank bl T K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b → ¬T b →
      TriplingAgreementBelowWith (rank bl T K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement_of ht hK hT hp target callback hb hb9) n pos

end

#print axioms below_charged
#print axioms charged_closed
#print axioms charged_helper_iff
#print axioms agreement_of
#print axioms collatz_of
end CollatzConjecture.TriplingTierSuccessorRank
