import Collatz.Community.Ledger.TriplingProfile313SixClosed
import Collatz.Community.Ledger.TriplingHelperDiscountRank

/-! # Row (3;1,3) at the rank that discounts only its three helper rows

`TriplingHelperDiscountRank.rank bl Helper 2731` prices the rows (2;3,5), (3;0,3), (3;1,4) at `n`
and every other number at `2731` times its price at `rank bl`.  Every parent outside those three
rows keeps its whole old `Below` (`six_below_old`, `seven_below_old`), so everything proved at the
Six or Seven rank for such a parent carries over unchanged, the 38-interval included.

With the landed cover `TriplingProfile313SixClosed.cover`:

* `profile_313_six`, `profile_313_seven`: for all odd `u`, `v` with `(2 u) % 9 = 1` and
  `27 u = 1 + 8 v`, `Below` at the discount rank and at the parent `2 u` gives `P u ↔ P v`.
  Every cofactor of the row, no interval premise.
* `seven_collatz`: the Seven interval is landed, so the six rows (2;1,3), (2;1,4), (2;3,5),
  (3;0,3), (3;1,4), (3;2,5), each under `Below` at `sevenDiscount`, give `ReachesOne n` for all
  positive `n`.
* `six_collatz`: the same with five rows, given the interval cover of the Six list.

The cost is on the three helper rows alone: at their parents `B`, a number outside the three rows
is below `B` only when `2731` times its old price is
(`TriplingHelperDiscountRank.helper_parent_other`). -/

namespace CollatzConjecture.TriplingProfile313HelperDiscount
open TriplingLowClockTree (NCover)
open TriplingProfile313Elimination (Q)
open TriplingProfile313TierCover TriplingProfile313TierRanks

/-- The three helper rows (2;3,5), (3;0,3), (3;1,4). -/
abbrev Helper (n : ℕ) : Prop := inU sixHelpers n = true

private theorem q_iff {P : ℕ → Prop} {c : ℕ} : Q P c ↔ (P c ↔ P (9*c-1)) := Iff.rfl

/-- `Below` at the discount rank supplies everything a certificate of the row may use. -/
theorem hyps_of_below {bl : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, Helper c → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    {P : ℕ → Prop} {B : ℕ} (tB : Target B)
    (below : TriplingAgreementBelowWith (TriplingHelperDiscountRank.rank bl Helper K) P B) :
    Hyps sixHelpers K P B := by
  have nu : ¬Helper B := fun h => (ufree B h).2 tB
  have hU : ∀ n, Helper n → TriplingChargedClassRank.Free bl n := fun n h => (ufree n h).1
  have old := TriplingHelperDiscountRank.below_old hK hU nu below
  have rB : TriplingChargedClassRank.rank bl B = B :=
    TriplingChargedClassRank.rank_free (tfree B tB)
  refine ⟨fun c pc ac hu lt => ?_, fun c pc hc lt => ?_, fun c pc ac lt => ?_⟩
  · exact q_iff.mpr (below c pc ac
      (TriplingHelperDiscountRank.helper_below nu hu (by rw [rB]; exact lt)))
  · have ac : c%9=1 := by omega
    exact q_iff.mpr (old c pc ac
      (by rw [TriplingChargedClassRank.rank_free (tfree c hc), rB]; exact lt))
  · refine q_iff.mpr (old c pc ac ?_)
    rw [rB]
    by_cases free : TriplingChargedClassRank.Free bl c
    · rw [TriplingChargedClassRank.rank_free free]; omega
    · rw [TriplingChargedClassRank.rank_charged free]; exact lt

/-- A cover of the row closes every parent of the row under `Below` at the discount rank. -/
theorem target_step {bl : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, Helper c → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    (cover : Covers sixHelpers K 0 1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (tb : Target b)
    (below : TriplingAgreementBelowWith (TriplingHelperDiscountRank.rank bl Helper K) P b) :
    P b ↔ P (9*b-1) := by
  have H := hyps_of_below hK tfree ufree tb below
  obtain ⟨k,e⟩ : ∃ k, b=118+288*(0+1*k) := ⟨b/288,by have t : b%288=118 := tb; omega⟩
  subst e
  exact q_iff.mp (cover P hp k H)

/-- The row leaves the callback of `bl` at the discount rank. -/
theorem collatz_of_cover {bl : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, Helper c → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    {t : NCover} (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1=true)
    (cover : Covers sixHelpers K 0 1)
    (callback : ∀ b, 0<b → b%9=1 → TriplingChargedClassRank.Free bl b → ¬Target b →
      TriplingAgreementBelowWith (TriplingHelperDiscountRank.rank bl Helper K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  refine TriplingHelperDiscountRank.collatz_of ht hK (fun n h => (ufree n h).1)
    (fun b pb ab free below => ?_) n pos
  by_cases tb : Target b
  · exact target_step hK tfree ufree cover hp tb below
  · exact callback b pb ab free tb below

/-- The Six rank with the three helper rows discounted. -/
abbrev sixDiscount : ℕ → ℕ :=
  TriplingHelperDiscountRank.rank TriplingJoint224225Six.marks Helper 2731

/-- The Seven rank with the three helper rows discounted. -/
abbrev sevenDiscount : ℕ → ℕ :=
  TriplingHelperDiscountRank.rank TriplingJoint224225Seven.marks Helper 2731

/-- Outside the three helper rows, `Below` at the Six rank is untouched. -/
theorem six_below_old {P : ℕ → Prop} {B : ℕ} (nu : ¬Helper B)
    (below : TriplingAgreementBelowWith sixDiscount P B) :
    TriplingAgreementBelowWith TriplingJoint224225Six.rank P B :=
  TriplingHelperDiscountRank.below_old (by decide) (fun n h => (six_helper_free n h).1) nu below

/-- Outside the three helper rows, `Below` at the Seven rank is untouched. -/
theorem seven_below_old {P : ℕ → Prop} {B : ℕ} (nu : ¬Helper B)
    (below : TriplingAgreementBelowWith sevenDiscount P B) :
    TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B :=
  TriplingHelperDiscountRank.below_old (by decide)
    (fun n h => (TriplingProfile313SixClosed.seven_helper_free n h).1) nu below

private theorem physical {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (oddU : u % 2 = 1) (oddV : v % 2 = 1) (admit : (2*u) % 9 = 1) (shape : 27*u = 1+8*v)
    (h : (2*u) % 288 = 118 → (P (2*u) ↔ P (9*(2*u)-1))) : P u ↔ P v := by
  have tb : (2*u) % 288 = 118 := by omega
  have h := h tb
  obtain ⟨k,e⟩ : ∃ k, 2*u = 118+288*k := ⟨(2*u)/288, by omega⟩
  have eu : u = 59+144*k := by omega
  have ev : v = 199+486*k := by omega
  rw [e] at h
  rw [eu, ev]
  exact (TriplingProfile313Elimination.target_iff hp k).mp h

/-- The row (3;1,3) at the discounted Six rank, every cofactor. -/
theorem profile_313_six {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (oddU : u % 2 = 1) (oddV : v % 2 = 1) (admit : (2*u) % 9 = 1) (shape : 27*u = 1+8*v)
    (below : TriplingAgreementBelowWith sixDiscount P (2*u)) : P u ↔ P v :=
  physical hp oddU oddV admit shape (fun tb =>
    target_step (by decide) six_target_free six_helper_free
      TriplingProfile313SixClosed.cover hp tb below)

/-- The row (3;1,3) at the discounted Seven rank, every cofactor. -/
theorem profile_313_seven {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (oddU : u % 2 = 1) (oddV : v % 2 = 1) (admit : (2*u) % 9 = 1) (shape : 27*u = 1+8*v)
    (below : TriplingAgreementBelowWith sevenDiscount P (2*u)) : P u ↔ P v :=
  physical hp oddU oddV admit shape (fun tb =>
    target_step (by decide) TriplingProfile313SixClosed.seven_target_free
      TriplingProfile313SixClosed.seven_helper_free TriplingProfile313SixClosed.cover hp tb below)

/-- Seven list, interval proved: six rows remain, each under `Below` at the discounted rank. -/
theorem seven_collatz
    (callback : ∀ b, 0<b → b % 9 = 1 → TriplingJoint224225Seven.Free b → ¬(b % 288 = 118) →
      TriplingAgreementBelowWith sevenDiscount ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ht⟩ := TriplingJoint224225SevenInterval.certified
  exact collatz_of_cover (by decide) TriplingProfile313SixClosed.seven_target_free
    TriplingProfile313SixClosed.seven_helper_free ht TriplingProfile313SixClosed.cover callback n pos

/-- Six list: with its interval cover, five rows remain, each under `Below` at the discounted
rank. -/
theorem six_collatz (interval : TriplingJoint224225Six.Certified)
    (callback : ∀ b, 0<b → b % 9 = 1 → TriplingJoint224225Six.Free b → ¬(b % 288 = 118) →
      TriplingAgreementBelowWith sixDiscount ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ht⟩ := interval
  exact collatz_of_cover (by decide) six_target_free six_helper_free ht
    TriplingProfile313SixClosed.cover callback n pos

#print axioms hyps_of_below
#print axioms six_below_old
#print axioms profile_313_six
#print axioms profile_313_seven
#print axioms seven_collatz
#print axioms six_collatz
end CollatzConjecture.TriplingProfile313HelperDiscount
