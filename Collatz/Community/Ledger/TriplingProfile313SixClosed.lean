import Collatz.Community.Ledger.TriplingProfile313SixCover00
import Collatz.Community.Ledger.TriplingProfile313SixCover01
import Collatz.Community.Ledger.TriplingProfile313SixCover02
import Collatz.Community.Ledger.TriplingProfile313SixCover03
import Collatz.Community.Ledger.TriplingProfile313SixCover04
import Collatz.Community.Ledger.TriplingProfile313SixCover05
import Collatz.Community.Ledger.TriplingProfile313SixCover06
import Collatz.Community.Ledger.TriplingProfile313SixCover07
import Collatz.Community.Ledger.TriplingProfile313SixCover08
import Collatz.Community.Ledger.TriplingProfile313SixCover09
import Collatz.Community.Ledger.TriplingProfile313SixCover10
import Collatz.Community.Ledger.TriplingProfile313SixCover11
import Collatz.Community.Ledger.TriplingProfile313SixCover12
import Collatz.Community.Ledger.TriplingProfile313TierRanks
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

/-! # The row (3;1,3) is closed at the tier successor of the Six rank

`cover`: the 23 checked pieces of the data files `TriplingProfile313SixCover00` to `TriplingProfile313SixCover12`
tile the row `118 + 288 k`: 7589 progressions, 1153969 letters, moduli dividing 2^18 * 3^12.
Every gate is at a parent of (2;3,5), (3;0,3) or (3;1,4) below `2731 B`, at a parent of the row
below `B`, or at an admitted parent below `B / 152`.

`profile_313`: for all odd `u`, `v` with `(2 u) % 9 = 1` and `27 u = 1 + 8 v`, `Below` at
`sixRank 2731` and at the parent `2 u` gives `P u ↔ P v`.  No interval premise and no other
hypothesis: every cofactor of the row.  `sixRank 2731 n` is `2731 n` on `118 mod 288`, `n` on the
other numbers free at the Six list, `2731 * 152 n` on the charged ones, so every profile closed at
the Six rank stays closed (`TriplingTierSuccessorRank.charged_closed`).

`collatz`: with the interval cover of the Six list (`TriplingJoint224225Six.Certified`, an explicit
premise here), the comparisons at the free parents outside the row, under `Below` at
`sixRank 2731`, give `ReachesOne n` for all positive `n`.  Those parents are the rows (2;1,3),
(2;1,4), (2;3,5), (3;0,3), (3;1,4).  Their `Below` is at the successor rank: a helper of the row
(3;1,3) is available to them only when `2731 c < B`.

`seven_collatz`: the same at the Seven list `M9 ++ [(288,244),(288,28)]`, whose interval cover is
landed (`TriplingJoint224225SevenInterval.certified`), so there is no interval premise: the six
rows (2;1,3), (2;1,4), (2;3,5), (3;0,3), (3;1,4), (3;2,5) at `sevenRank 2731` give `ReachesOne n`
for all positive `n`.  The cover never needs (3;2,5) above `B / 152`, so it serves both lists.

Cover found with the relative search of findings n-7da4bddf7e (@mali, after @saahilpatel),
restricted to helper rows that are free at the Six list. -/

namespace CollatzConjecture.TriplingProfile313SixClosed
open TriplingProfile313TierCover TriplingProfile313TierRanks
set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem n0 : Covers sixHelpers 2731 52 96 :=
  covers_two TriplingProfile313SixCover09.piece1 TriplingProfile313SixCover04.piece0
private theorem n1 : Covers sixHelpers 2731 84 96 :=
  covers_two TriplingProfile313SixCover07.piece0 TriplingProfile313SixCover08.piece0
private theorem n2 : Covers sixHelpers 2731 20 32 :=
  covers_three TriplingProfile313SixCover09.piece0 n0 n1
private theorem n3 : Covers sixHelpers 2731 4 16 :=
  covers_two TriplingProfile313SixCover02.piece0 n2
private theorem n4 : Covers sixHelpers 2731 4 8 :=
  covers_two n3 TriplingProfile313SixCover06.piece0
private theorem n5 : Covers sixHelpers 2731 0 4 :=
  covers_two TriplingProfile313SixCover00.piece0 n4
private theorem n6 : Covers sixHelpers 2731 2 4 :=
  covers_two TriplingProfile313SixCover11.piece0 TriplingProfile313SixCover06.piece1
private theorem n7 : Covers sixHelpers 2731 0 2 :=
  covers_two n5 n6
private theorem n8 : Covers sixHelpers 2731 13 32 :=
  covers_three TriplingProfile313SixCover05.piece0 TriplingProfile313SixCover10.piece1 TriplingProfile313SixCover11.piece1
private theorem n9 : Covers sixHelpers 2731 13 16 :=
  covers_two n8 TriplingProfile313SixCover05.piece1
private theorem n10 : Covers sixHelpers 2731 5 8 :=
  covers_two TriplingProfile313SixCover10.piece0 n9
private theorem n11 : Covers sixHelpers 2731 1 4 :=
  covers_two TriplingProfile313SixCover00.piece1 n10
private theorem n12 : Covers sixHelpers 2731 11 32 :=
  covers_three TriplingProfile313SixCover04.piece1 TriplingProfile313SixCover07.piece1 TriplingProfile313SixCover03.piece0
private theorem n13 : Covers sixHelpers 2731 11 16 :=
  covers_two n12 TriplingProfile313SixCover11.piece2
private theorem n14 : Covers sixHelpers 2731 3 8 :=
  covers_two TriplingProfile313SixCover08.piece1 n13
private theorem n15 : Covers sixHelpers 2731 7 8 :=
  covers_two TriplingProfile313SixCover01.piece0 TriplingProfile313SixCover12.piece0
private theorem n16 : Covers sixHelpers 2731 3 4 :=
  covers_two n14 n15
private theorem n17 : Covers sixHelpers 2731 1 2 :=
  covers_two n11 n16
private theorem n18 : Covers sixHelpers 2731 0 1 :=
  covers_two n7 n17

/-- The whole row is covered. -/
theorem cover : Covers sixHelpers 2731 0 1 := n18

/-- Every parent of the row, under `Below` at the successor rank. -/
theorem target {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (tb : b % 288 = 118)
    (below : TriplingAgreementBelowWith (sixRank 2731) P b) : P b ↔ P (9*b-1) :=
  six_target (by decide) cover hp tb below

/-- The row (3;1,3) in physical coordinates, every cofactor. -/
theorem profile_313 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (oddU : u % 2 = 1) (oddV : v % 2 = 1) (admit : (2*u) % 9 = 1) (shape : 27*u = 1+8*v)
    (below : TriplingAgreementBelowWith (sixRank 2731) P (2*u)) : P u ↔ P v := by
  have tb : (2*u) % 288 = 118 := by omega
  have h := target hp tb below
  obtain ⟨k,e⟩ : ∃ k, 2*u = 118+288*k := ⟨(2*u)/288, by omega⟩
  have eu : u = 59+144*k := by omega
  have ev : v = 199+486*k := by omega
  rw [e] at h
  rw [eu, ev]
  exact (TriplingProfile313Elimination.target_iff hp k).mp h

/-- With the interval cover of the Six list, five rows remain, each at the successor rank. -/
theorem collatz (interval : TriplingJoint224225Six.Certified)
    (callback : ∀ b, 0<b → b % 9 = 1 → TriplingJoint224225Six.Free b → ¬(b % 288 = 118) →
      TriplingAgreementBelowWith (sixRank 2731) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  six_collatz (by decide) interval cover callback n pos

/-- The successor of the Seven rank at the row (3;1,3). -/
abbrev sevenRank (K : ℕ) : ℕ → ℕ :=
  TriplingTierSuccessorRank.rank TriplingJoint224225Seven.marks Target K

theorem seven_target_free (n : ℕ) (h : Target n) :
    TriplingChargedClassRank.Free TriplingJoint224225Seven.marks n :=
  (TriplingJoint224225Six.free_parts.mp (six_target_free n h)).1

theorem seven_helper_free (c : ℕ) (h : inU sixHelpers c=true) :
    TriplingChargedClassRank.Free TriplingJoint224225Seven.marks c ∧ ¬Target c :=
  ⟨(TriplingJoint224225Six.free_parts.mp (six_helper_free c h).1).1, (six_helper_free c h).2⟩

/-- Every parent of the row, under `Below` at the successor of the Seven rank. -/
theorem seven_target {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (tb : b % 288 = 118) (below : TriplingAgreementBelowWith (sevenRank 2731) P b) :
    P b ↔ P (9*b-1) :=
  target_step (by decide) seven_target_free seven_helper_free cover hp tb below

/-- Seven list, interval proved: six rows remain, each at the successor rank. -/
theorem seven_collatz
    (callback : ∀ b, 0<b → b % 9 = 1 → TriplingJoint224225Seven.Free b → ¬(b % 288 = 118) →
      TriplingAgreementBelowWith (sevenRank 2731) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ht⟩ := TriplingJoint224225SevenInterval.certified
  exact collatz_of_cover (by decide) seven_target_free seven_helper_free ht cover callback n pos

#print axioms cover
#print axioms profile_313
#print axioms collatz
#print axioms seven_target
#print axioms seven_collatz
end CollatzConjecture.TriplingProfile313SixClosed
