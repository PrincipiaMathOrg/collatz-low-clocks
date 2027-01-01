import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- 1024 uniformly priced Source deletions: arithmetic core.
   Part lean-1277cfae43a2.  The 1024-row verifier, funded
   endpoints, marked support and rank bridge identification
   are explicit hypotheses; this file proves the case/clock
   arithmetic. -/

namespace SourceDeletions1024Core

/-- Exact case parameters. -/
theorem params : 1024 = 2 ^ 10 ∧ 10433 - 10364 = 69 ∧
    10364 < 10433 := by decide

/-- Every case index r < 1024 splits by parity. -/
theorem case_parity (r : Nat) : r % 2 = 0 ∨ r % 2 = 1 := by omega

/-- Clock bound transport: endpoints within 10433 clocks
    are within any larger clock cap. -/
theorem clock_transport {clocks cap : Nat}
    (h : clocks ≤ 10433) (hc : 10433 ≤ cap) : clocks ≤ cap :=
  Nat.le_trans h hc

/-- Two affordable endpoints: if both endpoint prices are
    at most the budget, their sum is at most twice it. -/
theorem two_endpoints {p1 p2 budget : Nat}
    (h1 : p1 ≤ budget) (h2 : p2 ≤ budget) :
    p1 + p2 ≤ 2 * budget := by omega

/-- Deletion count: 1024 disjoint cases delete at least
    1024 comparisons countwise. -/
theorem deletion_count {perCase total : Nat}
    (h : total = 1024 * perCase) (hp : 1 ≤ perCase) :
    1024 ≤ total := by
  rw [h]; exact Nat.le_mul_of_pos_right 1024 hp

/-- Assembly with verifier, endpoints, marked support and
    rank bridge explicit. -/
theorem package
    (verifier endpoints marked bridge : Prop)
    (hv : verifier) (he : endpoints) (hm : marked) (hb : bridge) :
    verifier ∧ endpoints ∧ marked ∧ bridge ∧ 1024 = 2 ^ 10 :=
  ⟨hv, he, hm, hb, by decide⟩

end SourceDeletions1024Core
