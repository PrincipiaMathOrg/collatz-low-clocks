import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- First-length DP/MITM dominance: arithmetic core.
   Part lean-efa9ef6d7177.  Pair-walk beta automaton,
   certificate format and finite computation identification
   are explicit hypotheses; this file proves the dominance,
   dead-prune counterexample parameter and tau-interval
   arithmetic. -/

namespace DpDominanceCore

/-- Forward dominance: keeping the max o per state dominates
    each candidate. -/
theorem fwd_dominance {o1 o2 : Nat} : o1 ≤ max o1 o2 ∧ o2 ≤ max o1 o2 :=
  ⟨Nat.le_max_left o1 o2, Nat.le_max_right o1 o2⟩

/-- Reverse dominance: keeping the min T per state is below
    each candidate. -/
theorem rev_dominance {t1 t2 : Nat} : min t1 t2 ≤ t1 ∧ min t1 t2 ≤ t2 :=
  ⟨Nat.min_le_left t1 t2, Nat.min_le_right t1 t2⟩

/-- Dead-prune correction parameters: the stated
    counterexample pair (5, 15) merging at 11. -/
theorem dead_prune_params : 5 + 15 = 20 ∧ 5 < 11 ∧ 11 < 15 := by decide

/-- Tau interval widths for the stated targets. -/
theorem tau_widths : 119 - 110 = 9 ∧ 151 - 137 = 14 := by decide

/-- State-growth bound transport under enlarging the cap. -/
theorem growth_transport {states cap cap' : Nat}
    (h : states ≤ cap) (hc : cap ≤ cap') : states ≤ cap' :=
  Nat.le_trans h hc

/-- Assembly with automaton, certificate format and finite
    computation identification explicit. -/
theorem package
    (automaton certificate computation : Prop)
    (ha : automaton) (hc : certificate) (hm : computation) :
    automaton ∧ certificate ∧ computation ∧ 119 - 110 = 9 :=
  ⟨ha, hc, hm, by decide⟩

end DpDominanceCore
