import Collatz.Community.Ledger.SRayOneGate
import Collatz.Community.Ledger.OneFamilyReduction

/-! # S ray: the one-gate reduction as a smaller-parent step

On the class `t ≡ 796 (mod 2187)`, with `B = (2^(37+162t) - 2)/27`, the (2;1,4) comparison at `B`
follows from the (2;1,4) comparisons at the parents `10 + 144 k < B` alone.

* The gate parent `c = (2^(37+162t+11) - 17110)/59049` is itself a (2;1,4) parent below `B`
  (`SRayOneGate.sray_facts`: `c % 144 = 10`, `c < B`).
* The labels `P x ↔ P 1` for `0 < x`, `1769481 x < B` that `SRayOneGate.one_gate` needs come from
  `OneFamilyReduction.invariant_below_of_profile214` at `N = B / 1769481`. That needs comparisons only
  at parents below `196609 N ≤ B`, since `196609 < 1769481`.

This is the shape a strong induction on the (2;1,4) parent needs. It settles the step only on this
class; the comparison at the other parents stays open.
-/

namespace CollatzConjecture.SRayOneGateRank

open CollatzConjecture

/-- On `t ≡ 796 (mod 2187)`, the (2;1,4) comparisons at all parents below `B` give the comparison
at `B = (2^(37+162t) - 2)/27`. -/
theorem one_gate_below (t : ℕ) (ht : t % 2187 = 796) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hq : ∀ k, 10 + 144 * k < (2 ^ (37 + 162 * t) - 2) / 27 →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1))) :
    P ((2 ^ (37 + 162 * t) - 2) / 27) ↔ P (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) := by
  obtain ⟨-, -, -, hc144, hcB, -⟩ := SRayOneGate.sray_facts t ht
  set B := (2 ^ (37 + 162 * t) - 2) / 27 with hBdef
  set c := (2 ^ (37 + 162 * t + 11) - 17110) / 59049 with hcdef
  apply SRayOneGate.one_gate t ht hp
  · intro x hx hxB
    apply OneFamilyReduction.invariant_below_of_profile214 hp (B / 1769481) _ x hx (by omega)
    intro k hk
    exact hq k (by omega)
  · show P c ↔ P (9 * c - 1)
    obtain ⟨k, hk⟩ : ∃ k, c = 10 + 144 * k := ⟨c / 144, by omega⟩
    rw [hk]
    exact hq k (by omega)

/-- With `P = ReachesOne`: on the class, Collatz at the (2;1,4) parents below `B` gives the
comparison at `B`. -/
theorem reachesOne_gate_below (t : ℕ) (ht : t % 2187 = 796)
    (hq : ∀ k, 10 + 144 * k < (2 ^ (37 + 162 * t) - 2) / 27 →
      (ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1))) :
    ReachesOne ((2 ^ (37 + 162 * t) - 2) / 27) ↔
      ReachesOne (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact one_gate_below t ht hp hq

#print axioms one_gate_below
#print axioms reachesOne_gate_below

end CollatzConjecture.SRayOneGateRank
