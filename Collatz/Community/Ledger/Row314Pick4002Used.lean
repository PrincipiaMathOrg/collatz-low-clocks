import Collatz.Community.Ledger.Row314Pick4002
import Collatz.Community.Ledger.Row314CostedPointed

/-!
# Used/terminal certificate for pick 4002

Part `lean-cbaf4ddfcc50`, asked for by svenullrich, completing the two
items handed back in `n-db418453c6`: the membership
`Row314CompFiveGraph.Used 87 74 16395922` and the terminal-32023 claim.

Exact trace (replayed from the landed packet/header data): node 87 has
claim form `15922 + 124416u`, fee `5435931856`, clock 9, no deps, and
13 primitive edges.  Its first edge is the primitive gate with form
`28306 + 221184u` (13 clocks, not backwards), whose value at `u = 74`
is `28306 + 221184 * 74 = 16395922`.  The `decide +kernel` step below
checks exactly that primitive occurrence in the landed book; the
`Terminal.primitive` constructor then gives `Used`.

For the terminal claim, `32023 / 8 = 4002` and
`parent 32023 = 82 + 288 * 32023 = 9222706`, so
`Row314Pick4002.pick_4002_spec` and `used_le` supply the pick and the
fee cap.

Scope: this is the selected-terminal link for LowDonors 9222706 only.
It does not discharge either remaining callback, and Collatz is not
proved.
-/

namespace CollatzConjecture.Row314Pick4002Used

open ThreeHeightSixGateCertificates (value)

/-- The explicit primitive derivation through book 87 at parameter 74:
first edge form `28306 + 221184u`, value `16395922` at `u = 74`. -/
theorem used_87_74 : Row314CompFiveGraph.Used 87 74 16395922 := by
  obtain ⟨n, hit⟩ := Row314CompFiveGraph.book.present 87 (by norm_num)
  have h : ∃ e ∈ ((Row314CompFiveGraph.book.get 87).getD
        (⟨⟨⟨0, 0⟩, 0⟩, 0, [], []⟩ :
          Row314EnvelopeFootprintBatch.Node)).edges,
      e.prior = none ∧ value e.gate.form 74 = 16395922 := by
    decide +kernel
  rw [hit] at h
  simp only [Option.getD_some] at h
  obtain ⟨e, mem, bare, val⟩ := h
  rw [← val]
  exact Row314AffineTerminals.Terminal.primitive hit mem bare

/-- The terminal-32023 statement: `32023 / 8 = 4002`,
`parent 32023 = 9222706`. -/
theorem terminal_32023 :
    Row314CostedPointed.terminal 32023 16395922 := by
  obtain ⟨z, hz, hi, hf, hp, _⟩ := Row314Pick4002.pick_4002_spec
  refine ⟨z, ?_, ?_, ?_⟩
  · show Row314CompFiveLocate.pick (32023 / 8) = some z
    rw [show 32023 / 8 = 4002 from rfl]
    exact hz
  · rw [hi, hp]
    exact used_87_74
  · rw [hf]
    show 16395922 ≤ 5435931856 * Row314CommonRank.parent 32023
    unfold Row314CommonRank.parent
    norm_num

#print axioms used_87_74
#print axioms terminal_32023

end CollatzConjecture.Row314Pick4002Used
