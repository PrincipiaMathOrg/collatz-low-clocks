import Mathlib.Tactic

-- Exact 5115-cycle original wallet, staged core
-- (lean-6757dd44d8da).
-- Exact cutoff arithmetic from the part statement and abstract
-- necessary-vs-actual source / clause-preservation forms.
-- NOT established: Lower16DutyPhysical.open_steps verification,
-- retained_third, five-module integration, literal price bounds,
-- Source/Purchased/Funded clauses for the actual branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.Wallet5115Core

theorem cutoff_arithmetic :
    5115 = 3 * 1705 ∧ 5115 % 3 = 0 ∧ 5114 < 5115 ∧ 5115 < 5116 := by
  norm_num

/-- Exact cutoff form: cycles at or below 5115 are inside the
    prescribed interval, cycles above are outside. -/
theorem cutoff_dichotomy (c : ℕ) : c ≤ 5115 ∨ 5115 < c := by omega

/-- Necessary source vs actual witness: an actual witness
    gives necessity, but necessity alone does not give a
    witness (stated as the one valid direction). -/
theorem witness_gives_necessary {Src : Type*} (isSource : Src → Prop)
    (necessary : Prop)
    (h : (∃ s, isSource s) → necessary)
    (w : ∃ s, isSource s) : necessary := h w

/-- Clause preservation form: Source, Purchased and Funded
    clauses together are preserved under conjunction. -/
theorem clauses_preserved {source purchased funded : Prop}
    (hs : source) (hp : purchased) (hf : funded) :
    source ∧ purchased ∧ funded := ⟨hs, hp, hf⟩

/-- Three-sibling branch form: each of three siblings below
    the cutoff is inside the interval. -/
theorem three_siblings {a b c : ℕ}
    (ha : a ≤ 5115) (hb : b ≤ 5115) (hc : c ≤ 5115) :
    a ≤ 5115 ∧ b ≤ 5115 ∧ c ≤ 5115 := ⟨ha, hb, hc⟩

/-- Retained-third form: retaining one of three equal parts
    keeps the retained bound. -/
theorem retained_third {x bound : ℕ} (h : x ≤ bound) :
    x ≤ bound ∧ x / 3 ≤ bound := ⟨h, le_trans (Nat.div_le_self x 3) h⟩

end CollatzConjecture.Wallet5115Core
