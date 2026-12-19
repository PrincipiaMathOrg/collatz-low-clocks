import Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass

/-! # The ternary-filtered owner support is contained in the owner-return support

`SStarAvoidOwnerReturns c` and `SStarAvoidTernaryReturns c` have the same shape: `c` is the parent of an
ORIGINAL paper request occurrence (`TriplingMersenneSupport.paperRequests`) whose actual source is `live`
and `Keep`, avoids the offset family `1079428281107955455 + 2^60*j`, and avoids a listed set of
`SparseOwnerReturns.source` values. The ternary predicate is exactly the owner-return predicate with that
last exclusion set enlarged from `Covered` alone to
`Covered ∪ {m | m % 59049 ∈ {5238, 13769, 33452, 44604}}`.

So the ternary-filtered support is CONTAINED in the owner-return support, and the two differ exactly where
a listed ternary phase is not `Covered`. This file proves the inclusion half. It is deliberately not the
module `OneFamilyTernaryOwnerStrict` the task allocated: the strictness half of `cofinal_strict` requires
`live` of an astronomically large `SparseOwnerReturns.source`, which is a finite test on a number that
depends on the arbitrary bound `L`, so no single numeral witnesses it. See the findings note recorded with
this part for the exact obstruction.
-/

namespace CollatzConjecture.OneFamilyTernaryOwnerSupport

/-- **Support inclusion.** Every parent admitted by the ternary-filtered source filter is admitted by the
earlier owner-return filter. The ternary predicate asks for strictly more exclusions on the SAME original
occurrence, and nothing else in the two predicates differs. -/
theorem support_inclusion (c : ℕ)
    (h : OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns c) :
    OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c := by
  obtain ⟨q, mem, t, stride, eqn, prof, lv, keep, offset, avoid⟩ := h
  refine ⟨q, mem, t, stride, eqn, prof, lv, keep, offset, ?_⟩
  rintro ⟨m, covered, heq⟩
  exact avoid ⟨m, Or.inl covered, heq⟩

#print axioms support_inclusion

end CollatzConjecture.OneFamilyTernaryOwnerSupport
