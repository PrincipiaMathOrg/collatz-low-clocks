import Collatz.Community.Ledger.BOfJointPrune

/-!
# BOf bounded dichotomy (PREP, do not submit until BOfJointPrune lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Case-split form: a canonical word (strictly increasing channels, every
entry `≥ 2`) at any threshold `q ≥ 2` either uses a channel `> q`, or
is fully bounded: `length < q`, `length + 1 ≤ q`, and
`BOf pos ≤ M(q) = 3^q - 2^(q+1) < 3^q`. Abstract bounds only;
`m(B_k) = 7` all-k NOT claimed (refuted k=61,64), no
Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfDichotomy

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfBoundedPackage
open CollatzConjecture.BOfJointPrune

/-- Dichotomy: channel above `q`, or the full bounded package. -/
theorem exists_gt_or_bounded (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x) :
    (∃ x ∈ pos, q < x) ∨
      (pos.length < q ∧ pos.length + 1 ≤ q ∧
        BOf pos ≤ (3 : ℤ) ^ q - 2 ^ (q + 1) ∧ BOf pos < (3 : ℤ) ^ q) := by
  classical
  by_cases hle : ∀ x ∈ pos, x ≤ q
  · obtain ⟨hlen, hB⟩ := bounded_package pos q hq hpair hge hle
    obtain ⟨hlen', hB'⟩ := bounded_strict_package pos q hq hpair hge hle
    exact Or.inr ⟨hlen', hlen, hB, hB'⟩
  · push_neg at hle
    obtain ⟨x, hx, hxq⟩ := hle
    exact Or.inl ⟨x, hx, by omega⟩

end CollatzConjecture.BOfDichotomy
