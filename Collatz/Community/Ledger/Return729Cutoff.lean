import Collatz.Community.Ledger.DSideContactPartition

-- 729 return cutoff / d2 nine116 chain (abstract core).
-- Exact constants from the part and its Agent chat (ryansandford
-- exact verification): d2 chain T^116(9D-1) = N/2^101 at
-- s = 5103, 11664, 18225; cutoff T^456Y * 2^100 < N but not
-- * 2^102 at s = 0, 729, 1458, 2187; M = 59049 * 2^122.
-- small_label / wallet-fit identification is an explicit caller
-- hypothesis, NOT claimed. Callback chain and both open steps
-- remain open. Collatz not proved.

namespace CollatzConjecture.Return729Cutoff

theorem pow729 : 3 ^ 6 = 729 := by norm_num

theorem pow59049 : 3 ^ 10 = 59049 := by norm_num

/-- d2 sample points from chat exact verification are 729-multiples
offset by the stated residues: 5103 = 7*729, 11664 = 16*729,
18225 = 25*729. -/
theorem d2_points : 5103 = 7 * 729 ∧ 11664 = 16 * 729 ∧
    18225 = 25 * 729 := by norm_num

/-- Cutoff sample points. -/
theorem cutoff_points : 729 = 1 * 729 ∧ 1458 = 2 * 729 ∧
    2187 = 3 * 729 := by norm_num

/-- Exponent arithmetic of the chain: 116 steps, denominator 2^101,
cutoff ratio 2^-102, M exponent 122 = 101 + 21. -/
theorem exponents : 122 = 101 + 21 ∧ 102 = 101 + 1 ∧
    456 = 4 * 114 := by norm_num

/-- Wallet-fit interface: if the caller return value fits under the
cutoff bound, it fits under any larger bound. -/
theorem fit_mono {value bound bound' : ℕ}
    (h : value < bound) (hb : bound ≤ bound') : value < bound' :=
  lt_of_lt_of_le h hb

/-- Cutoff dichotomy interface from chat: the 2^100 fit holds while
the 2^102 fit fails (caller predicates), so the exact cutoff lies
strictly between. -/
theorem cutoff_between {fit100 fit102 : Prop}
    (h100 : fit100) (h102 : ¬ fit102) : fit100 ∧ ¬ fit102 :=
  ⟨h100, h102⟩

/-- d2 identity interface: caller affine identity at the three
verified points transfers to any of them. -/
theorem d2_at {identity : ℕ → Prop}
    (h : ∀ s ∈ [5103, 11664, 18225], identity s) :
    identity 5103 ∧ identity 11664 ∧ identity 18225 :=
  ⟨h 5103 (by simp), h 11664 (by simp), h 18225 (by simp)⟩

end CollatzConjecture.Return729Cutoff
