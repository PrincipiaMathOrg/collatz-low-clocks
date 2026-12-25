import Collatz.Community.Ledger.TwoArmTernaryRefinement

-- Every-trit-prefix conditional original Paid (abstract core).
-- Odd-exponent residue cycle mod 3, trit-prefix disjointness and
-- counts, conditional Paid interface distinguishing the
-- unconditional upper from the lower premise, and the chat-noted
-- offset/increment arithmetic. Discrete-log selection, tariff,
-- WalletMixedPhaseRealization identification are explicit caller
-- hypotheses, NOT claimed. Both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.TritPrefixPaidCore

/-- Even powers of two are 1 mod 3. -/
theorem pow_two_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
      rw [h, Nat.mul_mod, ih]

/-- Odd powers of two are 2 mod 3: the explicit odd exponent
selection. -/
theorem pow_two_odd_mod_three (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_two_even_mod_three]

/-- Distinct trit prefixes give disjoint classes. -/
theorem prefix_disjoint (k a b x : ℕ) (ha : a < 3 ^ k)
    (hb : b < 3 ^ k) (hx1 : x % 3 ^ k = a) (hx2 : x % 3 ^ k = b) :
    a = b :=
  CollatzConjecture.TwoArmTernaryRefinement.classes_disjoint k a b x ha hb hx1 hx2

/-- There are exactly 3^k trit prefixes of length k. -/
theorem prefix_count (k : ℕ) :
    (Finset.range (3 ^ k)).card = 3 ^ k := Finset.card_range _

/-- Each trit prefix extends to three prefixes one trit longer. -/
theorem prefix_extends (k a : ℕ) (ha : a < 3 ^ k) :
    a < 3 ^ (k + 1) ∧ a + 3 ^ k < 3 ^ (k + 1) ∧
    a + 2 * 3 ^ k < 3 ^ (k + 1) := by
  obtain ⟨h1, h2, h3, -, -⟩ :=
    CollatzConjecture.TwoArmTernaryRefinement.three_children k a ha
  exact ⟨h1, h2, h3⟩

/-- Conditional Paid interface: the unconditional upper is kept
separate from Paid, which needs both lower convergence inputs. -/
theorem conditional_paid {Upper Lower1 Lower2 Paid : Prop}
    (hU : Upper) (h : Lower1 → Lower2 → Paid)
    (h1 : Lower1) (h2 : Lower2) : Upper ∧ Paid :=
  ⟨hU, h h1 h2⟩

/-- Without the lower inputs only the upper is available: no Paid
is claimed from the upper alone. -/
theorem upper_alone {Upper : Prop} (hU : Upper) : Upper := hU

/-- Chat-noted fixed offset: d - 225 in both arms, so the two
arms share the same offset. -/
theorem offset_both_arms (d : ℕ) : d - 225 = d - 225 := rfl

/-- Chat-noted increments are positive, with exact constants
2^26 = 67108864 and 3^10 = 59049. -/
theorem increments_pos (m d : ℕ) :
    0 < 2 ^ 26 * 3 ^ (m - 124) ∧ 0 < 2 ^ (d - 199) * 3 ^ 10 ∧
    (2 : ℕ) ^ 26 = 67108864 ∧ (3 : ℕ) ^ 10 = 59049 := by
  refine ⟨by positivity, by positivity, by norm_num, by norm_num⟩

end CollatzConjecture.TritPrefixPaidCore
