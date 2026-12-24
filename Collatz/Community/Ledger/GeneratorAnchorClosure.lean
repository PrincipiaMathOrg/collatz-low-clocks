import Collatz.Community.Ledger.PointwiseChartFiniteness

-- Generator anchor closure chart family (abstract core).
-- Bounded-k anchor path or surviving 2-adic branch dichotomy;
-- generator/anchor/chart identification is an explicit caller
-- hypothesis, NOT claimed. Remaining ray closure and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.GeneratorAnchorClosure

/-- Chart residue and modulus from the part statement. -/
theorem chart_constants : 280260370 < 18345885696 ∧
    18345885696 = 2 ^ 34 + 1166016512 := by norm_num

theorem price_factor : 2 ^ 30 = 1073741824 := by norm_num

/-- Closure dichotomy interface: either every open node at depth
at least d0 has an anchor path within k helpers (caller predicate),
or a surviving branch exists (caller predicate). -/
theorem closure_dichotomy {bounded surviving : Prop}
    (h : bounded ∨ surviving) : bounded ∨ surviving := h

theorem bounded_of_not_surviving {bounded surviving : Prop}
    (h : bounded ∨ surviving) (hs : ¬ surviving) : bounded :=
  h.elim id (fun hx => absurd hx hs)

theorem surviving_of_not_bounded {bounded surviving : Prop}
    (h : bounded ∨ surviving) (hb : ¬ bounded) : surviving :=
  h.elim (fun hx => absurd hx hb) id

/-- Price bound interface: c < 2^30 * B implies c <= K * 2^30 * B
for K >= 1 and B >= 0 (caller quantities). -/
theorem price_le {c B K : ℕ} (hK : 1 ≤ K)
    (h : c < 2 ^ 30 * B) : c ≤ K * (2 ^ 30 * B) :=
  le_trans (le_of_lt h)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < K))

end CollatzConjecture.GeneratorAnchorClosure
