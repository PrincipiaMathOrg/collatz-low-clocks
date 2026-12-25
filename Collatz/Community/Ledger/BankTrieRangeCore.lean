import Mathlib.Tactic

-- Bank/trie density, second staged slice (lean-1420139ffcf0).
-- Distinct exact e_min aggregate / leaf-range arithmetic.
-- NO positive density claim. NOT established: concrete
-- 36541-block enumeration, verified leaves, density table ID.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.BankTrieRangeCore

def eMin : Fin 5 → ℕ := ![69, 71, 72, 73, 70]

theorem eMin_aggregate :
    eMin 0 + eMin 1 + eMin 2 + eMin 3 + eMin 4 = 355 ∧
    (∀ i, eMin i ≤ 73) ∧ eMin 3 = 73 := by decide

theorem leaf_range_totals :
    5 * 12190 = 60950 ∧ 5 * 24902 = 124510 ∧
    24902 - 12190 = 12712 ∧ 60950 < 124510 := by norm_num

/-- Five-family total form: per-family counts in the stated
    range give a total in the fivefold range. -/
theorem five_family_total {c : Fin 5 → ℕ}
    (hlo : ∀ i, 12190 ≤ c i) (hhi : ∀ i, c i ≤ 24902) :
    60950 ≤ c 0 + c 1 + c 2 + c 3 + c 4 ∧
    c 0 + c 1 + c 2 + c 3 + c 4 ≤ 124510 := by
  have h0 := hlo 0; have h1 := hlo 1; have h2 := hlo 2
  have h3 := hlo 3; have h4 := hlo 4
  have g0 := hhi 0; have g1 := hhi 1; have g2 := hhi 2
  have g3 := hhi 3; have g4 := hhi 4
  omega

/-- Complement monotonicity form (no positive density claim). -/
theorem complement_mono {a b : ℝ} (h : a ≤ b) :
    1 - b ≤ 1 - a := by linarith

theorem block_scale : 36541 < 5 * 12190 ∧ 5 * 36541 = 182705 := by
  norm_num

end CollatzConjecture.BankTrieRangeCore
