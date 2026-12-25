import Collatz.Community.Ledger.SignedWordRepCore

-- Endpoint product identity and case (I) finiteness
-- (abstract core). Rational factor bounds, product identity
-- consequences, count arithmetic, finiteness interface.
-- shortcutStep iteration, odd-count and K-bound
-- identification are explicit caller hypotheses, NOT claimed.
-- Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.EndpointProductCore

/-- Each even-state factor exceeds 1. -/
theorem factor_gt_one (y : ℕ) :
    1 < ((y : ℚ) + 2) / ((y : ℚ) + 1) := by
  rw [one_lt_div (by positivity : (0:ℚ) < y + 1)]
  linarith

/-- A finite product of factors each at least 1 is at least 1. -/
theorem prod_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : 1 ≤ ∏ i ∈ s, f i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ f a - 1)
        (by linarith : (0:ℚ) ≤ (∏ i ∈ s, f i) - 1)]

/-- Product identity consequence: with Pi ≥ 1, the identity
2^(k+1) = 3^o * (x+1) * Pi bounds 3^o * (x+1) above. -/
theorem identity_bound {k o x : ℕ} {Pi : ℚ} (hPi : 1 ≤ Pi)
    (hId : (2:ℚ) ^ (k + 1) = 3 ^ o * (x + 1) * Pi) :
    (3:ℚ) ^ o * (x + 1) ≤ 2 ^ (k + 1) := by
  rw [hId]
  have hpos : (0:ℚ) ≤ 3 ^ o * (x + 1) := by positivity
  nlinarith

/-- Count arithmetic e = o + pi + 2a: a is determined by the
excess, and e ≥ o. -/
theorem count_arithmetic {e o pi a : ℕ} (h : e = o + pi + 2 * a) :
    o ≤ e ∧ e - o = pi + 2 * a := by
  constructor <;> omega

/-- Finiteness interface: a caller bound a ≤ Bnd makes the
case-(I) exponent finite (bounded). -/
theorem caseI_finite {a Bnd : ℕ} (h : a ≤ Bnd) :
    ∃ N, a ≤ N := ⟨Bnd, h⟩

/-- N = A' * 3^a - m with m ≥ 1 and N ≥ 1 forces A' * 3^a ≥ 2
in integers. -/
theorem start_arithmetic {A' m N : ℤ} {a : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (h : N = A' * (3 : ℤ) ^ a - m) : 2 ≤ A' * (3 : ℤ) ^ a := by
  linarith

end CollatzConjecture.EndpointProductCore
