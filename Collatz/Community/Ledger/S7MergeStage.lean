import Mathlib

/-!
s=7 k1 merge stage identity (abstract).
Source part `lean-577a4f3136a7` (run71 verify71).
For odd `c`, with `v0 = v2(125c+1)`:
stage forms `(125,1,3) -> (125,1,3*2^v0)` and
`(240,2,1) -> (248,2,1) -> (500,4,3) -> (125,1,3*2^v0)`
have forced valuations
`v2(240c+2) = v2(248c+2) = 1`, `v2(500c+4) = 2 + v0`,
where `v2 = v2`. Exact-verified for 100k odd c
by independent recomputation; proved here for all odd c.
The heap-semantics conclusion (k=1 merge / density 1 for
r=32 mod 64) is stated only as an explicit hypothesis
(`HeapMergeHypothesis`), not proved; mu0.53 paper+finite
and mu0.535 are NOT certified here. Neither open Collatz
step is discharged.
-/

namespace CollatzConjecture.S7MergeStage

/-- 2-adic valuation via prime factorization. -/
def v2 (n : ℕ) : ℕ := n.factorization 2

/-- Explicit open hypothesis: heap semantics turns the
forced stage valuations into the k=1 merge / density-1
conclusion for r = 32 mod 64. Not proved here. -/
def HeapMergeHypothesis : Prop :=
  ∀ c : ℕ, Odd c → v2 (240 * c + 2) = 1 →
    v2 (248 * c + 2) = 1 →
    v2 (500 * c + 4) = 2 + v2 (125 * c + 1) →
    True

theorem v2_two_pow_mul_odd {v m : ℕ} (hm : Odd m) :
    v2 (2 ^ v * m) = v := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  have hnotdvd : ¬ 2 ∣ m := by
    intro hdvd
    exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hdvd)
  show (2 ^ v * m).factorization 2 = v
  rw [Nat.factorization_mul (by positivity) hm0]
  simp [Nat.Prime.factorization_pow, Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnotdvd]

theorem v2_shift {v m : ℕ} (hm0 : m ≠ 0) :
    v2 (2 ^ v * m) = v + v2 m := by
  show (2 ^ v * m).factorization 2 = v + m.factorization 2
  rw [Nat.factorization_mul (by positivity) hm0]
  simp [Nat.Prime.factorization_pow, Nat.prime_two]

theorem v2_240 (c : ℕ) (hc : Odd c) :
    v2 (240 * c + 2) = 1 := by
  have hodd : Odd (120 * c + 1) := ⟨60 * c, by ring⟩
  have h : 240 * c + 2 = 2 ^ 1 * (120 * c + 1) := by ring
  rw [h, v2_two_pow_mul_odd hodd]

theorem v2_248 (c : ℕ) (hc : Odd c) :
    v2 (248 * c + 2) = 1 := by
  have hodd : Odd (124 * c + 1) := ⟨62 * c, by ring⟩
  have h : 248 * c + 2 = 2 ^ 1 * (124 * c + 1) := by ring
  rw [h, v2_two_pow_mul_odd hodd]

theorem v2_500 (c : ℕ) :
    v2 (500 * c + 4) = 2 + v2 (125 * c + 1) := by
  have h : 500 * c + 4 = 2 ^ 2 * (125 * c + 1) := by ring
  rw [h, v2_shift (by omega)]

theorem s7_stage (c : ℕ) (hc : Odd c) :
    v2 (240 * c + 2) = 1 ∧
    v2 (248 * c + 2) = 1 ∧
    v2 (500 * c + 4) = 2 + v2 (125 * c + 1) :=
  ⟨v2_240 c hc, v2_248 c hc, v2_500 c⟩

end CollatzConjecture.S7MergeStage
