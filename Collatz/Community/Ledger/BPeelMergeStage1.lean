import Mathlib

/-! [lean-i] lean-d9e43b7b3385 stage1: abstract b-peel / merge /
v3-obstruction algebra, hypotheses explicit. Consumer: run40
notes n-c23b59dbef/n-007f5b5581 mechanism language for
run-boundary/u1 classification toward val34/76 exclusion.
Nothing here instantiates oddpart or LTE: stage2+ must supply
b_d = oddpart(3^d-1) with v2(3^d-1) = 2 + v2(d) (d even) and the
peel recurrence b_{i-1} = oddpart(b_i + 3^{i-1}); this file fixes
the merge-down induction, the dyadic same-odd-part criterion
(first merge step), mod-3 preservation under dyadic division,
and the scaling obstruction P_i != odd_i(d) in abstract form.
mu0.52 paper+finite is NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage1

/-- Merge-down: two height sequences obeying the same downward
recurrence step `f i` agree at every height `i <= i0` once they
agree at height `i0`. In the consumer, `f i x = oddpart (x + 3^i)`
(with the top step variant), so a merge at height `i` propagates
to all lower heights. -/
theorem merge_down {b b' : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hb : ∀ i, b i = f i (b (i + 1)))
    (hb' : ∀ i, b' i = f i (b' (i + 1)))
    {i0 : ℕ} (h0 : b i0 = b' i0) :
    ∀ i, i ≤ i0 → b i = b' i := by
  have key : ∀ k i, i + k = i0 → b i = b' i := by
    intro k
    induction k with
    | zero =>
        intro i hi
        simp at hi
        rw [hi]; exact h0
    | succ k ih =>
        intro i hi
        rw [hb i, hb' i]
        congr 1
        apply ih
        omega
  intro i hi
  exact key (i0 - i) i (by omega)

/-- Dyadic same-odd-part criterion (first merge step): if
`x = 2^a * m` and `y = 2^b * m` share the same odd part `m`,
then the larger is a dyadic multiple of the smaller. -/
theorem dyadic_same_oddpart {x y m a b : ℕ}
    (hx : x = 2 ^ a * m) (hy : y = 2 ^ b * m) :
    (b ≤ a → x = 2 ^ (a - b) * y) ∧ (a ≤ b → y = 2 ^ (b - a) * x) := by
  constructor
  · intro hba
    rw [hx, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
  · intro hab
    rw [hx, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]

/-- Mod-3 preservation under dyadic division: if `m = 2^k * b`
and `m % 3 != 0` then `b % 3 != 0`. Consumer: `b_i % 3 != 0`
for `i >= 1`, since `b_i + 3^i` has the same mod-3 class as
`b_i` and `b_{i-1}` is its odd part. -/
theorem mod3_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 3 ≠ 0) : b % 3 ≠ 0 := by
  intro hb
  apply hm
  have h3 : 3 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h3
  have hmul : m = 3 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

/-- The peel sum keeps the mod-3 class: for `i >= 1`,
`(b + 3^i) % 3 = b % 3`. -/
theorem peel_sum_mod3 {b i : ℕ} (hi : 1 ≤ i) :
    (b + 3 ^ i) % 3 = b % 3 := by
  have h3 : 3 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ⟨3 ^ j, pow_succ' 3 j⟩
  omega

/-- Scaling obstruction, abstract form: if `9 * P = O` with
`O > 0` then `P != O`. Consumer: `P_i = odd_{i+2}(d+2) / 9`
has `v3 = -2` while `odd_i(d)` has `v3 = 1` (`i >= 1`), so
they cannot be equal; here only the integrality gap is used. -/
theorem scaling_ne {P O : ℕ} (h : 9 * P = O) (hO : 0 < O) :
    P ≠ O := by
  intro hPO
  omega

/-- LTE factorization form for even exponent: with `d = 2 * e`,
`3^d - 1 = (3^e - 1) * (3^e + 1)` over the integers. The
2-adic valuation `v2(3^d - 1) = 2 + v2(d)` itself is a stage2+
input, not proved here. -/
theorem three_pow_even_sub_one (e : ℕ) :
    (3 : ℤ) ^ (2 * e) - 1 = (3 ^ e - 1) * (3 ^ e + 1) := by
  rw [mul_comm 2 e, pow_mul]
  ring

/-- Bottom value class: `val1 = 1 + 3 * b0` is `1 mod 3`. -/
theorem val1_mod3 (b0 : ℕ) : (1 + 3 * b0) % 3 = 1 := by omega

end CollatzConjecture.BPeelMergeStage1
