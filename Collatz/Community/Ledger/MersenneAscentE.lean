import Collatz.Community.Ledger.PhiReachBound

/-!
# Mersenne ascent in `E`

`T = shortcutStep`, so `T(2m) = m` and `T(2m+1) = 3m+2`.

* `mersenne_iter`: for `j ≤ m`, `T^j(2^m - 1) = 3^j·2^(m-j) - 1`.
* `mersenne_ascent`: for `1 ≤ j ≤ m`, `T^j(2^m - 1) > 2^m - 1`.
* `size_mersenne`: the bit length of `2^m - 1` is `m`.
* `mersenne_mem_E`: `2^m - 1 ∈ E` for `m ≥ 1`, where
  `E = {n ≥ 1 : T^j n ≥ n for 1 ≤ j ≤ L(n)}` and `L = Nat.size` (bit length).

The abstract "finite sound family covers S ↔ StepOnS-shaped statement" lemma is not stated here.
-/

namespace CollatzConjecture.MersenneAscentE

open PhiReachBound (step_even step_odd)

theorem step_double (m : ℕ) : shortcutStep (2 * m) = m := by
  rw [step_even (x := 2 * m) (by omega)]; omega

theorem step_double_add_one (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  rw [step_odd (x := 2 * m + 1) (by omega)]; omega

theorem mersenne_iter (m : ℕ) : ∀ j ≤ m,
    shortcutStep^[j] (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpow : 2 ^ (m - j) = 2 * 2 ^ (m - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have ha : 1 ≤ 3 ^ j * 2 ^ (m - (j + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hpow, show 3 ^ (j + 1) * 2 ^ (m - (j + 1)) = 3 * (3 ^ j * 2 ^ (m - (j + 1))) by ring,
      show 3 ^ j * (2 * 2 ^ (m - (j + 1))) = 2 * (3 ^ j * 2 ^ (m - (j + 1))) by ring]
    generalize 3 ^ j * 2 ^ (m - (j + 1)) = a at ha ⊢
    rw [step_odd (x := 2 * a - 1) (by omega)]
    omega

theorem mersenne_ascent {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    2 ^ m - 1 < shortcutStep^[j] (2 ^ m - 1) := by
  rw [mersenne_iter m j hjm]
  have h1 : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h2 : 2 ^ j * 2 ^ (m - j) < 3 ^ j * 2 ^ (m - j) :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  rw [← pow_add, Nat.add_sub_cancel' hjm] at h2
  have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

theorem size_mersenne {m : ℕ} (hm : 1 ≤ m) : Nat.size (2 ^ m - 1) = m := by
  apply le_antisymm
  · rw [Nat.size_le]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · have h : m - 1 < Nat.size (2 ^ m - 1) := by
      rw [Nat.lt_size]
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    omega

/-- `E = {n ≥ 1 : T^j n ≥ n for 1 ≤ j ≤ L(n)}`, with `L` the bit length. -/
def E : Set ℕ := {n | 1 ≤ n ∧ ∀ j, 1 ≤ j → j ≤ Nat.size n → n ≤ shortcutStep^[j] n}

theorem mersenne_mem_E {m : ℕ} (hm : 1 ≤ m) : 2 ^ m - 1 ∈ E := by
  refine ⟨?_, ?_⟩
  · have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  · intro j hj1 hjL
    rw [size_mersenne hm] at hjL
    exact le_of_lt (mersenne_ascent hj1 hjL)

end CollatzConjecture.MersenneAscentE
