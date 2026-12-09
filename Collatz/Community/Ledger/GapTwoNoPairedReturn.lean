import Collatz.Ledger.MixedResiduesMore

/-!
# No paired return for the gap-two pair on an explicit class

For `z = 1 + 2^k * m` with `m ≥ 1`, the shortcut orbits of `z` and `9 z + 2` neither merge
at the same index nor sit at a paired state `(w, 9w+2)` or `(9w+2, w)` at any step
`1 ≤ j ≤ k`. The two arms follow the orbits of `1` and `11`, which agree from step 9 on
with slopes in ratio `3 : 1`.
-/

namespace CollatzConjecture

namespace GapTwoNoPairedReturn

open Function

theorem shortcutSlope_pos (k n : ℕ) : 0 < shortcutSlope k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    exact Nat.mul_pos (by split_ifs <;> norm_num) (ih _)

theorem shortcutSlope_add (a b n : ℕ) :
    shortcutSlope (a + b) n = shortcutSlope a n * shortcutSlope b (shortcutStep^[a] n) := by
  induction a generalizing n with
  | zero => simp [shortcutSlope]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [shortcutSlope, ih, iterate_succ_apply]
    ring

theorem tail_iterate (i : ℕ) :
    shortcutStep^[9 + i] 11 = shortcutStep^[9 + i] 1 := by
  rw [Nat.add_comm 9 i, iterate_add_apply, iterate_add_apply,
    show shortcutStep^[9] 11 = 2 by decide, show shortcutStep^[9] 1 = 2 by decide]

theorem tail_slope (i : ℕ) :
    shortcutSlope (9 + i) 1 = 3 * shortcutSlope (9 + i) 11 := by
  rw [shortcutSlope_add, shortcutSlope_add,
    show shortcutStep^[9] 11 = 2 by decide, show shortcutStep^[9] 1 = 2 by decide,
    show shortcutSlope 9 1 = 243 by decide, show shortcutSlope 9 11 = 81 by decide]
  ring

/-- The pair statement at step `j ≥ 1` for the affine lifts `1 + 2^j M` and `11 + 2^j (9M)`. -/
theorem no_return_affine (j M : ℕ) (hj : 1 ≤ j) (hM : 0 < M) :
    shortcutStep^[j] 1 + shortcutSlope j 1 * M ≠
        shortcutStep^[j] 11 + shortcutSlope j 11 * (9 * M) ∧
      shortcutStep^[j] 11 + shortcutSlope j 11 * (9 * M) ≠
        9 * (shortcutStep^[j] 1 + shortcutSlope j 1 * M) + 2 ∧
      shortcutStep^[j] 1 + shortcutSlope j 1 * M ≠
        9 * (shortcutStep^[j] 11 + shortcutSlope j 11 * (9 * M)) + 2 := by
  by_cases h9 : 9 ≤ j
  · obtain ⟨i, rfl⟩ : ∃ i, j = 9 + i := ⟨j - 9, by omega⟩
    have hB := shortcutSlope_pos (9 + i) 11
    rw [tail_slope, tail_iterate]
    have e1 : 3 * shortcutSlope (9 + i) 11 * M = 3 * (shortcutSlope (9 + i) 11 * M) := by ring
    have e2 : shortcutSlope (9 + i) 11 * (9 * M) = 9 * (shortcutSlope (9 + i) 11 * M) := by ring
    have hP : 0 < shortcutSlope (9 + i) 11 * M := Nat.mul_pos hB hM
    rw [e1, e2]
    generalize shortcutSlope (9 + i) 11 * M = P at hP ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : shortcutStep^[1] 1 = 2 ∧ shortcutStep^[1] 11 = 17 ∧
          shortcutSlope 1 1 = 3 ∧ shortcutSlope 1 11 = 3 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[2] 1 = 1 ∧ shortcutStep^[2] 11 = 26 ∧
          shortcutSlope 2 1 = 3 ∧ shortcutSlope 2 11 = 9 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[3] 1 = 2 ∧ shortcutStep^[3] 11 = 13 ∧
          shortcutSlope 3 1 = 9 ∧ shortcutSlope 3 11 = 9 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[4] 1 = 1 ∧ shortcutStep^[4] 11 = 20 ∧
          shortcutSlope 4 1 = 9 ∧ shortcutSlope 4 11 = 27 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[5] 1 = 2 ∧ shortcutStep^[5] 11 = 10 ∧
          shortcutSlope 5 1 = 27 ∧ shortcutSlope 5 11 = 27 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[6] 1 = 1 ∧ shortcutStep^[6] 11 = 5 ∧
          shortcutSlope 6 1 = 27 ∧ shortcutSlope 6 11 = 27 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[7] 1 = 2 ∧ shortcutStep^[7] 11 = 8 ∧
          shortcutSlope 7 1 = 81 ∧ shortcutSlope 7 11 = 81 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have e : shortcutStep^[8] 1 = 1 ∧ shortcutStep^[8] 11 = 4 ∧
          shortcutSlope 8 1 = 81 ∧ shortcutSlope 8 11 = 81 := by decide
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Main theorem: no same-index merge and no paired return within `k` steps on the class
`z ≡ 1 (mod 2^k)`, `z > 1`. -/
theorem no_paired_return (k m j : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (hjk : j ≤ k) :
    shortcutStep^[j] (1 + 2 ^ k * m) ≠ shortcutStep^[j] (9 * (1 + 2 ^ k * m) + 2) ∧
    (∀ w, ¬ (shortcutStep^[j] (1 + 2 ^ k * m) = w ∧
      shortcutStep^[j] (9 * (1 + 2 ^ k * m) + 2) = 9 * w + 2)) ∧
    (∀ w, ¬ (shortcutStep^[j] (1 + 2 ^ k * m) = 9 * w + 2 ∧
      shortcutStep^[j] (9 * (1 + 2 ^ k * m) + 2) = w)) := by
  set M := 2 ^ (k - j) * m with hMdef
  have hsplit : 2 ^ k * m = 2 ^ j * M := by
    rw [hMdef, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hz : 1 + 2 ^ k * m = 1 + 2 ^ j * M := by rw [hsplit]
  have hz' : 9 * (1 + 2 ^ k * m) + 2 = 11 + 2 ^ j * (9 * M) := by rw [hsplit]; ring
  have hMpos : 0 < M := Nat.mul_pos (by positivity) hm
  rw [hz', hz, shortcutIterate_add_pow, shortcutIterate_add_pow]
  obtain ⟨h1, h2, h3⟩ := no_return_affine j M hj hMpos
  refine ⟨h1, ?_, ?_⟩
  · rintro w ⟨hx, hy⟩
    exact h2 (hy.trans (by rw [hx]))
  · rintro w ⟨hx, hy⟩
    exact h3 (hx.trans (by rw [hy]))

/-- The task's form: for every `k ≥ 1` the odd residue `r = 1 < 2^k` works. -/
theorem exists_class_no_paired_return (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℕ, r % 2 = 1 ∧ r < 2 ^ k ∧ ∀ z : ℕ, z % 2 ^ k = r → 2 ^ k ≤ z →
      ∀ j, 1 ≤ j → j ≤ k →
        shortcutStep^[j] z ≠ shortcutStep^[j] (9 * z + 2) ∧
        (∀ w, ¬ (shortcutStep^[j] z = w ∧ shortcutStep^[j] (9 * z + 2) = 9 * w + 2)) ∧
        (∀ w, ¬ (shortcutStep^[j] z = 9 * w + 2 ∧ shortcutStep^[j] (9 * z + 2) = w)) := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨1, rfl, by omega, ?_⟩
  intro z hz hbig j hj hjk
  have hrep : 1 + 2 ^ k * (z / 2 ^ k) = z := by
    rw [← hz]; exact Nat.mod_add_div z (2 ^ k)
  have hm : 0 < z / 2 ^ k := Nat.div_pos hbig (by positivity)
  rw [← hrep]
  exact no_paired_return k (z / 2 ^ k) j hm hj hjk

/-- An explicit infinite family inside the odd-shallow domain of `collatz_of_oddShallowGapTwo`
with no paired return within `k` steps. -/
theorem oddShallow_family_no_paired_return (k t : ℕ) (hk : 2 ≤ k) :
    let z := 1 + 2 ^ k * (2 ^ k % 3 + 3 * t)
    z % 3 = 2 ∧ z % 2 = 1 ∧ ¬ 8 ∣ z + 1 ∧
    ∀ j, 1 ≤ j → j ≤ k →
      shortcutStep^[j] z ≠ shortcutStep^[j] (9 * z + 2) ∧
      (∀ w, ¬ (shortcutStep^[j] z = w ∧ shortcutStep^[j] (9 * z + 2) = 9 * w + 2)) ∧
      (∀ w, ¬ (shortcutStep^[j] z = 9 * w + 2 ∧ shortcutStep^[j] (9 * z + 2) = w)) := by
  intro z
  have hne : 2 ^ k % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero h
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
    omega
  have hb : (2 ^ k % 3 + 3 * t) % 3 = 2 ^ k % 3 := by omega
  have hprod : (2 ^ k * (2 ^ k % 3 + 3 * t)) % 3 = 1 := by
    rw [Nat.mul_mod, hb]
    have h12 : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by omega
    rcases h12 with h | h <;> rw [h]
  have hpos : 0 < 2 ^ k % 3 + 3 * t := by omega
  have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [z]; omega
  · simp only [z]; rw [h4, mul_assoc]; omega
  · simp only [z]; rw [h4, mul_assoc]; omega
  · intro j hj hjk
    exact no_paired_return k _ j hpos hj hjk

end GapTwoNoPairedReturn

end CollatzConjecture

#print axioms CollatzConjecture.GapTwoNoPairedReturn.no_paired_return
#print axioms CollatzConjecture.GapTwoNoPairedReturn.exists_class_no_paired_return
#print axioms CollatzConjecture.GapTwoNoPairedReturn.oddShallow_family_no_paired_return
