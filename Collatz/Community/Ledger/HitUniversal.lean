import Collatz.Community.Ledger.PairedOrbitCover

/-!
# S46: Hit at every `B q` is exactly Collatz (n-fb357d45fe)

`(∀ q, 0 < q → Hit (B q) q) ↔ ∀ n, 0 < n → Same n 1`.

Ingredients, all proved here from the definition of `shortcutStep`:
* `T^3 (8a - 5) = 9a - 5` for `a ≥ 1`, hence `T^63 (B p) = 3^42 p - 5` for `p ≥ 1`;
* every `n > 0` has a positive iterate not divisible by `3`;
* `2` is a primitive root modulo every power of `3`, in the form: for `m, c` prime to `3`
  and `N ≥ 1` there is `k` with `3^N ∣ 2^k m - c`.
Then every `n > 0` meets some `B q`, and `Hit` propagates `Same · 1` down to `q = 1`.
-/

namespace CollatzConjecture.PairedOrbitCover

open Function

private lemma univ_step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep; simp [Nat.even_iff, h]

private lemma univ_step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep; simp [Nat.even_iff, h]

/-! ## Meeting is an equivalence -/

lemma univ_same_refl (x : ℕ) : Same x x := ⟨0, 0, rfl⟩

lemma univ_same_symm {x y : ℕ} (h : Same x y) : Same y x := by
  obtain ⟨i, j, h⟩ := h; exact ⟨j, i, h.symm⟩

lemma univ_same_trans {x y z : ℕ} (h1 : Same x y) (h2 : Same y z) : Same x z := by
  obtain ⟨i, j, h1⟩ := h1
  obtain ⟨k, l, h2⟩ := h2
  refine ⟨k + i, l + j, ?_⟩
  rw [iterate_add_apply, h1, ← iterate_add_apply, Nat.add_comm k j, iterate_add_apply, h2,
    ← iterate_add_apply, Nat.add_comm j l]

lemma univ_same_of_iter (x : ℕ) (i : ℕ) : Same x (shortcutStep^[i] x) := ⟨i, 0, rfl⟩

/-! ## The `-5` cycle: `T^63 (B p) = 3^42 p - 5` -/

lemma univ_three_steps {a : ℕ} (ha : 1 ≤ a) : shortcutStep^[3] (8 * a - 5) = 9 * a - 5 := by
  have s1 : shortcutStep (8 * a - 5) = 12 * a - 7 := by
    rw [univ_step_odd (by omega)]; omega
  have s2 : shortcutStep (12 * a - 7) = 18 * a - 10 := by
    rw [univ_step_odd (by omega)]; omega
  have s3 : shortcutStep (18 * a - 10) = 9 * a - 5 := by
    rw [univ_step_even (by omega)]; omega
  simp only [iterate_succ_apply, iterate_zero_apply]
  rw [s1, s2, s3]

lemma univ_cycle_runs (j : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    shortcutStep^[3 * j] (8 ^ j * a - 5) = 9 ^ j * a - 5 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have h8 : 8 ^ (j + 1) * a = 8 * (8 ^ j * a) := by ring
    have h9 : 9 ^ (j + 1) * a = 9 ^ j * (9 * a) := by ring
    have hpos : 1 ≤ 8 ^ j * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply, h8,
      univ_three_steps hpos, show 9 * (8 ^ j * a) = 8 ^ j * (9 * a) by ring,
      ih (by omega), h9]

theorem univ_B_iterate {p : ℕ} (hp : 0 < p) :
    shortcutStep^[63] (B p) = 3 ^ 42 * p - 5 := by
  have := univ_cycle_runs 21 (a := p) (by omega)
  rw [show (8 : ℕ) ^ 21 = 2 ^ 63 by norm_num, show (9 : ℕ) ^ 21 = 3 ^ 42 by norm_num] at this
  simpa [B] using this

lemma univ_halve (k x : ℕ) : shortcutStep^[k] (2 ^ k * x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, show 2 ^ (k + 1) * x = 2 * (2 ^ k * x) by ring,
      univ_step_even (by omega), show 2 * (2 ^ k * x) / 2 = 2 ^ k * x by omega, ih]

/-! ## An iterate prime to 3 -/

lemma univ_iterate_coprime_three (n : ℕ) (hn : 0 < n) :
    ∃ i, 0 < shortcutStep^[i] n ∧ shortcutStep^[i] n % 3 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : n % 3 = 0
    · rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · obtain ⟨i, hi, hi3⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨i + 1, ?_, ?_⟩ <;> rw [iterate_succ_apply, univ_step_even h2] <;> assumption
      · refine ⟨1, ?_, ?_⟩ <;> simp only [iterate_one] <;> rw [univ_step_odd h2] <;> omega
    · exact ⟨0, hn, h3⟩

/-! ## 2 is a primitive root modulo powers of 3 -/

lemma univ_lte (M : ℕ) : ∃ u : ℕ, 4 ^ 3 ^ M = 1 + 3 ^ (M + 1) * u ∧ u % 3 = 1 := by
  induction M with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ M ih =>
    obtain ⟨u, hu, hu3⟩ := ih
    refine ⟨u + 3 ^ (M + 1) * u ^ 2 + 3 ^ (2 * M + 1) * u ^ 3, ?_, ?_⟩
    · rw [pow_succ 3 M, pow_mul, hu]; ring
    · have h1 : 3 ^ (M + 1) * u ^ 2 % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
      have h2 : 3 ^ (2 * M + 1) * u ^ 3 % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
      omega

lemma univ_two_pow_mod (k : ℕ) : (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := by
  induction k with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

lemma univ_primitive (N : ℕ) (hN : 1 ≤ N) (m c : ℤ) (hm : m % 3 ≠ 0) (hc : c % 3 ≠ 0) :
    ∃ k : ℕ, (3 : ℤ) ^ N ∣ 2 ^ k * m - c := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hm' : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hm' with hm' | hm' <;> rcases hc' with hc' | hc'
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  | succ N hN ih =>
    obtain ⟨k, d, hd⟩ := ih
    obtain ⟨u, hu, hu3⟩ := univ_lte (N - 1)
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1] at hu
    set L := 2 * 3 ^ (N - 1) with hL
    have hE : (2 : ℤ) ^ L = 1 + 3 ^ N * u := by
      rw [hL, pow_mul]; norm_num; exact_mod_cast hu
    have hu3' : (u : ℤ) % 3 = 1 := by exact_mod_cast hu3
    set w : ℤ := 2 ^ k * m * u with hwdef
    have hw : w % 3 ≠ 0 := by
      have hm' : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rw [hwdef, Int.mul_emod, Int.mul_emod (2 ^ k) m, hu3']
      rcases univ_two_pow_mod k with h | h <;> rcases hm' with h' | h' <;> rw [h, h'] <;> norm_num
    have h3N : (3 : ℤ) ^ (N + 1) = 3 ^ N * 3 := pow_succ 3 N
    obtain ⟨e, he⟩ : (3 : ℤ) ∣ 3 ^ N := dvd_pow_self 3 (by omega)
    by_cases h0 : d % 3 = 0
    · obtain ⟨f, hf⟩ : (3 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h0
      exact ⟨k, ⟨f, by rw [hd, hf, h3N]; ring⟩⟩
    by_cases h1 : (d + w) % 3 = 0
    · obtain ⟨f, hf⟩ : (3 : ℤ) ∣ d + w := Int.dvd_of_emod_eq_zero h1
      refine ⟨k + L, ⟨f, ?_⟩⟩
      rw [pow_add, hE, h3N]
      have : (2 : ℤ) ^ k * (1 + 3 ^ N * u) * m - c = (2 ^ k * m - c) + 3 ^ N * w := by
        rw [hwdef]; ring
      rw [this, hd]; linear_combination (3 ^ N : ℤ) * hf
    · have h2 : (d + 2 * w) % 3 = 0 := by
        have hd3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
        have hw3 : w % 3 = 1 ∨ w % 3 = 2 := by omega
        have e1 : (d + w) % 3 = (d % 3 + w % 3) % 3 := Int.add_emod d w 3
        have e2 : (d + 2 * w) % 3 = (d % 3 + 2 * (w % 3)) % 3 := by
          rw [Int.add_emod, Int.mul_emod]; norm_num
        rcases hd3 with hd3 | hd3 <;> rcases hw3 with hw3 | hw3 <;>
          simp only [hd3, hw3] at e1 e2 h1 ⊢ <;> norm_num at e1 e2 h1 ⊢ <;> omega
      obtain ⟨f, hf⟩ : (3 : ℤ) ∣ d + 2 * w := Int.dvd_of_emod_eq_zero h2
      refine ⟨k + 2 * L, ⟨f + w * u * e, ?_⟩⟩
      rw [show (2 : ℤ) ^ (k + 2 * L) = 2 ^ k * (2 ^ L) ^ 2 by
        rw [pow_add, Nat.mul_comm 2 L, pow_mul], hE, h3N]
      have : (2 : ℤ) ^ k * (1 + 3 ^ N * u) ^ 2 * m - c
          = (2 ^ k * m - c) + 3 ^ N * (2 * w) + 3 ^ N * 3 ^ N * (w * u) := by
        rw [hwdef]; ring
      rw [this, hd]
      linear_combination (3 ^ N : ℤ) * hf + (3 ^ N * (w * u) : ℤ) * he

/-- Every positive number meets some `B q`. -/
theorem univ_meets_B (n : ℕ) (hn : 0 < n) : ∃ q, 0 < q ∧ Same n (B q) := by
  obtain ⟨i, hi, hi3⟩ := univ_iterate_coprime_three n hn
  set m := shortcutStep^[i] n with hm
  obtain ⟨k, hk⟩ := univ_primitive 42 (by norm_num) (m : ℤ) (-5)
    (by omega) (by norm_num)
  have hk' : (3 ^ 42 : ℕ) ∣ 2 ^ k * m + 5 := by
    have : ((2 ^ k * m + 5 : ℕ) : ℤ) = 2 ^ k * (m : ℤ) - (-5) := by push_cast; ring
    exact Int.natCast_dvd_natCast.mp (by rw [this]; exact_mod_cast hk)
  obtain ⟨q, hq⟩ := hk'
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  refine ⟨q, hqpos, ?_⟩
  have hB : shortcutStep^[63 + k] (B q) = m := by
    rw [Nat.add_comm, iterate_add_apply, univ_B_iterate hqpos]
    have : 3 ^ 42 * q - 5 = 2 ^ k * m := by omega
    rw [this, univ_halve]
  exact ⟨i, 63 + k, by rw [hB]⟩

/-- Hit at every `B q` (with its own index `q`) is exactly the statement that every positive
number meets `1`. -/
theorem hit_B_all_iff : (∀ q, 0 < q → Hit (B q) q) ↔ ∀ n, 0 < n → Same n 1 := by
  constructor
  · intro hit
    have hB : ∀ q, 0 < q → Same (B q) 1 := by
      intro q
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        intro hq
        rcases hit q hq with h | ⟨p, hp, hpq, h⟩
        · exact h
        · exact univ_same_trans h (ih p hpq hp)
    intro n hn
    obtain ⟨q, hq, h⟩ := univ_meets_B n hn
    exact univ_same_trans h (hB q hq)
  · intro all q hq
    left
    apply all
    have : 2 ^ 63 ≤ 2 ^ 63 * q := Nat.le_mul_of_pos_right _ hq
    simp only [B]; omega

end CollatzConjecture.PairedOrbitCover
