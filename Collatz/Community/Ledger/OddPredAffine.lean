import Mathlib

namespace OddPredAffine

/-- Odd-predecessor map over the rationals: inverse of `m ↦ (3m+1)/2`. -/
def oddPred (x : ℚ) : ℚ := (2 * x - 1) / 3

theorem oddPred_add_one (x : ℚ) : oddPred x + 1 = (2 / 3) * (x + 1) := by
  unfold oddPred; ring

theorem iterate_add_one (k : ℕ) (x : ℚ) :
    oddPred^[k] x + 1 = (2 / 3) ^ k * (x + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, oddPred_add_one]
      rw [pow_succ]; ring

/-- An integral predecessor is automatically odd. -/
theorem odd_of_pred_eq {n m : ℕ} (h : 2 * n = 3 * m + 1) : Odd m := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨t, ht⟩ := he
    omega
  · exact ho

/-- `k` integral odd-predecessor steps from `n` exist iff `3^k ∣ n + 1`. -/
theorem exists_iterate_nat_iff (k n : ℕ) :
    (∃ m : ℕ, oddPred^[k] (n : ℚ) = m) ↔ 3 ^ k ∣ n + 1 := by
  constructor
  · rintro ⟨m, hm⟩
    have h := iterate_add_one k (n : ℚ)
    rw [hm] at h
    have h2 : (3 : ℚ) ^ k * (m + 1) = 2 ^ k * (n + 1) := by
      have h3 : ((m : ℚ) + 1) = (2 / 3) ^ k * ((n : ℚ) + 1) := by
        push_cast at h ⊢; linarith [h]
      have hpow : (3 : ℚ) ^ k ≠ 0 := by positivity
      rw [div_pow] at h3
      field_simp at h3
      push_cast at h3 ⊢
      linarith [h3]
    have hnat : 3 ^ k * (m + 1) = 2 ^ k * (n + 1) := by
      exact_mod_cast h2
    have hdvd : 3 ^ k ∣ 2 ^ k * (n + 1) := ⟨m + 1, hnat.symm⟩
    have hcop : Nat.Coprime (3 ^ k) (2 ^ k) :=
      Nat.Coprime.pow _ _ (by norm_num)
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rintro ⟨t, ht⟩
    refine ⟨2 ^ k * t - 1, ?_⟩
    have h := iterate_add_one k (n : ℚ)
    have hn : (n : ℚ) + 1 = 3 ^ k * t := by
      have : n + 1 = 3 ^ k * t := ht
      exact_mod_cast this
    rw [hn] at h
    have htpos : 0 < 2 ^ k * t ∨ t = 0 := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (Nat.mul_pos (by positivity) h0)
    rcases htpos with hpos | rfl
    · have hcast : ((2 ^ k * t - 1 : ℕ) : ℚ) = 2 ^ k * t - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k * t)]
        push_cast; ring
      rw [hcast]
      have hpow : (3 : ℚ) ^ k ≠ 0 := by positivity
      rw [div_pow] at h
      field_simp at h
      push_cast at h ⊢
      nlinarith [h]
    · simp at hn ⊢
      have : n + 1 = 0 := by exact_mod_cast hn
      omega

theorem two_steps {c : ℕ} (hc : 0 < c) :
    oddPred^[2] ((9 * c - 1 : ℕ) : ℚ) = 4 * c - 1 := by
  have hcast : ((9 * c - 1 : ℕ) : ℚ) = 9 * c - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]; push_cast; ring
  rw [hcast]
  show oddPred (oddPred (9 * (c : ℚ) - 1)) = 4 * c - 1
  unfold oddPred; ring

theorem six_steps_value {c : ℕ} (hc : 0 < c) :
    oddPred^[6] ((9 * c - 1 : ℕ) : ℚ) = 64 * c / 81 - 1 := by
  have hcast : ((9 * c - 1 : ℕ) : ℚ) = 9 * c - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]; push_cast; ring
  rw [hcast]
  have h := iterate_add_one 6 ((9 * (c : ℚ)) - 1)
  have hpow : (2 / 3 : ℚ) ^ 6 = 64 / 729 := by norm_num
  rw [hpow] at h
  linarith [h]

theorem six_steps_nat_iff {c : ℕ} (hc : 0 < c) :
    (∃ m : ℕ, oddPred^[6] ((9 * c - 1 : ℕ) : ℚ) = m) ↔ 81 ∣ c := by
  rw [exists_iterate_nat_iff]
  have h9 : (9 * c - 1) + 1 = 9 * c := by omega
  rw [h9]
  constructor
  · intro h
    norm_num at h
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by omega⟩
  · rintro ⟨t, rfl⟩
    use t
    norm_num
    ring

theorem six_steps_lt {c : ℕ} (hc : 0 < c) :
    oddPred^[6] ((9 * c - 1 : ℕ) : ℚ) < c := by
  rw [six_steps_value hc]
  have hpos : (0 : ℚ) < c := by exact_mod_cast hc
  linarith

theorem five_steps_value {c : ℕ} (hc : 0 < c) :
    oddPred^[5] ((9 * c - 1 : ℕ) : ℚ) = 32 * c / 27 - 1 := by
  have hcast : ((9 * c - 1 : ℕ) : ℚ) = 9 * c - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]; push_cast; ring
  rw [hcast]
  have h := iterate_add_one 5 ((9 * (c : ℚ)) - 1)
  have hpow : (2 / 3 : ℚ) ^ 5 = 32 / 243 := by norm_num
  rw [hpow] at h
  linarith [h]

/-- Five integral steps force `27 ∣ c`, hence the value is at least `c`. -/
theorem five_steps_ge_of_nat {c m : ℕ} (hc : 0 < c)
    (hm : oddPred^[5] ((9 * c - 1 : ℕ) : ℚ) = m) :
    (c : ℚ) ≤ oddPred^[5] ((9 * c - 1 : ℕ) : ℚ) := by
  have hdvd : 3 ^ 5 ∣ (9 * c - 1) + 1 :=
    (exists_iterate_nat_iff 5 (9 * c - 1)).mp ⟨m, hm⟩
  have h9 : (9 * c - 1) + 1 = 9 * c := by omega
  rw [h9] at hdvd
  norm_num at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hc27 : 27 ≤ c := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp at ht; omega
    · omega
  rw [five_steps_value hc]
  have h27 : (27 : ℚ) ≤ c := by exact_mod_cast hc27
  linarith

end OddPredAffine
