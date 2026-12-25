import Collatz.Community.Ledger.InverseMultiplierBarrierCore

-- All-shifts signed-word test (concrete core): the rep
-- recursion, mod-3 lemma, sibling criterion, safety after a 1,
-- and bounds. StepOnS receipts and unbounded-clock
-- identification are explicit caller hypotheses, NOT claimed.
-- Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.SignedWordRepCore

/-- Signed-word representatives. -/
def rep : ℕ → Set ℤ
  | 0 => {1, 5, 7, 10}
  | t + 1 => rep t ∪ {x | ∃ e ∈ rep t, x = 3 * e - 2 ^ t}

theorem rep_succ (t : ℕ) :
    rep (t + 1) = rep t ∪ {x | ∃ e ∈ rep t, x = 3 * e - 2 ^ t} := rfl

/-- (b) Monotonicity. -/
theorem rep_subset_succ (t : ℕ) : rep t ⊆ rep (t + 1) := by
  rw [rep_succ]; exact Set.subset_union_left

theorem not_dvd_two_pow (t : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ t := by
  intro h
  have h1 : (3 : ℤ) ∣ 2 ^ t := h
  have h2 : (3 : ℕ) ∣ 2 ^ t := by exact_mod_cast h1
  have h3 : Nat.Prime 3 := by norm_num
  have h4 := (Nat.Prime.dvd_of_dvd_pow h3 h2)
  norm_num at h4

/-- (a) No representative is divisible by 3. -/
theorem not_dvd_three (t : ℕ) : ∀ e ∈ rep t, ¬ (3 : ℤ) ∣ e := by
  induction t with
  | zero =>
      intro e he
      simp only [rep, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
  | succ t ih =>
      intro e he
      rw [rep_succ] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact ih e he
      · intro hdvd
        have h1 : (3 : ℤ) ∣ 2 ^ t := by
          have := dvd_sub hdvd (dvd_mul_right 3 e')
          simpa using this
        exact not_dvd_two_pow t h1

/-- (c1) Sibling criterion, first part. -/
theorem sibling_first {t : ℕ} {d : ℤ} (hd : d ∉ rep t) :
    (3 * d - 2 ^ t ∈ rep (t + 1)) ↔ (3 * d - 2 ^ t ∈ rep t) := by
  constructor
  · intro h
    rw [rep_succ] at h
    rcases h with h | ⟨e, he, hEq⟩
    · exact h
    · exfalso; apply hd
      have : d = e := by linarith
      rw [this]; exact he
  · intro h
    exact rep_subset_succ t h

/-- (c2) Sibling criterion, second part. -/
theorem sibling_second {t : ℕ} {d : ℤ} (hd : d ∉ rep t) :
    (d ∈ rep (t + 1)) ↔
      ((3 : ℤ) ∣ d + 2 ^ t ∧ (d + 2 ^ t) / 3 ∈ rep t) := by
  constructor
  · intro h
    rw [rep_succ] at h
    rcases h with h | ⟨e, he, rfl⟩
    · exact absurd h hd
    · constructor
      · use e; ring
      · have hEq : (3 * e - 2 ^ t + 2 ^ t) / 3 = e := by
          rw [show 3 * e - 2 ^ t + 2 ^ t = 3 * e by ring]
          exact Int.mul_ediv_cancel_left e (by norm_num)
        rw [hEq]; exact he
  · rintro ⟨hdvd, hmem⟩
    obtain ⟨e, he⟩ := hdvd
    have hd_eq : d = 3 * e - 2 ^ t := by linarith
    have he_mem : e ∈ rep t := by
      have hEq : (d + 2 ^ t) / 3 = e := by
        rw [he]; exact Int.mul_ediv_cancel_left e (by norm_num)
      rw [hEq] at hmem; exact hmem
    rw [rep_succ]
    right
    exact ⟨e, he_mem, hd_eq⟩

/-- (d) A 0 after a 1 is safe. -/
theorem zero_after_one_safe {t : ℕ} {d d' : ℤ}
    (hd' : ¬ (3 : ℤ) ∣ d') (hd : d = 3 * d' - 2 ^ t) :
    ¬ (3 : ℤ) ∣ d + 2 ^ (t + 1) := by
  intro hdvd
  have h1 : d + 2 ^ (t + 1) = 3 * d' + 2 ^ t := by
    rw [hd]; ring
  rw [h1] at hdvd
  have h2 : (3 : ℤ) ∣ 2 ^ t := by
    have := dvd_sub hdvd (dvd_mul_right 3 d')
    simpa using this
  exact not_dvd_two_pow t h2

/-- Auxiliary bounds for t ≥ 1. -/
theorem rep_bounds_aux : ∀ t, 1 ≤ t → ∀ e ∈ rep t,
    3 * 2 ^ t - 3 ^ t ≤ 3 * e ∧ e ≤ 9 * 3 ^ t + 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
      intro e he
      have he1 : e ∈ rep 0 ∨ ∃ e' ∈ rep 0, e = 3 * e' - 2 ^ 0 := he
      rcases he1 with he1 | ⟨e', he', rfl⟩
      · simp only [rep, Set.mem_insert_iff, Set.mem_singleton_iff] at he1
        rcases he1 with rfl | rfl | rfl | rfl <;> norm_num
      · simp only [rep, Set.mem_insert_iff, Set.mem_singleton_iff] at he'
        rcases he' with rfl | rfl | rfl | rfl <;> norm_num
  | succ t ht ih =>
      intro e he
      rw [rep_succ] at he
      have h2 : (2 : ℤ) ^ (t + 1) = 2 * 2 ^ t := by ring
      have h3 : (3 : ℤ) ^ (t + 1) = 3 * 3 ^ t := by ring
      have hle : 3 * (2 : ℤ) ^ t ≤ 2 * 3 ^ t := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
        have h2s : (2 : ℤ) ^ (1 + s) = 2 * 2 ^ s := by ring
        have h3s : (3 : ℤ) ^ (1 + s) = 3 * 3 ^ s := by ring
        rw [h2s, h3s]
        have hpow : (2 : ℤ) ^ s ≤ 3 ^ s :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) s
        nlinarith
      rcases he with he | ⟨e', he', rfl⟩
      · obtain ⟨hlo, hhi⟩ := ih e he
        constructor <;> nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) t,
          pow_pos (show (0:ℤ) < 3 by norm_num) t]
      · obtain ⟨hlo, hhi⟩ := ih e' he'
        constructor <;> nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) t,
          pow_pos (show (0:ℤ) < 3 by norm_num) t]

/-- (e) Bounds for t ≥ 3. -/
theorem rep_bounds {t : ℕ} (ht : 3 ≤ t) : ∀ e ∈ rep t,
    2 ^ t - 3 ^ (t - 1) ≤ e ∧ e ≤ 9 * 3 ^ t + 2 ^ t := by
  intro e he
  obtain ⟨hlo, hhi⟩ := rep_bounds_aux t (by omega) e he
  refine ⟨?_, hhi⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h2 : (2 : ℤ) ^ (3 + s) = 8 * 2 ^ s := by ring
  have h3 : (3 : ℤ) ^ (3 + s) = 27 * 3 ^ s := by ring
  have h3' : (3 : ℤ) ^ (3 + s - 1) = 9 * 3 ^ s := by
    have : 3 + s - 1 = s + 2 := by omega
    rw [this]; ring
  rw [h2] at hlo
  rw [h2, h3']
  nlinarith [h3, pow_pos (show (0:ℤ) < 3 by norm_num) s]

end CollatzConjecture.SignedWordRepCore
