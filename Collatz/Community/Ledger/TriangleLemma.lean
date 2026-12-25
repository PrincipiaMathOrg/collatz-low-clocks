import Mathlib

/-!
Triangle lemma: multiplying by 9 keeps the top edge of a run of equal bits.

Chain: explicit tail of Tao's `chi_m` (bad cells of the dyadic renewal walk
become triangles with fixed right edge, n-df10a9fb43) -> t<0 tail of (G)
(n-88c35627fb) -> (FL) on extreme families -> (LM) (n-0612042719) ->
theta = 7/8 densities behind `Row314Ray40ThreeGates.open_steps_iff`.
This lemma proves no link by itself; TRI_log stays open.
-/

namespace TriangleLemma

lemma bit_true_iff (n j : ℕ) :
    Nat.testBit n j = true ↔ n / 2 ^ j % 2 = 1 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

lemma bit_false_iff (n j : ℕ) :
    Nat.testBit n j = false ↔ n / 2 ^ j % 2 = 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.mod_two_eq_zero_or_one]

/-- Bits at positions `j ≤ e + 1` are unchanged by adding a multiple of
`2 ^ (e + 2)`. -/
lemma bit_add_mul_pow (A B e j : ℕ) (hj : j ≤ e + 1) :
    Nat.testBit (A + B * 2 ^ (e + 2)) j = Nat.testBit A j := by
  have hdiv : (A + B * 2 ^ (e + 2)) / 2 ^ j
      = A / 2 ^ j + B * 2 ^ (e + 2 - j) := by
    have h1 : A + B * 2 ^ (e + 2)
        = A % 2 ^ j + 2 ^ j * (A / 2 ^ j + B * 2 ^ (e + 2 - j)) := by
      have hpow : 2 ^ (e + 2) = 2 ^ j * 2 ^ (e + 2 - j) := by
        rw [← pow_add]
        congr 1
        omega
      have hdm := Nat.div_add_mod A (2 ^ j)
      rw [hpow]
      linear_combination -hdm
    rw [h1, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
    simp [Nat.div_eq_of_lt (Nat.mod_lt A (by positivity : 0 < 2 ^ j))]
  have hbit : ∀ n : ℕ, Nat.testBit n j = decide (n / 2 ^ j % 2 = 1) := by
    intro n
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : n / 2 ^ j % 2 = 1 <;> simp [h]
  rw [hbit, hbit, hdiv]
  have heven : (B * 2 ^ (e + 2 - j)) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use B * 2 ^ (e + 1 - j)
    rw [show e + 2 - j = (e + 1 - j) + 1 by omega, pow_succ]
    ring
  simp [Nat.add_mod, heven]

theorem triangle_lemma (u s e : ℕ) (v : Bool) (hse : s + 3 ≤ e)
    (hrun : ∀ j, s ≤ j → j ≤ e → Nat.testBit u j = v)
    (htop : Nat.testBit u (e + 1) = !v) :
    (∀ j, s + 4 ≤ j → j ≤ e → Nat.testBit (9 * u) j = v) ∧
      Nat.testBit (9 * u) (e + 1) = !v := by
  set lo := u % 2 ^ s with hlo
  set mid := u / 2 ^ s with hmid
  have hlo_lt : lo < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hu_decomp : u = lo + 2 ^ s * mid := by
    rw [hlo, hmid]
    exact (Nat.mod_add_div u (2 ^ s)).symm
  -- The middle block modulo `2 ^ (e - s + 2)` is determined by the run.
  have hmid_mod : mid % 2 ^ (e - s + 2)
      = if v then 2 ^ (e - s + 1) - 1 else 2 ^ (e - s + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < e - s + 2
    · simp only [hj, Bool.true_and]
      have hbit : Nat.testBit mid j = Nat.testBit u (j + s) := by
        rw [hmid, Nat.testBit_div_two_pow]
      rw [hbit]
      by_cases hj2 : j ≤ e - s
      · have hjs : s ≤ j + s := by omega
        have hje : j + s ≤ e := by omega
        rw [hrun (j + s) hjs hje]
        cases v <;> simp [Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne]
        · -- v = false, j ≤ e - s: bit of 2^(e-s+1) at j is false
          rw [Nat.testBit_two_pow_of_ne (by omega : e - s + 1 ≠ j)]
        · -- v = true
          simp [Nat.testBit_two_pow_sub_one, hj2]
      · have hje : j = e - s + 1 := by omega
        subst hje
        have : e - s + 1 + s = e + 1 := by omega
        rw [this, htop]
        cases v <;> simp [Nat.testBit_two_pow_self, Nat.testBit_two_pow_sub_one]
    · simp [hj]
      cases v
      · simp only [Bool.false_eq_true, if_false]
        exact (Nat.testBit_eq_false_of_lt (calc
          2 ^ (e - s + 1) < 2 ^ (e - s + 2) := by
              apply Nat.pow_lt_pow_right (by norm_num) (by omega)
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)))
      · simp [Nat.testBit_two_pow_sub_one]
        omega
  obtain ⟨hi, hhi⟩ : ∃ hi, mid = (if v then 2 ^ (e - s + 1) - 1
      else 2 ^ (e - s + 1)) + 2 ^ (e - s + 2) * hi := by
    use mid / 2 ^ (e - s + 2)
    rw [← hmid_mod]
    exact (Nat.mod_add_div mid (2 ^ (e - s + 2))).symm
  -- Hence `9 * u = A + B * 2 ^ (e + 2)` with explicit `A` in each case.
  have hpow_s : 2 ^ s * 2 ^ (e - s + 1) = 2 ^ (e + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_s2 : 2 ^ s * 2 ^ (e - s + 2) = 2 ^ (e + 2) := by
    rw [← pow_add]
    congr 1
    omega
  cases v with
  | false =>
      have h9u : 9 * u = (9 * lo + 2 ^ (e + 1)) + (9 * hi + 4) * 2 ^ (e + 2) := by
        rw [hu_decomp, hhi]
        rw [if_neg (by decide)]
        have e1 : 2 ^ s * (2 ^ (e - s + 1) + 2 ^ (e - s + 2) * hi)
            = 2 ^ (e + 1) + 2 ^ (e + 2) * hi := by
          rw [mul_add, hpow_s]
          congr 1
          rw [← mul_assoc, hpow_s2]
        rw [e1]
        have e3 : 8 * 2 ^ (e + 1) = 4 * 2 ^ (e + 2) := by
          rw [pow_succ]; ring
        have e4 : (9 * hi + 4) * 2 ^ (e + 2)
            = 9 * (2 ^ (e + 2) * hi) + 4 * 2 ^ (e + 2) := by ring
        rw [e4]
        omega
      constructor
      · intro j hj1 hj2
        rw [h9u, bit_add_mul_pow _ _ e j (by omega)]
        rw [bit_false_iff]
        have hdiv : (9 * lo + 2 ^ (e + 1)) / 2 ^ j = 2 ^ (e + 1 - j) := by
          have hlt : 9 * lo < 2 ^ j := by
            calc 9 * lo < 9 * 2 ^ s := by
                  omega
              _ < 16 * 2 ^ s := by
                  have : 0 < 2 ^ s := by positivity
                  nlinarith
              _ = 2 ^ (s + 4) := by rw [pow_add]; norm_num; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          have heq : 9 * lo + 2 ^ (e + 1) = 9 * lo + 2 ^ j * 2 ^ (e + 1 - j) := by
            congr 1
            rw [← pow_add]
            congr 1
            omega
          rw [heq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j),
            Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
        apply Nat.mod_eq_zero_of_dvd
        use 2 ^ (e - j)
        rw [show e + 1 - j = (e - j) + 1 by omega, pow_succ]
        ring
      · rw [h9u, bit_add_mul_pow _ _ e (e + 1) (by omega)]
        simp only [Bool.not_false]
        rw [bit_true_iff]
        have hlt : 9 * lo < 2 ^ (e + 1) := by
          calc 9 * lo < 9 * 2 ^ s := by omega
            _ < 16 * 2 ^ s := by
                have : 0 < 2 ^ s := by positivity
                nlinarith
            _ = 2 ^ (s + 4) := by rw [pow_add]; norm_num; ring
            _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hdiv : (9 * lo + 2 ^ (e + 1)) / 2 ^ (e + 1) = 1 := by
          have heq : 9 * lo + 2 ^ (e + 1) = 9 * lo + 2 ^ (e + 1) * 1 := by ring
          rw [heq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (e + 1))]
          simp [Nat.div_eq_of_lt hlt]
        rw [hdiv]
  | true =>
      set t := 2 ^ s - lo with ht
      have ht_pos : 0 < t := by omega
      have ht_le : t ≤ 2 ^ s := by omega
      have h9t_lt : 9 * t < 2 ^ (s + 4) := by
        calc 9 * t ≤ 9 * 2 ^ s := Nat.mul_le_mul_left 9 ht_le
          _ < 16 * 2 ^ s := by
              have : 0 < 2 ^ s := by positivity
              nlinarith
          _ = 2 ^ (s + 4) := by rw [pow_add]; norm_num; ring
      have hA_pos : 9 * t < 2 ^ (e + 1) := by
        calc 9 * t < 2 ^ (s + 4) := h9t_lt
          _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h9u : 9 * u = (2 ^ (e + 1) - 9 * t) + (9 * hi + 4) * 2 ^ (e + 2) := by
        rw [hu_decomp, hhi]
        rw [if_pos rfl]
        have e1 : 2 ^ s * (2 ^ (e - s + 1) - 1 + 2 ^ (e - s + 2) * hi)
            = 2 ^ (e + 1) - 2 ^ s + 2 ^ (e + 2) * hi := by
          have hle : 1 ≤ 2 ^ (e - s + 1) := Nat.one_le_two_pow
          rw [mul_add, Nat.mul_sub, hpow_s]
          congr 1
          · simp
          · rw [← mul_assoc, hpow_s2]
        rw [e1]
        have e3 : 8 * 2 ^ (e + 1) = 4 * 2 ^ (e + 2) := by
          rw [pow_succ]; ring
        have ht_eq : t + lo = 2 ^ s := by omega
        have hle1 : 2 ^ s ≤ 2 ^ (e + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have e4 : (9 * hi + 4) * 2 ^ (e + 2)
            = 9 * (2 ^ (e + 2) * hi) + 4 * 2 ^ (e + 2) := by ring
        rw [e4]
        omega
      constructor
      · intro j hj1 hj2
        rw [h9u, bit_add_mul_pow _ _ e j (by omega)]
        rw [bit_true_iff]
        have h9t_j : 9 * t < 2 ^ j :=
          lt_of_lt_of_le h9t_lt (Nat.pow_le_pow_right (by norm_num) hj1)
        have hdiv : (2 ^ (e + 1) - 9 * t) / 2 ^ j = 2 ^ (e + 1 - j) - 1 := by
          have heq : 2 ^ (e + 1) - 9 * t
              = (2 ^ j - 9 * t) + 2 ^ j * (2 ^ (e + 1 - j) - 1) := by
            have h1 : 2 ^ (e + 1) = 2 ^ j * 2 ^ (e + 1 - j) := by
              rw [← pow_add]
              congr 1
              omega
            have h3 : 2 ^ j * (2 ^ (e + 1 - j) - 1) = 2 ^ (e + 1) - 2 ^ j := by
              rw [Nat.mul_sub, ← h1]
              simp
            have hposj : 0 < 2 ^ j := by positivity
            have hle_j : 2 ^ j ≤ 2 ^ (e + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            calc 2 ^ (e + 1) - 9 * t
                = (2 ^ (e + 1) - 2 ^ j) + (2 ^ j - 9 * t) := by omega
              _ = (2 ^ j - 9 * t) + 2 ^ j * (2 ^ (e + 1 - j) - 1) := by
                  rw [h3]; omega
          rw [heq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
          simp [Nat.div_eq_of_lt (by omega : 2 ^ j - 9 * t < 2 ^ j)]
        rw [hdiv]
        have hk : 1 ≤ e + 1 - j := by omega
        have : 2 ^ (e + 1 - j) % 2 = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          use 2 ^ (e - j)
          rw [show e + 1 - j = (e - j) + 1 by omega, pow_succ]
          ring
        have hpos : 0 < 2 ^ (e + 1 - j) := by positivity
        omega
      · rw [h9u, bit_add_mul_pow _ _ e (e + 1) (by omega)]
        simp only [Bool.not_true]
        rw [bit_false_iff]
        have hlt : 2 ^ (e + 1) - 9 * t < 2 ^ (e + 1) := by
          have : 0 < 9 * t := by positivity
          omega
        simp [Nat.div_eq_of_lt hlt]

end TriangleLemma
