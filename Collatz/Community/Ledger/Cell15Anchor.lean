import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Cell-15 anchor: powers of 4 modulo `3^(J+1)` and the anchor `(4^j - 1)/3`

Anchor half of n-68269237ea (part lean-738700e3ffb0), on the landed
`CollatzConjecture.shortcutStep` (`Collatz.Ledger.MixedResiduesMore`).

* `pow_three_pow`: `4^(3^J) = 1 + 3^(J+1) u` with `3 ∤ u` (valuation exactly `J+1`);
  `val_exact`: `3^(J+2) ∤ 4^(3^J) - 1`.
* `four_pow_modEq_one_iff`: `4^j ≡ 1 [MOD 3^(J+1)] ↔ 3^J ∣ j` (the order of `4` is `3^J`).
* `four_pow_mod_three`: every power of `4` is `1 mod 3`; `hensel`: conversely every class
  `3A+1` is hit by some `4^j0` with `j0 < 3^J` (so the powers of `4` are exactly the units
  `≡ 1 mod 3`).
* `anchor_exists J A N`: some `j ≥ max N 1` has `4^j ≡ 3A+1 [MOD 3^(J+1)]`, and
  `y = (4^j-1)/3 = A + 3^J t` is positive, odd, and `shortcutStep^[2j] y = 1`.
* `modulus_insufficient`: the congruence modulo `3^J` alone does not pin `y mod 3^J`.
-/

namespace CollatzConjecture.Cell15Anchor

/-! ### Exact 3-adic valuation of `4^(3^J) - 1` -/

theorem pow_three_pow (J : ℕ) :
    ∃ u : ℤ, (4 : ℤ) ^ (3 ^ J) = 1 + 3 ^ (J + 1) * u ∧ ¬ (3 : ℤ) ∣ u := by
  induction J with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ J ih =>
    obtain ⟨u, hu, hu3⟩ := ih
    refine ⟨u + 3 ^ (J + 1) * u ^ 2 + 3 ^ (2 * J + 1) * u ^ 3, ?_, ?_⟩
    · have e : (4 : ℤ) ^ (3 ^ (J + 1)) = ((4 : ℤ) ^ (3 ^ J)) ^ 3 := by
        rw [← pow_mul, ← pow_succ]
      rw [e, hu]
      ring
    · intro h
      apply hu3
      have e : u = (u + 3 ^ (J + 1) * u ^ 2 + 3 ^ (2 * J + 1) * u ^ 3)
          - 3 * (3 ^ J * u ^ 2 + 3 ^ (2 * J) * u ^ 3) := by ring
      rw [e]
      exact dvd_sub h (dvd_mul_right 3 _)

/-- The valuation is exactly `J+1`. -/
theorem val_exact (J : ℕ) : ¬ (3 : ℤ) ^ (J + 2) ∣ (4 : ℤ) ^ (3 ^ J) - 1 := by
  obtain ⟨u, hu, hu3⟩ := pow_three_pow J
  intro h
  apply hu3
  have e1 : (4 : ℤ) ^ (3 ^ J) - 1 = 3 ^ (J + 1) * u := by rw [hu]; ring
  have e2 : (3 : ℤ) ^ (J + 2) = 3 ^ (J + 1) * 3 := by ring
  rw [e1, e2] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp h

/-! ### Period and order -/

theorem four_pow_period_int (J q : ℕ) : (3 : ℤ) ^ (J + 1) ∣ (4 : ℤ) ^ (3 ^ J * q) - 1 := by
  obtain ⟨u, hu, -⟩ := pow_three_pow J
  have h1 : (3 : ℤ) ^ (J + 1) ∣ (4 : ℤ) ^ (3 ^ J) - 1 := ⟨u, by rw [hu]; ring⟩
  have h2 : (4 : ℤ) ^ (3 ^ J) - 1 ∣ ((4 : ℤ) ^ (3 ^ J)) ^ q - 1 ^ q :=
    sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, ← pow_mul] at h2
  exact dvd_trans h1 h2

/-- `(1+x)^q ≡ 1 + q x (mod x^2)`. -/
theorem binom_dvd (x : ℤ) (q : ℕ) : x ^ 2 ∣ (1 + x) ^ q - 1 - (q : ℤ) * x := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(1 + x) * c + q, by push_cast; linear_combination (1 + x) * hc⟩

theorem prime_three_int : Prime (3 : ℤ) := by
  first
  | exact Int.prime_three
  | exact Nat.prime_iff_prime_int.mp Nat.prime_three

/-- If `3^(J+1) ∣ 4^j - 1` then `3^J ∣ j`. -/
theorem dvd_of_four_pow (J : ℕ) : ∀ j : ℕ, (3 : ℤ) ^ (J + 1) ∣ (4 : ℤ) ^ j - 1 → 3 ^ J ∣ j := by
  induction J with
  | zero => intro j _; rw [pow_zero]; exact one_dvd j
  | succ J ih =>
    intro j h
    have h' : (3 : ℤ) ^ (J + 1) ∣ (4 : ℤ) ^ j - 1 :=
      dvd_trans (pow_dvd_pow (3 : ℤ) (by omega)) h
    obtain ⟨q, hq⟩ := ih j h'
    obtain ⟨u, hu, hu3⟩ := pow_three_pow J
    have hx2 : (3 : ℤ) ^ (J + 1 + 1) ∣ (3 ^ (J + 1) * u) ^ 2 := ⟨3 ^ J * u ^ 2, by ring⟩
    have hb := binom_dvd (3 ^ (J + 1) * u) q
    have h4 : (4 : ℤ) ^ j = (1 + 3 ^ (J + 1) * u) ^ q := by rw [hq, pow_mul, hu]
    have hqx : (3 : ℤ) ^ (J + 1 + 1) ∣ (q : ℤ) * (3 ^ (J + 1) * u) := by
      have e : (q : ℤ) * (3 ^ (J + 1) * u)
          = ((4 : ℤ) ^ j - 1) - ((1 + 3 ^ (J + 1) * u) ^ q - 1 - (q : ℤ) * (3 ^ (J + 1) * u)) := by
        rw [h4]; ring
      rw [e]
      exact dvd_sub h (dvd_trans hx2 hb)
    have h3 : (3 : ℤ) ∣ (q : ℤ) * u := by
      have e : (q : ℤ) * (3 ^ (J + 1) * u) = 3 ^ (J + 1) * ((q : ℤ) * u) := by ring
      have e2 : (3 : ℤ) ^ (J + 1 + 1) = 3 ^ (J + 1) * 3 := pow_succ _ _
      rw [e, e2] at hqx
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp hqx
    have h3q : (3 : ℤ) ∣ (q : ℤ) := by
      rcases prime_three_int.dvd_or_dvd h3 with hh | hh
      · exact hh
      · exact absurd hh hu3
    have h3n : 3 ∣ q := by exact_mod_cast h3q
    obtain ⟨r, hr⟩ := h3n
    exact ⟨r, by rw [hq, hr]; ring⟩

/-- The order of `4` modulo `3^(J+1)` is exactly `3^J`. -/
theorem four_pow_modEq_one_iff (J j : ℕ) :
    Nat.ModEq (3 ^ (J + 1)) (4 ^ j) 1 ↔ 3 ^ J ∣ j := by
  constructor
  · intro h
    have hd := (Nat.modEq_iff_dvd.mp h)
    push_cast at hd
    apply dvd_of_four_pow J j
    rw [dvd_sub_comm]
    exact hd
  · rintro ⟨q, rfl⟩
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [dvd_sub_comm]
    exact four_pow_period_int J q

/-! ### Every class `≡ 1 mod 3` is a power of `4` (digit lifting) -/

theorem four_pow_mod_three (j : ℕ) : 4 ^ j % 3 = 1 := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem hensel_int (J : ℕ) :
    ∀ A : ℤ, ∃ j : ℕ, j < 3 ^ J ∧ (3 : ℤ) ^ (J + 1) ∣ (4 : ℤ) ^ j - (3 * A + 1) := by
  induction J with
  | zero => intro A; exact ⟨0, by norm_num, ⟨-A, by ring⟩⟩
  | succ J ih =>
    intro A
    obtain ⟨j0, hj0, k, hk⟩ := ih A
    obtain ⟨u, hu, hu3⟩ := pow_three_pow J
    have h41 : (3 : ℤ) ∣ (4 : ℤ) ^ j0 - 1 := by
      have h := sub_dvd_pow_sub_pow (4 : ℤ) 1 j0
      rw [one_pow, show (4 : ℤ) - 1 = 3 by norm_num] at h
      exact h
    obtain ⟨m, hm⟩ := h41
    have hw : ¬ (3 : ℤ) ∣ u * (4 : ℤ) ^ j0 := by
      intro h
      apply hu3
      have e : u * (4 : ℤ) ^ j0 = u + 3 * (u * m) := by linear_combination u * hm
      rw [e] at h
      generalize u * m = X at h
      omega
    have tri : (3 : ℤ) ∣ k ∨ (3 : ℤ) ∣ k + u * (4 : ℤ) ^ j0 ∨
        (3 : ℤ) ∣ k + 2 * (u * (4 : ℤ) ^ j0) := by
      generalize u * (4 : ℤ) ^ j0 = w at hw ⊢
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hw3 : w % 3 = 1 ∨ w % 3 = 2 := by omega
      rcases hk3 with h | h | h <;> rcases hw3 with h' | h' <;> omega
    have hpow : 3 ^ (J + 1) = 3 ^ J * 3 := pow_succ 3 J
    rcases tri with h0 | h1 | h2
    · obtain ⟨q, hq⟩ := h0
      refine ⟨j0, by rw [hpow]; omega, ⟨q, ?_⟩⟩
      linear_combination hk + 3 ^ (J + 1) * hq
    · obtain ⟨q, hq⟩ := h1
      refine ⟨j0 + 3 ^ J, by rw [hpow]; omega, ⟨q, ?_⟩⟩
      have e : (4 : ℤ) ^ (j0 + 3 ^ J) = 4 ^ j0 * (4 : ℤ) ^ (3 ^ J) := pow_add _ _ _
      rw [e, hu]
      linear_combination hk + 3 ^ (J + 1) * hq
    · obtain ⟨q, hq⟩ := h2
      refine ⟨j0 + 3 ^ J * 2, by rw [hpow]; omega, ⟨q + 3 ^ J * u ^ 2 * 4 ^ j0, ?_⟩⟩
      have e : (4 : ℤ) ^ (j0 + 3 ^ J * 2) = 4 ^ j0 * ((4 : ℤ) ^ (3 ^ J)) ^ 2 := by
        rw [pow_add, pow_mul]
      rw [e, hu]
      linear_combination hk + 3 ^ (J + 1) * hq

/-- Hensel/anchor residue: some `j0 < 3^J` has `4^j0 ≡ 3A+1 [MOD 3^(J+1)]`. -/
theorem hensel (J A : ℕ) : ∃ j0, j0 < 3 ^ J ∧ Nat.ModEq (3 ^ (J + 1)) (4 ^ j0) (3 * A + 1) := by
  obtain ⟨j0, hj, hd⟩ := hensel_int J (A : ℤ)
  refine ⟨j0, hj, ?_⟩
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [dvd_sub_comm]
  exact hd

/-! ### The anchor -/

theorem three_mul_le_four_pow (j : ℕ) : 3 * j + 1 ≤ 4 ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem four_pow_eq (j : ℕ) : 4 ^ j = 3 * ((4 ^ j - 1) / 3) + 1 := by
  have h1 := four_pow_mod_three j
  have h2 : 0 < 4 ^ j := by positivity
  omega

theorem halve (n : ℕ) : shortcutStep^[n] (2 ^ n) = 1 := by
  induction n with
  | zero => first | rfl | simp
  | succ k ih =>
    show shortcutStep^[k] (shortcutStep (2 ^ (k + 1))) = 1
    have he : Even (2 ^ (k + 1)) := by
      rw [Nat.even_iff, pow_succ]; omega
    have hs : shortcutStep (2 ^ (k + 1)) = 2 ^ k := by
      show (if Even (2 ^ (k + 1)) then 2 ^ (k + 1) / 2 else (3 * 2 ^ (k + 1) + 1) / 2) = 2 ^ k
      rw [if_pos he, pow_succ]
      omega
    rw [hs]
    exact ih

/-- `T^[2j] ((4^j-1)/3) = 1` for `j ≥ 1`. -/
theorem anchor_iterate (j : ℕ) (hj : 1 ≤ j) : shortcutStep^[2 * j] ((4 ^ j - 1) / 3) = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * j = n + 1 := ⟨2 * j - 1, by omega⟩
  have hX : (4 : ℕ) ^ j = 2 ^ (n + 1) := by
    rw [← hn, pow_mul]
    norm_num
  have hy := four_pow_eq j
  have h2 : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
  have hodd : ¬ Even ((4 ^ j - 1) / 3) := by
    rw [Nat.even_iff]
    omega
  rw [hn]
  show shortcutStep^[n] (shortcutStep ((4 ^ j - 1) / 3)) = 1
  have hs : shortcutStep ((4 ^ j - 1) / 3) = 2 ^ n := by
    show (if Even ((4 ^ j - 1) / 3) then (4 ^ j - 1) / 3 / 2
      else (3 * ((4 ^ j - 1) / 3) + 1) / 2) = 2 ^ n
    rw [if_neg hodd, ← hy, hX, pow_succ]
    omega
  rw [hs]
  exact halve n

/-- **Anchor.** `j ≥ max N 1`, `4^j ≡ 3A+1 [MOD 3^(J+1)]`, `y = (4^j-1)/3 = A + 3^J t`
positive, odd, and `shortcutStep^[2j] y = 1`. -/
theorem anchor_exists (J A N : ℕ) :
    ∃ j t : ℕ, max N 1 ≤ j ∧ Nat.ModEq (3 ^ (J + 1)) (4 ^ j) (3 * A + 1) ∧
      (4 ^ j - 1) / 3 = A + 3 ^ J * t ∧ 0 < (4 ^ j - 1) / 3 ∧ Odd ((4 ^ j - 1) / 3) ∧
      shortcutStep^[2 * j] ((4 ^ j - 1) / 3) = 1 := by
  obtain ⟨j0, -, hd⟩ := hensel_int J (A : ℤ)
  obtain ⟨m, hm⟩ : ∃ m, m = max N A + 1 := ⟨_, rfl⟩
  have hmA : A + 1 ≤ m := by have := le_max_right N A; omega
  have hmN : N + 1 ≤ m := by have := le_max_left N A; omega
  obtain ⟨j, hj⟩ : ∃ j, j = j0 + 3 ^ J * m := ⟨_, rfl⟩
  have hpow0 : 0 < 3 ^ J := by positivity
  have hmj : 1 * m ≤ 3 ^ J * m := Nat.mul_le_mul (by omega) le_rfl
  have hjge : m ≤ j := by omega
  have hmod : Nat.ModEq (3 ^ (J + 1)) (4 ^ j) (3 * A + 1) := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    have hp := four_pow_period_int J m
    have e : (3 * (A : ℤ) + 1) - (4 : ℤ) ^ j
        = -((4 : ℤ) ^ j0 * ((4 : ℤ) ^ (3 ^ J * m) - 1) + ((4 : ℤ) ^ j0 - (3 * (A : ℤ) + 1))) := by
      rw [hj, pow_add]; ring
    rw [e, dvd_neg]
    exact dvd_add (dvd_mul_of_dvd_right hp _) hd
  have hy := four_pow_eq j
  have hlow := three_mul_le_four_pow j
  have hyA : A ≤ (4 ^ j - 1) / 3 := by omega
  have hmodY : Nat.ModEq (3 ^ J) A ((4 ^ j - 1) / 3) := by
    have h1 : Nat.ModEq (3 ^ (J + 1)) (3 * ((4 ^ j - 1) / 3) + 1) (3 * A + 1) := by
      rw [← hy]; exact hmod
    have h2 : Nat.ModEq (3 ^ (J + 1)) (3 * ((4 ^ j - 1) / 3)) (3 * A) :=
      Nat.ModEq.add_right_cancel' 1 h1
    have h3 : Nat.ModEq (3 * 3 ^ J) (3 * ((4 ^ j - 1) / 3)) (3 * A) := by
      rw [show 3 * 3 ^ J = 3 ^ (J + 1) by ring]; exact h2
    exact (Nat.ModEq.mul_left_cancel' (by norm_num) h3).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hyA).mp hmodY
  have h4even : 4 ^ j % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [hk, pow_succ]; omega
  refine ⟨j, t, max_le (by omega) (by omega), hmod, ?_, by omega,
    Nat.odd_iff.mpr (by omega), anchor_iterate j (by omega)⟩
  generalize 3 ^ J * t = Z at ht ⊢
  omega

/-- Modulus `3^J` is insufficient: `J = 1, A = 1, j = 0` satisfies `4^j ≡ 3A+1 [MOD 3^J]`
but `(4^j-1)/3 = 0 ≢ A [MOD 3^J]`. -/
theorem modulus_insufficient :
    Nat.ModEq (3 ^ 1) (4 ^ 0) (3 * 1 + 1) ∧ ¬ Nat.ModEq (3 ^ 1) ((4 ^ 0 - 1) / 3) 1 := by
  first
  | decide
  | (unfold Nat.ModEq; norm_num)

end CollatzConjecture.Cell15Anchor

#print axioms CollatzConjecture.Cell15Anchor.pow_three_pow
#print axioms CollatzConjecture.Cell15Anchor.four_pow_modEq_one_iff
#print axioms CollatzConjecture.Cell15Anchor.hensel
#print axioms CollatzConjecture.Cell15Anchor.anchor_exists
#print axioms CollatzConjecture.Cell15Anchor.modulus_insufficient
