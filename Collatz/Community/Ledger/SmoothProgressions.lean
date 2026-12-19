import Mathlib
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.ParadoxicalSequences

/-! # Arithmetic progressions with a 2-3-smooth difference are sufficient sets

A set `S` of starts is *sufficient* when `∀ n ∈ S, ReachesOne n` implies the conjecture.
P. Andaloro (*On total stopping times under 3x+1 iteration*, Fibonacci Quart. 38 (2000)) showed
that `1 + 16 ℕ` is sufficient and asked about `1 + 2^n ℕ`; K. M. Monks (*The sufficiency of
arithmetic progressions for the 3x+1 conjecture*, Proc. AMS 134 (2006)) proved that every
arithmetic progression is sufficient. This file proves the case of a difference `2^a 3^b`:

* `smooth_progression_sufficient`: for `A ≥ 1`, if every `A + 2^a 3^b v` reaches `1`, every
  positive start does.
* `residue_class_sufficient`: the same for a residue class modulo `2^a 3^b`.
* `one_add_two_pow_sufficient`: Andaloro's classes `1 + 2^a ℕ`.

Proof. Let `x` be any start; one of its iterates is prime to `3`, so assume `3 ∤ x`. Follow `A`
for `k ≥ a` steps, with `q ≥ 1` odd steps among them, to `t = T^k A`, which is prime to `3`
(`not_three_dvd_iterate`). As `2` is a primitive root modulo every power of `3`
(`exists_two_pow_mul_eq`), `2^j x = t + 3^(q+b) v` for some `j`, `v`. The affine form of `T^k`
on a class modulo `2^k` (`shortcutIterate_add_two_pow_mul`) gives
`T^k (A + 2^k 3^b v) = t + 3^(q+b) v = 2^j x`, and `2^j x` falls to `x` in `j` steps.
-/

namespace CollatzConjecture.SmoothProgressions

open CollatzConjecture

/-! ## `2` is a primitive root modulo powers of `3` -/

/-- `4^(3^n) = 1 + 3^(n+1) c` with `c ≡ 1 (mod 3)`. -/
theorem four_pow_three_pow (n : ℕ) :
    ∃ c : ℕ, 4 ^ 3 ^ n = 1 + 3 ^ (n + 1) * c ∧ c % 3 = 1 := by
  induction n with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc, hc3⟩ := ih
    refine ⟨c + 3 * (3 ^ n * c ^ 2 + (3 ^ n) ^ 2 * c ^ 3), ?_, ?_⟩
    · have e : (4 : ℕ) ^ 3 ^ (n + 1) = (4 ^ 3 ^ n) ^ 3 := by
        rw [← pow_mul, pow_succ]
      rw [e, hc]
      ring
    · rw [Nat.add_mul_mod_self_left]
      exact hc3

/-- Powers of `4^(3^n)` to first order modulo `3^(n+2)`. -/
theorem four_pow_mul (n c : ℕ) (hc : 4 ^ 3 ^ n = 1 + 3 ^ (n + 1) * c) (i : ℕ) :
    ∃ d : ℕ, 4 ^ (3 ^ n * i) = 1 + 3 ^ (n + 1) * (i * c) + 3 ^ (n + 2) * d := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 3 ^ n * (i * c ^ 2) + 3 ^ (n + 1) * (d * c), ?_⟩
    have e : (4 : ℕ) ^ (3 ^ n * (i + 1)) = 4 ^ (3 ^ n * i) * 4 ^ 3 ^ n := by
      rw [← pow_add, mul_add, mul_one]
    rw [e, hd, hc]
    ring

/-- For `u`, `t` prime to `3`, some `2^j u` is congruent to `t` modulo `3^(n+1)`. -/
theorem exists_two_pow_mul_sub (n : ℕ) : ∀ u t : ℕ, u % 3 ≠ 0 → t % 3 ≠ 0 →
    ∃ (j : ℕ) (s : ℤ), (2 : ℤ) ^ j * (u : ℤ) - (t : ℤ) = 3 ^ (n + 1) * s := by
  induction n with
  | zero =>
    intro u t hu ht
    by_cases h : u % 3 = t % 3
    · refine ⟨0, ((u : ℤ) - t) / 3, ?_⟩
      simp only [pow_zero, zero_add, pow_one, one_mul]
      omega
    · have h' : (u % 3 = 1 ∧ t % 3 = 2) ∨ (u % 3 = 2 ∧ t % 3 = 1) := by omega
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨1, 2 * ((u / 3 : ℕ) : ℤ) - ((t / 3 : ℕ) : ℤ), ?_⟩
        simp only [zero_add, pow_one]
        omega
      · refine ⟨1, 2 * ((u / 3 : ℕ) : ℤ) - ((t / 3 : ℕ) : ℤ) + 1, ?_⟩
        simp only [zero_add, pow_one]
        omega
  | succ n ih =>
    intro u t hu ht
    obtain ⟨j, s, hs⟩ := ih u t hu ht
    obtain ⟨c, hc, hc3⟩ := four_pow_three_pow n
    have hw : (c * t) % 3 = 1 ∨ (c * t) % 3 = 2 := by
      rw [Nat.mul_mod, hc3]
      omega
    obtain ⟨i, m, hm⟩ : ∃ (i : ℕ) (m : ℤ), s + (i : ℤ) * ((c * t : ℕ) : ℤ) = 3 * m := by
      generalize c * t = w at hw ⊢
      have h3 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hw with hw | hw <;> rcases h3 with h3 | h3 | h3
      · exact ⟨0, (s + (0 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨2, (s + (2 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨1, (s + (1 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨0, (s + (0 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨1, (s + (1 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨2, (s + (2 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
    obtain ⟨d, hd⟩ := four_pow_mul n c hc i
    have h4 : (2 : ℤ) ^ (2 * (3 ^ n * i)) =
        1 + 3 ^ (n + 1) * ((i : ℤ) * (c : ℤ)) + 3 ^ (n + 2) * (d : ℤ) := by
      have e : (2 : ℤ) ^ (2 * (3 ^ n * i)) = ((4 ^ (3 ^ n * i) : ℕ) : ℤ) := by
        rw [pow_mul]
        norm_num
      rw [e, hd]
      first | (push_cast; ring) | push_cast
    have hp : (2 : ℤ) ^ (j + 2 * (3 ^ n * i)) = 2 ^ j * 2 ^ (2 * (3 ^ n * i)) := pow_add _ _ _
    push_cast at hm
    refine ⟨j + 2 * (3 ^ n * i),
      m + 3 ^ n * ((i : ℤ) * (c : ℤ) * s) + (d : ℤ) * ((t : ℤ) + 3 ^ (n + 1) * s), ?_⟩
    rw [hp, h4]
    linear_combination
      (1 + 3 ^ (n + 1) * ((i : ℤ) * (c : ℤ)) + 3 ^ (n + 2) * (d : ℤ)) * hs + 3 ^ (n + 1) * hm

/-- **`2` is a primitive root modulo `3^Q`**, in the form used below: for `u`, `t` prime to
`3`, some `2^j u` lies in `t + 3^Q ℕ`. -/
theorem exists_two_pow_mul_eq (Q u t : ℕ) (hu : u % 3 ≠ 0) (ht : t % 3 ≠ 0) :
    ∃ j v : ℕ, 2 ^ j * u = t + 3 ^ Q * v := by
  have hu' : (2 ^ t * u) % 3 ≠ 0 := by
    intro h0
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
    · omega
  obtain ⟨j, s, hs⟩ := exists_two_pow_mul_sub Q (2 ^ t * u) t hu' ht
  have hge : t ≤ 2 ^ j * (2 ^ t * u) := by
    have h1 : t < 2 ^ t := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self t
        | exact Nat.lt_pow_self (by norm_num)
    have h3 := Nat.mul_le_mul_left (2 ^ t) (show 1 ≤ u by omega)
    have h4 := Nat.mul_le_mul_right (2 ^ t * u)
      (show 1 ≤ 2 ^ j from Nat.pos_of_ne_zero (pow_ne_zero j (two_ne_zero : (2 : ℕ) ≠ 0)))
    rw [Nat.mul_one] at h3
    rw [Nat.one_mul] at h4
    exact le_trans (le_of_lt h1) (le_trans h3 h4)
  push_cast at hs
  have hs0 : 0 ≤ s := by
    have hz : (t : ℤ) ≤ 2 ^ j * (2 ^ t * (u : ℤ)) := by exact_mod_cast hge
    have h5 : (3 : ℤ) ^ (Q + 1) * 0 ≤ 3 ^ (Q + 1) * s := by
      rw [mul_zero, ← hs]
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  lift s to ℕ using hs0
  refine ⟨j + t, 3 * s, ?_⟩
  have hz : ((2 ^ (j + t) * u : ℕ) : ℤ) = ((t + 3 ^ Q * (3 * s) : ℕ) : ℤ) := by
    push_cast
    linear_combination hs
  exact_mod_cast hz

/-! ## The reduction -/

/-- After at least one odd step the orbit is prime to `3`. -/
theorem not_three_dvd_iterate : ∀ k n : ℕ, 1 ≤ shortcutOddCount k n →
    shortcutStep^[k] n % 3 ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro n h
    have h0 : shortcutOddCount 0 n = 0 := rfl
    omega
  | succ k ih =>
    intro n h
    rw [shortcutOddCount_succ_last] at h
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] n) with hm | hm
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_zero hm
      have h3 := ih n (by omega)
      omega
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_one hm
      omega

/-- **Progressions with difference `2^a 3^b` are sufficient** (a case of Monks 2006). For
`A ≥ 1`: if every `A + 2^a 3^b v` reaches `1`, every positive start reaches `1`. -/
theorem smooth_progression_sufficient (A a b : ℕ) (hA : 0 < A)
    (h : ∀ v, ReachesOne (A + 2 ^ a * 3 ^ b * v)) : ∀ n, 0 < n → ReachesOne n := by
  intro n hn
  obtain ⟨i, -, hi⟩ := ParadoxicalSequences.exists_odd_step hn 0
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hi
  have hx' : shortcutStep^[i + 1] n = shortcutStep (shortcutStep^[i] n) :=
    Function.iterate_succ_apply' _ _ _
  have hx3 : shortcutStep^[i + 1] n % 3 ≠ 0 := by
    rw [hx']
    omega
  rw [reachesOne_shortcutIterate (i + 1) n]
  generalize shortcutStep^[i + 1] n = x at hx3 ⊢
  obtain ⟨j0, hj0⟩ := ParadoxicalSequences.oddCount_unbounded hA 1
  have hq : 1 ≤ shortcutOddCount (j0 + a) A := by
    rw [shortcutOddCount_iterate_add]
    omega
  have ht3 := not_three_dvd_iterate (j0 + a) A hq
  obtain ⟨j, v, hv⟩ := exists_two_pow_mul_eq (shortcutOddCount (j0 + a) A + b) x
    (shortcutStep^[j0 + a] A) hx3 ht3
  have hy : shortcutStep^[j0 + a] (A + 2 ^ a * 3 ^ b * (2 ^ j0 * v)) = 2 ^ j * x := by
    rw [show A + 2 ^ a * 3 ^ b * (2 ^ j0 * v) = A + 2 ^ (j0 + a) * (3 ^ b * v) by ring,
      shortcutIterate_add_two_pow_mul, hv]
    ring
  have hfin := h (2 ^ j0 * v)
  rw [reachesOne_shortcutIterate (j0 + a), hy, reachesOne_shortcutIterate j,
    shortcutIterate_two_pow_mul] at hfin
  exact hfin

/-- Every residue class modulo `2^a 3^b` is a sufficient set. -/
theorem residue_class_sufficient (a b r : ℕ)
    (h : ∀ n, 0 < n → n % (2 ^ a * 3 ^ b) = r % (2 ^ a * 3 ^ b) → ReachesOne n) :
    ∀ n, 0 < n → ReachesOne n := by
  have hM : 0 < 2 ^ a * 3 ^ b := by positivity
  refine smooth_progression_sufficient (r % (2 ^ a * 3 ^ b) + 2 ^ a * 3 ^ b) a b (by omega) ?_
  intro v
  refine h _ (by omega) ?_
  rw [Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_mod]

/-- Andaloro's classes: `1 + 2^a ℕ` is a sufficient set for every `a`. -/
theorem one_add_two_pow_sufficient (a : ℕ) (h : ∀ v, ReachesOne (1 + 2 ^ a * v)) :
    ∀ n, 0 < n → ReachesOne n :=
  smooth_progression_sufficient 1 a 0 Nat.one_pos (fun v => by simpa using h v)

/-- A start that does not reach `1` forces one in every progression of difference `2^a 3^b`. -/
theorem exists_not_reachesOne_in_progression {n : ℕ} (hn : 0 < n) (hno : ¬ ReachesOne n)
    (A a b : ℕ) (hA : 0 < A) : ∃ v, ¬ ReachesOne (A + 2 ^ a * 3 ^ b * v) := by
  by_contra hall
  push Not at hall
  exact hno (smooth_progression_sufficient A a b hA hall n hn)

end CollatzConjecture.SmoothProgressions
