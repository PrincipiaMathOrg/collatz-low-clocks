import Mathlib
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.ParadoxicalSequences

/-! # Residue classes that every orbit visits

Monks' theorem (`MonksProgressions`) says that the orbit of every positive integer *merges* with
the orbit of a member of any arithmetic progression. For a few classes more is true: the orbit
itself enters the class, again and again. Write `x_i = T^i n` for the shortcut orbit of `n ≥ 1`.

* `exists_even_step`: `x_i` is even for infinitely many `i` (a run of `k` odd steps forces
  `2^k ∣ x + 1`, `odd_run`); `ParadoxicalSequences.exists_odd_step` is the odd counterpart.
* `exists_mod_three_eq_two`: `x_i ≡ 2 (mod 3)` infinitely often (the term after an odd one).
* `exists_mod_three_eq_one`: `x_i ≡ 1 (mod 3)` infinitely often (two steps after a term
  `≡ 1 (mod 4)`).
* `exists_mod_four_eq_one`, `exists_mod_four_eq_two`: `x_i ≡ 1 (mod 4)` and `x_i ≡ 2 (mod 4)`
  infinitely often (an odd term before an even one, an even term before an odd one).
* `exists_mod_four_eq_three`: if the orbit does not reach `1`, then `x_i ≡ 3 (mod 4)` infinitely
  often. Indeed an orbit that avoids `3 (mod 4)` from some time on reaches `1`
  (`exists_iterate_eq_one_of_avoids`): an even term halves, and an odd term `m ≡ 1 (mod 4)`,
  `m > 1`, falls to `(3 m + 1) / 4 < m` in two steps.

* `exists_mod_eight_eq_three`: such an orbit is `≡ 3 (mod 8)` infinitely often: the last term
  `≡ 3 (mod 4)` of a run of odd terms is `8 m + 3`. The next three terms are then `12 m + 5`,
  `18 m + 8` and `9 m + 4`, so the orbit is also `≡ 4 (mod 9)` infinitely often
  (`exists_mod_nine_eq_four`).

For cycles: every cycle other than `{1, 2}` contains a number `≡ 3 (mod 4)`
(`cycle_contains_three_mod_four`), indeed one `≡ 3 (mod 8)` (`cycle_contains_three_mod_eight`).
-/

namespace CollatzConjecture.ForwardResidues

open CollatzConjecture

/-! ## Runs of odd steps, and even steps -/

/-- A run of `k` odd steps: `2^k (T^k y + 1) = 3^k (y + 1)`. -/
theorem odd_run {y : ℕ} : ∀ k : ℕ, (∀ i, i < k → shortcutStep^[i] y % 2 = 1) →
    2 ^ k * (shortcutStep^[k] y + 1) = 3 ^ k * (y + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro h
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := two_mul_shortcutStep_of_mod_two_eq_one (h k (Nat.lt_succ_self k))
    rw [Function.iterate_succ_apply']
    have h3 : 2 * (shortcutStep (shortcutStep^[k] y) + 1) = 3 * (shortcutStep^[k] y + 1) := by
      omega
    calc 2 ^ (k + 1) * (shortcutStep (shortcutStep^[k] y) + 1)
        = 2 ^ k * (2 * (shortcutStep (shortcutStep^[k] y) + 1)) := by ring
      _ = 2 ^ k * (3 * (shortcutStep^[k] y + 1)) := by rw [h3]
      _ = 3 * (2 ^ k * (shortcutStep^[k] y + 1)) := by ring
      _ = 3 * (3 ^ k * (y + 1)) := by rw [ih']
      _ = 3 ^ (k + 1) * (y + 1) := by ring

/-- Every orbit has even terms at arbitrarily late times. -/
theorem exists_even_step (n j : ℕ) : ∃ i, j ≤ i ∧ shortcutStep^[i] n % 2 = 0 := by
  by_contra hno
  have hall : ∀ i, shortcutStep^[i] (shortcutStep^[j] n) % 2 = 1 := by
    intro i
    rw [← Function.iterate_add_apply]
    by_contra h
    exact hno ⟨i + j, Nat.le_add_left j i, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, y = shortcutStep^[j] n := ⟨_, rfl⟩
  rw [← hy] at hall
  have hrun := odd_run (y := y) (y + 1) (fun i _ => hall i)
  have hcop : Nat.Coprime (2 ^ (y + 1)) (3 ^ (y + 1)) := by
    first
      | exact Nat.Coprime.pow _ _ (by norm_num)
      | exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by norm_num))
  have hdvd : 2 ^ (y + 1) ∣ 3 ^ (y + 1) * (y + 1) := Dvd.intro _ hrun
  have h2 : 2 ^ (y + 1) ∣ y + 1 := by
    first
      | exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
      | exact Nat.Coprime.dvd_of_dvd_mul_right hcop (by rw [Nat.mul_comm]; exact hdvd)
  have h3 : 2 ^ (y + 1) ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos y) h2
  have h4 : y + 1 < 2 ^ (y + 1) := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow_self (y + 1)
      | exact Nat.lt_pow_self (by norm_num)
  omega

/-- Between a time where `p` holds and a later time where it fails, `p` switches off. -/
theorem exists_switch (p : ℕ → Prop) (a : ℕ) (ha : p a) :
    ∀ d, ¬ p (a + d) → ∃ i, a ≤ i ∧ p i ∧ ¬ p (i + 1) := by
  intro d
  induction d with
  | zero =>
    intro hb
    exact absurd ha hb
  | succ d ih =>
    intro hb
    by_cases hpd : p (a + d)
    · exact ⟨a + d, Nat.le_add_right a d, hpd, hb⟩
    · exact ih hpd

/-! ## Classes visited by every orbit -/

/-- Every positive orbit is `≡ 2 (mod 3)` at arbitrarily late times. -/
theorem exists_mod_three_eq_two {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 3 = 2 := by
  obtain ⟨i, hji, hi⟩ := ParadoxicalSequences.exists_odd_step hn j
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  omega

/-- Every positive orbit is `≡ 1 (mod 4)` at arbitrarily late times. -/
theorem exists_mod_four_eq_one {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 4 = 1 := by
  obtain ⟨a, hja, ha⟩ := ParadoxicalSequences.exists_odd_step hn j
  obtain ⟨b, hab, hb⟩ := exists_even_step n a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hb' : ¬ shortcutStep^[a + d] n % 2 = 1 := by omega
  obtain ⟨i, hai, hi1, hi2⟩ :=
    exists_switch (fun i => shortcutStep^[i] n % 2 = 1) a ha d hb'
  have hi1' : shortcutStep^[i] n % 2 = 1 := hi1
  have hi2' : ¬ shortcutStep^[i + 1] n % 2 = 1 := hi2
  refine ⟨i, le_trans hja hai, ?_⟩
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hi1'
  rw [Function.iterate_succ_apply'] at hi2'
  omega

/-- Every positive orbit is `≡ 1 (mod 3)` at arbitrarily late times: two steps after a term
`x ≡ 1 (mod 4)` comes `(3 x + 1) / 4`. -/
theorem exists_mod_three_eq_one {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 3 = 1 := by
  obtain ⟨i, hji, hi⟩ := exists_mod_four_eq_one hn j
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one (n := shortcutStep^[i] n) (by omega)
  have h3 := two_mul_shortcutStep_of_mod_two_eq_zero
    (n := shortcutStep (shortcutStep^[i] n)) (by omega)
  refine ⟨i + 1 + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  omega

/-- Every positive orbit is `≡ 2 (mod 4)` at arbitrarily late times. -/
theorem exists_mod_four_eq_two {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 4 = 2 := by
  obtain ⟨a, hja, ha⟩ := exists_even_step n j
  obtain ⟨b, hab, hb⟩ := ParadoxicalSequences.exists_odd_step hn a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hb' : ¬ shortcutStep^[a + d] n % 2 = 0 := by omega
  obtain ⟨i, hai, hi1, hi2⟩ :=
    exists_switch (fun i => shortcutStep^[i] n % 2 = 0) a ha d hb'
  have hi1' : shortcutStep^[i] n % 2 = 0 := hi1
  have hi2' : ¬ shortcutStep^[i + 1] n % 2 = 0 := hi2
  refine ⟨i, le_trans hja hai, ?_⟩
  have h2 := two_mul_shortcutStep_of_mod_two_eq_zero hi1'
  rw [Function.iterate_succ_apply'] at hi2'
  omega

/-! ## The class `3 (mod 4)` -/

/-- An orbit that avoids the class `3 (mod 4)` from some time on reaches `1`. -/
theorem exists_iterate_eq_one_of_avoids {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : ∀ i, j ≤ i → shortcutStep^[i] n % 4 ≠ 3) : ∃ k, shortcutStep^[k] n = 1 := by
  have key : ∀ m i, j ≤ i → shortcutStep^[i] n = m → ∃ k, shortcutStep^[k] n = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hji hm
      have hpos : 0 < m := by
        rw [← hm]
        exact shortcutIterate_pos hn i
      have hS : shortcutStep^[i + 1] n = shortcutStep m := by
        rw [Function.iterate_succ_apply', hm]
      rcases Nat.mod_two_eq_zero_or_one m with he | ho
      · have h2 := two_mul_shortcutStep_of_mod_two_eq_zero he
        exact ih (shortcutStep m) (by omega) (i + 1) (by omega) hS
      · by_cases h1 : m = 1
        · exact ⟨i, hm.trans h1⟩
        · have h4 := h i hji
          rw [hm] at h4
          have h2 := two_mul_shortcutStep_of_mod_two_eq_one ho
          have he' : shortcutStep m % 2 = 0 := by omega
          have h3 := two_mul_shortcutStep_of_mod_two_eq_zero he'
          have hS2 : shortcutStep^[i + 1 + 1] n = shortcutStep (shortcutStep m) := by
            rw [Function.iterate_succ_apply', hS]
          exact ih (shortcutStep (shortcutStep m)) (by omega) (i + 1 + 1) (by omega) hS2
  exact key _ j le_rfl rfl

/-- An orbit that does not reach `1` is `≡ 3 (mod 4)` at arbitrarily late times. -/
theorem exists_mod_four_eq_three {n : ℕ} (hn : 0 < n)
    (hno : ¬ ∃ k, shortcutStep^[k] n = 1) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 4 = 3 := by
  by_contra h
  refine hno (exists_iterate_eq_one_of_avoids hn j ?_)
  intro i hji h3
  exact h ⟨i, hji, h3⟩

/-- The same for a start that does not reach `1` under the Collatz step. -/
theorem exists_mod_four_eq_three_of_not_reachesOne {n : ℕ} (hn : 0 < n)
    (hno : ¬ ReachesOne n) (j : ℕ) : ∃ i, j ≤ i ∧ shortcutStep^[i] n % 4 = 3 :=
  exists_mod_four_eq_three hn (fun h => hno ((reachesOne_iff_shortcut n).2 h)) j

/-- An orbit that does not reach `1` is `≡ 3 (mod 8)` at arbitrarily late times: a term
`≡ 3 (mod 4)` whose successor is not `≡ 3 (mod 4)` is `≡ 3 (mod 8)`. -/
theorem exists_mod_eight_eq_three {n : ℕ} (hn : 0 < n)
    (hno : ¬ ∃ k, shortcutStep^[k] n = 1) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 8 = 3 := by
  obtain ⟨a, hja, ha⟩ := exists_mod_four_eq_three hn hno j
  obtain ⟨b, hab, hb⟩ := exists_even_step n a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hb' : ¬ shortcutStep^[a + d] n % 4 = 3 := by omega
  obtain ⟨i, hai, hi1, hi2⟩ :=
    exists_switch (fun i => shortcutStep^[i] n % 4 = 3) a ha d hb'
  have hi1' : shortcutStep^[i] n % 4 = 3 := hi1
  have hi2' : ¬ shortcutStep^[i + 1] n % 4 = 3 := hi2
  refine ⟨i, le_trans hja hai, ?_⟩
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one (n := shortcutStep^[i] n) (by omega)
  rw [Function.iterate_succ_apply'] at hi2'
  omega

/-- An orbit that does not reach `1` is `≡ 4 (mod 9)` at arbitrarily late times: three steps
after `8 m + 3` comes `9 m + 4`. -/
theorem exists_mod_nine_eq_four {n : ℕ} (hn : 0 < n)
    (hno : ¬ ∃ k, shortcutStep^[k] n = 1) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 9 = 4 := by
  obtain ⟨i, hji, hi⟩ := exists_mod_eight_eq_three hn hno j
  have h1 := two_mul_shortcutStep_of_mod_two_eq_one (n := shortcutStep^[i] n) (by omega)
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one
    (n := shortcutStep (shortcutStep^[i] n)) (by omega)
  have h3 := two_mul_shortcutStep_of_mod_two_eq_zero
    (n := shortcutStep (shortcutStep (shortcutStep^[i] n))) (by omega)
  refine ⟨i + 1 + 1 + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  omega

/-! ## Cycles -/

/-- The orbit of `1` is `1, 2, 1, 2, …`. -/
theorem iterate_one (i : ℕ) : shortcutStep^[i] 1 = 1 ∨ shortcutStep^[i] 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h]
      have h2 := two_mul_shortcutStep_of_mod_two_eq_one (n := 1) (by norm_num)
      right
      omega
    · rw [h]
      have h2 := two_mul_shortcutStep_of_mod_two_eq_zero (n := 2) (by norm_num)
      left
      omega

/-- Along a cycle the time can be reduced modulo the period. -/
theorem iterate_mod_of_periodic {x k : ℕ} (hper : shortcutStep^[k] x = x) (i : ℕ) :
    shortcutStep^[i] x = shortcutStep^[i % k] x := by
  calc shortcutStep^[i] x = shortcutStep^[i % k + k * (i / k)] x := by
        rw [Nat.mod_add_div]
    _ = shortcutStep^[i % k] (shortcutStep^[k * (i / k)] x) :=
        Function.iterate_add_apply _ _ _ _
    _ = shortcutStep^[i % k] x := by
        rw [Function.iterate_mul, Function.iterate_fixed hper]

/-- A periodic point other than `1` and `2` never reaches `1`. -/
theorem not_reaches_one_of_periodic {x k : ℕ} (hk : 0 < k) (hper : shortcutStep^[k] x = x)
    (h1 : x ≠ 1) (h2 : x ≠ 2) : ¬ ∃ m, shortcutStep^[m] x = 1 := by
  rintro ⟨m, hm⟩
  have hfix : shortcutStep^[k * m] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper m
  have hle : m ≤ k * m := by
    have h3 := Nat.mul_le_mul_right m (show 1 ≤ k from hk)
    rw [Nat.one_mul] at h3
    exact h3
  have hsplit : shortcutStep^[k * m] x = shortcutStep^[k * m - m] (shortcutStep^[m] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hfix, hm] at hsplit
  rcases iterate_one (k * m - m) with h | h
  · exact h1 (hsplit.trans h)
  · exact h2 (hsplit.trans h)

/-- Every cycle other than `{1, 2}` contains a number `≡ 3 (mod 4)`. -/
theorem cycle_contains_three_mod_four {x k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hper : shortcutStep^[k] x = x) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    ∃ i, i < k ∧ shortcutStep^[i] x % 4 = 3 := by
  obtain ⟨i, -, hi⟩ :=
    exists_mod_four_eq_three hx (not_reaches_one_of_periodic hk hper h1 h2) 0
  refine ⟨i % k, Nat.mod_lt i hk, ?_⟩
  rw [← iterate_mod_of_periodic hper i]
  exact hi

/-- Every cycle other than `{1, 2}` contains a number `≡ 3 (mod 8)`. -/
theorem cycle_contains_three_mod_eight {x k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hper : shortcutStep^[k] x = x) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    ∃ i, i < k ∧ shortcutStep^[i] x % 8 = 3 := by
  obtain ⟨i, -, hi⟩ :=
    exists_mod_eight_eq_three hx (not_reaches_one_of_periodic hk hper h1 h2) 0
  refine ⟨i % k, Nat.mod_lt i hk, ?_⟩
  rw [← iterate_mod_of_periodic hper i]
  exact hi

end CollatzConjecture.ForwardResidues
