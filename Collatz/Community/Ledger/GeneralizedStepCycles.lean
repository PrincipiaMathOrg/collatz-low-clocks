import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # The maps `3x + d` on `ℤ`: affine structure, parity words, cycles

`stepZ d x` is `x / 2` for even `x` and `(3 x + d) / 2` for odd `x`, on all integers. For `d = 1`
and `x ≥ 0` it is the shortcut step (`stepZ_natCast`, `reachesOne_iff_stepZ`).

What these maps share with the shortcut map:

* `stepZ_add_two_mul`, `iterate_stepZ_add`: on a class `r + 2^k ℤ` the `k`-th iterate is affine,
  `T^k (r + 2^k q) = T^k r + 3^e q` with `e ≤ k` depending on `r` only. This is the structure
  behind the parity-vector bijection and the density theorems of Terras, Everett and Korec;
* `iterate_parity_add`: the first `k + 1` parities depend on the start modulo `2^(k+1)`;
* `stepZ_mul`: for odd `d`, `stepZ d (d x) = d · stepZ 1 x`, so the multiples of `d` carry a copy
  of the `d = 1` dynamics;
* `stepZ_neg`: `stepZ (-d) (-x) = -stepZ d x`, so `3x + 1` on the negative integers is `3x - 1`
  on the positive ones.

Cycles and parity words (J. C. Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta
Arith. 56 (1990)). For a parity word `w` with `k` letters, `e` of them odd, put
`den w = 2^k - 3^e` and let `num w` be the numerator of its cycle equation.

* `iterate_num`: `num w` is a point of period `k` of `3x + den w`, with parity word `w`
  (`iterate_num_parity`): every parity word is the word of a cycle of some `3x + d`;
* `two_pow_mul_iterate`: `2^n T^n x = 3^e x + d · num w` for the parity word `w` of `x`;
* `den_mul_of_iterate`: the cycle equation `(2^n - 3^e) x = d · num w` for a point of period `n`;
* `iterate_eq_iff`: for `d = 1`, `T^n x = x` iff `den w · x = num w`, `w` the word of `x`. So the
  integer cycles of `3x + 1` are the words whose denominator divides their numerator.

What they do not share: other cycles.

* `d = 1` on negative integers: the fixed point `-1` and the cycles through `-5` (period `3`)
  and `-17` (period `11`); a negative orbit stays negative (`iterate_neg`), so it never
  reaches `1` (`not_forall_reaches_one`).
* `d = 5` on positive integers: the cycle `19 → 31 → 49 → 76 → 38 → 19`, which avoids the cycles
  through `1` and through `5` (`not_forall_reaches_one_or_five`).

So an argument against nontrivial cycles must use more than the affine structure above: it has
to use positivity and `d = 1` in a way that fails for these maps. No statement about the
shortcut map itself is proved here. -/

namespace CollatzConjecture.GeneralizedStepCycles

open CollatzConjecture

/-- The `3x + d` shortcut step on the integers. -/
def stepZ (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-! ## Relation to the shortcut step -/

theorem two_mul_stepZ_of_even {d x : ℤ} (h : x % 2 = 0) : 2 * stepZ d x = x := by
  unfold stepZ
  rw [if_pos h]
  omega

theorem two_mul_stepZ_of_odd {d x : ℤ} (hd : d % 2 = 1) (h : x % 2 = 1) :
    2 * stepZ d x = 3 * x + d := by
  unfold stepZ
  rw [if_neg (by omega)]
  omega

/-- On the natural numbers `stepZ 1` is the shortcut step. -/
theorem stepZ_natCast (x : ℕ) : stepZ 1 (x : ℤ) = (shortcutStep x : ℤ) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have h1 := two_mul_shortcutStep_of_mod_two_eq_zero h
    have h2 : 2 * stepZ 1 (x : ℤ) = x := two_mul_stepZ_of_even (by omega)
    omega
  · have h1 := two_mul_shortcutStep_of_mod_two_eq_one h
    have h2 : 2 * stepZ 1 (x : ℤ) = 3 * x + 1 := two_mul_stepZ_of_odd (by omega) (by omega)
    omega

theorem iterate_stepZ_natCast (k x : ℕ) :
    (stepZ 1)^[k] (x : ℤ) = ((shortcutStep^[k] x : ℕ) : ℤ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (stepZ 1) k (x : ℤ),
      Function.iterate_succ_apply shortcutStep k x, stepZ_natCast, ih]

/-- The conjecture in terms of `stepZ 1`. -/
theorem reachesOne_iff_stepZ (n : ℕ) : ReachesOne n ↔ ∃ k, (stepZ 1)^[k] (n : ℤ) = 1 := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [iterate_stepZ_natCast, hk]⟩
  · rintro ⟨k, hk⟩
    rw [iterate_stepZ_natCast] at hk
    exact ⟨k, by exact_mod_cast hk⟩

/-- For odd `d` the multiples of `d` carry a copy of the case `d = 1`. -/
theorem stepZ_mul {d : ℤ} (hd : d % 2 = 1) (x : ℤ) : stepZ d (d * x) = d * stepZ 1 x := by
  have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h01 with h | h
  · have hdx : (d * x) % 2 = 0 := by
      obtain ⟨y, hy⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, d * x = 2 * m := ⟨d * y, by rw [hy]; ring⟩
      omega
    have e1 : 2 * stepZ d (d * x) = d * x := two_mul_stepZ_of_even hdx
    have e2 : 2 * stepZ 1 x = x := two_mul_stepZ_of_even h
    have e3 : 2 * stepZ d (d * x) = 2 * (d * stepZ 1 x) := by
      rw [e1]
      linear_combination (-d) * e2
    omega
  · have hdx : (d * x) % 2 = 1 := by
      obtain ⟨c, hc⟩ : ∃ c, d = 2 * c + 1 := ⟨d / 2, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, d * x = 2 * m + 1 := ⟨2 * c * y + c + y, by rw [hc, hy]; ring⟩
      omega
    have e1 : 2 * stepZ d (d * x) = 3 * (d * x) + d := two_mul_stepZ_of_odd hd hdx
    have e2 : 2 * stepZ 1 x = 3 * x + 1 := two_mul_stepZ_of_odd (by omega) h
    have e3 : 2 * stepZ d (d * x) = 2 * (d * stepZ 1 x) := by
      rw [e1]
      linear_combination (-d) * e2
    omega

theorem iterate_stepZ_mul {d : ℤ} (hd : d % 2 = 1) (k : ℕ) (x : ℤ) :
    (stepZ d)^[k] (d * x) = d * (stepZ 1)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (stepZ d) k (d * x),
      Function.iterate_succ_apply (stepZ 1) k x, stepZ_mul hd, ih]

/-- `3x + d` at `-x` is `3x - d` at `x`. -/
theorem stepZ_neg {d : ℤ} (hd : d % 2 = 1) (x : ℤ) : stepZ (-d) (-x) = -stepZ d x := by
  unfold stepZ
  split_ifs <;> omega

/-! ## The affine structure -/

/-- One step on a class modulo `2`. -/
theorem stepZ_add_two_mul (d x q : ℤ) :
    stepZ d (x + 2 * q) = stepZ d x + (if x % 2 = 0 then 1 else 3) * q := by
  unfold stepZ
  split_ifs <;> omega

/-- `k` steps on a class modulo `2^k` are affine with slope `3^e`. -/
theorem iterate_stepZ_add (d : ℤ) (k : ℕ) : ∀ r : ℤ, ∃ e, e ≤ k ∧ ∀ q : ℤ,
    (stepZ d)^[k] (r + 2 ^ k * q) = (stepZ d)^[k] r + 3 ^ e * q := by
  induction k with
  | zero =>
    intro r
    exact ⟨0, le_rfl, fun q => by simp⟩
  | succ k ih =>
    intro r
    obtain ⟨e, he, h⟩ := ih (stepZ d r)
    by_cases hr : r % 2 = 0
    · refine ⟨e, by omega, fun q => ?_⟩
      rw [Function.iterate_succ_apply (stepZ d) k (r + 2 ^ (k + 1) * q),
        Function.iterate_succ_apply (stepZ d) k r,
        show r + 2 ^ (k + 1) * q = r + 2 * (2 ^ k * q) by ring, stepZ_add_two_mul,
        if_pos hr, one_mul]
      exact h q
    · refine ⟨e + 1, by omega, fun q => ?_⟩
      rw [Function.iterate_succ_apply (stepZ d) k (r + 2 ^ (k + 1) * q),
        Function.iterate_succ_apply (stepZ d) k r,
        show r + 2 ^ (k + 1) * q = r + 2 * (2 ^ k * q) by ring, stepZ_add_two_mul,
        if_neg hr, show (3 : ℤ) * (2 ^ k * q) = 2 ^ k * (3 * q) by ring, h (3 * q)]
      ring

/-- The parity after `k` steps depends on the start modulo `2^(k+1)`. -/
theorem iterate_parity_add (d : ℤ) (k : ℕ) (r q : ℤ) :
    (stepZ d)^[k] (r + 2 ^ (k + 1) * q) % 2 = (stepZ d)^[k] r % 2 := by
  obtain ⟨e, -, h⟩ := iterate_stepZ_add d k r
  rw [show r + 2 ^ (k + 1) * q = r + 2 ^ k * (2 * q) by ring, h,
    show (3 : ℤ) ^ e * (2 * q) = 2 * (3 ^ e * q) by ring]
  omega

/-! ## Parity words and cycles (Lagarias 1990)

A parity word is a list of booleans, `true` for an odd step. `num w` is the numerator of the
cycle equation of `w` and `den w = 2^k - 3^e` its denominator (`k` letters, `e` of them odd). -/

/-- The number of odd letters of a parity word. -/
def ones : List Bool → ℕ
  | [] => 0
  | b :: t => ones t + b.toNat

/-- The numerator of a parity word: `∑ 3^(number of odd letters after position j) 2^j` over the
odd positions `j`. -/
def num : List Bool → ℤ
  | [] => 0
  | b :: t => (if b then 3 ^ ones t else 0) + 2 * num t

/-- `2^k - 3^e` for a word of length `k` with `e` odd letters. -/
def den (w : List Bool) : ℤ := 2 ^ w.length - 3 ^ ones w

/-- The parity word of the first `n` steps of `x` under `3x + d`. -/
def word (d : ℤ) : ℕ → ℤ → List Bool
  | 0, _ => []
  | n + 1, x => decide (x % 2 = 1) :: word d n (stepZ d x)

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih =>
    simp only [List.cons_append, ones, ih]
    omega

theorem three_pow_emod_two (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (3 : ℤ) n]
    omega

theorem num_cons_true (t : List Bool) : num (true :: t) = 3 ^ ones t + 2 * num t := by
  simp [num]

theorem num_cons_false (t : List Bool) : num (false :: t) = 2 * num t := by
  simp [num]

theorem num_cons_true_emod (t : List Bool) : num (true :: t) % 2 = 1 := by
  have h := three_pow_emod_two (ones t)
  rw [num_cons_true]
  omega

theorem num_cons_false_emod (t : List Bool) : num (false :: t) % 2 = 0 := by
  rw [num_cons_false]
  omega

theorem den_cons (b : Bool) (t : List Bool) :
    den (b :: t) = 2 ^ (t.length + 1) - 3 ^ (ones t + b.toNat) := by
  first | rfl | (unfold den; simp [ones])

/-- The denominator of a nonempty word is odd. -/
theorem den_cons_emod_two (b : Bool) (t : List Bool) : den (b :: t) % 2 = 1 := by
  have h := three_pow_emod_two (ones t + b.toNat)
  rw [den_cons, pow_succ (2 : ℤ) t.length]
  omega

theorem num_append_false (t : List Bool) : num (t ++ [false]) = num t := by
  induction t with
  | nil => simp [num]
  | cons b t ih =>
    cases b
    · rw [List.cons_append, num_cons_false, num_cons_false, ih]
    · rw [List.cons_append, num_cons_true, num_cons_true, ih, ones_append]
      simp [ones]

theorem num_append_true (t : List Bool) : num (t ++ [true]) = 3 * num t + 2 ^ t.length := by
  induction t with
  | nil => simp [num, ones]
  | cons b t ih =>
    cases b
    · rw [List.cons_append, num_cons_false, num_cons_false, ih, List.length_cons]
      ring
    · have h1 : ones [true] = 1 := by first | rfl | simp [ones]
      rw [List.cons_append, num_cons_true, num_cons_true, ih, ones_append, h1, List.length_cons]
      ring

/-- One step of `3x + den w` at `num w` rotates the word. -/
theorem stepZ_num (b : Bool) (t : List Bool) :
    stepZ (den (b :: t)) (num (b :: t)) = num (t ++ [b]) := by
  cases b
  · have e1 : 2 * stepZ (den (false :: t)) (num (false :: t)) = num (false :: t) :=
      two_mul_stepZ_of_even (num_cons_false_emod t)
    have e2 := num_cons_false t
    rw [num_append_false]
    omega
  · have e1 : 2 * stepZ (den (true :: t)) (num (true :: t)) =
        3 * num (true :: t) + den (true :: t) :=
      two_mul_stepZ_of_odd (den_cons_emod_two true t) (num_cons_true_emod t)
    have e3 : den (true :: t) = 2 ^ (t.length + 1) - 3 ^ (ones t + 1) := den_cons true t
    have e4 : 3 * num (true :: t) + den (true :: t) = 2 * (3 * num t + 2 ^ t.length) := by
      rw [num_cons_true, e3]
      ring
    rw [num_append_true]
    omega

/-- The denominator only depends on the letters, not on their order. -/
theorem den_rotate (b : Bool) (u v : List Bool) :
    den (u ++ (v ++ [b])) = den (b :: (u ++ v)) := by
  have hl : (u ++ (v ++ [b])).length = (b :: (u ++ v)).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have ho : ones (u ++ (v ++ [b])) = ones (b :: (u ++ v)) := by
    simp only [ones_append, ones]
    omega
  unfold den
  rw [hl, ho]

/-- After `|u|` steps the word `u ++ v` has been rotated to `v ++ u`. -/
theorem iterate_num_append (u : List Bool) : ∀ v : List Bool,
    (stepZ (den (u ++ v)))^[u.length] (num (u ++ v)) = num (v ++ u) := by
  induction u with
  | nil =>
    intro v
    simp
  | cons b u ih =>
    intro v
    have h := ih (v ++ [b])
    rw [den_rotate b u v, ← List.append_assoc u v [b]] at h
    show (stepZ (den (b :: (u ++ v))))^[u.length + 1] (num (b :: (u ++ v))) = num (v ++ b :: u)
    rw [Function.iterate_succ_apply (stepZ (den (b :: (u ++ v)))) u.length (num (b :: (u ++ v))),
      stepZ_num b (u ++ v)]
    exact h.trans (by simp)

/-- Every parity word `w` is the word of a cycle of `3x + d` with `d = 2^k - 3^e`: the point
`num w` returns to itself after `k` steps. -/
theorem iterate_num (w : List Bool) : (stepZ (den w))^[w.length] (num w) = num w := by
  have h := iterate_num_append w []
  rwa [List.append_nil, List.nil_append] at h

/-- The parities along that cycle are the letters of the word. -/
theorem iterate_num_parity (u : List Bool) (c : Bool) (v : List Bool) :
    (stepZ (den (u ++ c :: v)))^[u.length] (num (u ++ c :: v)) % 2 = if c then 1 else 0 := by
  rw [iterate_num_append u (c :: v), List.cons_append]
  cases c
  · first | exact num_cons_false_emod _ | simpa using num_cons_false_emod (v ++ u)
  · first | exact num_cons_true_emod _ | simpa using num_cons_true_emod (v ++ u)

/-- If `den w · x = num w`, then `x` is a periodic point of the `3x + 1` map on `ℤ`. -/
theorem iterate_of_den_mul {w : List Bool} {x : ℤ} (h : den w * x = num w) :
    (stepZ 1)^[w.length] x = x := by
  cases w with
  | nil => rfl
  | cons b t =>
    have hd := den_cons_emod_two b t
    have h1 := iterate_stepZ_mul hd (b :: t).length x
    rw [h, iterate_num, ← h] at h1
    have hd0 : den (b :: t) ≠ 0 := by
      intro h0
      omega
    exact (mul_left_cancel₀ hd0 h1).symm

theorem length_word (d : ℤ) (n : ℕ) : ∀ x : ℤ, (word d n x).length = n := by
  induction n with
  | zero =>
    intro x
    rfl
  | succ n ih =>
    intro x
    simp [word, ih]

/-- The affine form of `n` steps of `3x + d`: `2^n T^n x = 3^e x + d · num w`, with `w` the
parity word of `x` and `e` its number of odd letters. -/
theorem two_pow_mul_iterate (d : ℤ) (hd : d % 2 = 1) (n : ℕ) : ∀ x : ℤ,
    2 ^ n * (stepZ d)^[n] x = 3 ^ ones (word d n x) * x + d * num (word d n x) := by
  induction n with
  | zero =>
    intro x
    simp [word, ones, num]
  | succ n ih =>
    intro x
    have h := ih (stepZ d x)
    rw [Function.iterate_succ_apply (stepZ d) n x, pow_succ (2 : ℤ) n]
    have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h01 with hx | hx
    · have hw : word d (n + 1) x = false :: word d n (stepZ d x) := by
        simp [word, hx]
      have e : 2 * stepZ d x = x := two_mul_stepZ_of_even hx
      have ho : ones (false :: word d n (stepZ d x)) = ones (word d n (stepZ d x)) := by
        first | rfl | simp [ones]
      rw [hw, num_cons_false, ho]
      linear_combination 2 * h + 3 ^ ones (word d n (stepZ d x)) * e
    · have hw : word d (n + 1) x = true :: word d n (stepZ d x) := by
        simp [word, hx]
      have e : 2 * stepZ d x = 3 * x + d := two_mul_stepZ_of_odd hd hx
      have ho : ones (true :: word d n (stepZ d x)) = ones (word d n (stepZ d x)) + 1 := by
        first | rfl | simp [ones]
      rw [hw, num_cons_true, ho]
      linear_combination 2 * h + 3 ^ ones (word d n (stepZ d x)) * e

/-- The cycle equation: a point of period `n` of `3x + d` with parity word `w` satisfies
`(2^n - 3^e) x = d · num w`. -/
theorem den_mul_of_iterate {d : ℤ} (hd : d % 2 = 1) {n : ℕ} {x : ℤ}
    (h : (stepZ d)^[n] x = x) : den (word d n x) * x = d * num (word d n x) := by
  have h1 := two_pow_mul_iterate d hd n x
  rw [h] at h1
  unfold den
  rw [length_word]
  linear_combination h1

/-- Integer cycles of the `3x + 1` map are exactly the integer solutions of cycle equations:
`T^n x = x` iff `(2^n - 3^e) x = num w` for the parity word `w` of the first `n` steps of `x`. -/
theorem iterate_eq_iff (n : ℕ) (x : ℤ) :
    (stepZ 1)^[n] x = x ↔ den (word 1 n x) * x = num (word 1 n x) := by
  constructor
  · intro h
    have h1 := den_mul_of_iterate (d := 1) (by omega) h
    rwa [one_mul] at h1
  · intro h
    have h1 := iterate_of_den_mul h
    rwa [length_word] at h1

/-! ## Cycles of `3x + 1` on the negative integers -/

theorem stepZ_neg_one : stepZ 1 (-1) = -1 := by
  first | decide | (unfold stepZ; norm_num)

/-- The cycle `-5 → -7 → -10 → -5`. -/
theorem iterate_neg_five : (stepZ 1)^[3] (-5) = -5 := by
  first | decide | rfl | norm_num [Function.iterate, stepZ]

/-- The cycle through `-17`, of period `11`. -/
theorem iterate_neg_seventeen : (stepZ 1)^[11] (-17) = -17 := by
  first | decide | rfl | norm_num [Function.iterate, stepZ]

theorem stepZ_neg_of_neg {x : ℤ} (h : x < 0) : stepZ 1 x < 0 := by
  unfold stepZ
  split_ifs <;> omega

/-- A negative orbit stays negative. -/
theorem iterate_neg {x : ℤ} (h : x < 0) (k : ℕ) : (stepZ 1)^[k] x < 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply' (stepZ 1) k x]
    exact stepZ_neg_of_neg ih

/-- On the nonzero integers "every orbit reaches `1`" is false. -/
theorem not_forall_reaches_one : ¬∀ x : ℤ, x ≠ 0 → ∃ k, (stepZ 1)^[k] x = 1 := by
  intro h
  obtain ⟨k, hk⟩ := h (-1) (by norm_num)
  have := iterate_neg (x := -1) (by norm_num) k
  omega

/-! ## A cycle of `3x + 5` on the positive integers -/

theorem stepZ_five_19 : stepZ 5 19 = 31 := by first | decide | (unfold stepZ; norm_num)

theorem stepZ_five_31 : stepZ 5 31 = 49 := by first | decide | (unfold stepZ; norm_num)

theorem stepZ_five_49 : stepZ 5 49 = 76 := by first | decide | (unfold stepZ; norm_num)

theorem stepZ_five_76 : stepZ 5 76 = 38 := by first | decide | (unfold stepZ; norm_num)

theorem stepZ_five_38 : stepZ 5 38 = 19 := by first | decide | (unfold stepZ; norm_num)

/-- The orbit of `19` under `3x + 5` is the cycle `19 → 31 → 49 → 76 → 38 → 19`. -/
theorem iterate_five_cases (k : ℕ) :
    (stepZ 5)^[k] 19 = 19 ∨ (stepZ 5)^[k] 19 = 31 ∨ (stepZ 5)^[k] 19 = 49 ∨
      (stepZ 5)^[k] 19 = 76 ∨ (stepZ 5)^[k] 19 = 38 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (stepZ 5) k 19]
    rcases ih with h | h | h | h | h
    · rw [h]
      exact Or.inr (Or.inl stepZ_five_19)
    · rw [h]
      exact Or.inr (Or.inr (Or.inl stepZ_five_31))
    · rw [h]
      exact Or.inr (Or.inr (Or.inr (Or.inl stepZ_five_49)))
    · rw [h]
      exact Or.inr (Or.inr (Or.inr (Or.inr stepZ_five_76)))
    · rw [h]
      exact Or.inl stepZ_five_38

theorem iterate_five_period : (stepZ 5)^[5] 19 = 19 := by
  have h : (stepZ 5)^[5] 19 = stepZ 5 (stepZ 5 (stepZ 5 (stepZ 5 (stepZ 5 19)))) := rfl
  rw [h, stepZ_five_19, stepZ_five_31, stepZ_five_49, stepZ_five_76, stepZ_five_38]

/-- For `3x + 5` on the positive integers, "every orbit reaches `1` or `5`" is false. -/
theorem not_forall_reaches_one_or_five :
    ¬∀ x : ℤ, 0 < x → ∃ k, (stepZ 5)^[k] x = 1 ∨ (stepZ 5)^[k] x = 5 := by
  intro h
  obtain ⟨k, hk⟩ := h 19 (by norm_num)
  rcases iterate_five_cases k with h' | h' | h' | h' | h' <;> omega

end CollatzConjecture.GeneralizedStepCycles
