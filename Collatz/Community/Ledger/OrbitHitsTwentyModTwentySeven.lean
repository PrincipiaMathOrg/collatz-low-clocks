import Collatz.Community.Ledger.OrbitHitsTwoModNine

/-! # Every orbit that does not reach 1 meets the class 20 mod 27

Theorem 6.4 of Monks, Monks, Monks, Monks (arXiv 1204.3904), proved here by a residue automaton
for the shortcut map `T` (findings n-64327d3082), without density inputs.

* `orbit_hits_twenty_mod_27_or_reaches_one`: for `x > 0`, the orbit of `x` reaches `1` or visits
  `20 mod 27`;
* `nonreaching_hits_twenty_mod_27_infinitely`: an orbit that never reaches `1` visits `20 mod 27`
  at arbitrarily late times;
* `cycle_meets_twenty_mod_27`: every cycle avoiding `1` contains a point `≡ 20 mod 27`.

Residues mod 27. `H = {13, 20, 26}`: `13 → 20` under both parities, `26 → 26` (odd) or `13`
(even), and odd runs are finite. The transients go `10 → {5, 2}`, `5 → {16, 8}`, `16 → {8, 11}`.
Multiples of 3 stay so under halving and leave to `{5, 14, 23}` at the first odd step. On the
tail `{1,2,4,7,8,11,14,17,19,22,23,25}`, for `x > 1` the orbit enters `H` within four steps or
drops to a smaller tail point after the words `B`, `RB`, `RRBB`. This depends only on `x mod 432`
(the finite check `check`), and strong induction on `x` closes the tail.

An unconditional constraint on the objects that `noDivergentOrbit` and `noNontrivialCycle`
exclude; it proves neither. -/

namespace CollatzConjecture.OrbitHitsTwentyModTwentySeven

open Function OneFamilyTowerForm OrbitHitsTwoModNine

/-! ## Residues of iterates depend only on a dyadic multiple of the modulus -/

theorem step_mod (x m : ℕ) : shortcutStep x % m = shortcutStep (x % (2 * m)) % m := by
  have hx := Nat.mod_add_div x (2 * m)
  generalize x / (2 * m) = q at hx
  obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' (x % (2 * m))
  · have e1 : x = 2 * (u + m * q) := by rw [← hx, hu]; ring
    rw [hu, e1, step_even, step_even, Nat.add_mul_mod_self_left]
  · have e1 : x = 2 * (u + m * q) + 1 := by rw [← hx, hu]; ring
    rw [hu, e1, step_odd, step_odd, show 3 * (u + m * q) + 2 = (3 * u + 2) + m * (3 * q) by ring,
      Nat.add_mul_mod_self_left]

theorem iter_mod (k : ℕ) : ∀ x m : ℕ,
    shortcutStep^[k] x % m = shortcutStep^[k] (x % (2 ^ k * m)) % m := by
  induction k with
  | zero => intro x m; simp
  | succ k ih =>
    intro x m
    rw [iterate_succ_apply, iterate_succ_apply, ih (shortcutStep x) m,
      ih (shortcutStep (x % (2 ^ (k + 1) * m))) m, step_mod x (2 ^ k * m),
      show 2 * (2 ^ k * m) = 2 ^ (k + 1) * m by rw [pow_succ]; ring]

theorem transfer (x j : ℕ) (hj : j ≤ 4) :
    shortcutStep^[j] (x % 432) % 27 = shortcutStep^[j] x % 27 := by
  have d : 2 ^ j * 27 ∣ 432 := by interval_cases j <;> norm_num
  rw [iter_mod j x 27, iter_mod j (x % 432) 27, Nat.mod_mod_of_dvd x d]

theorem step_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [step_even]; omega
  · rw [step_odd]; omega

theorem iter_pos (k : ℕ) : ∀ n, 0 < n → 0 < shortcutStep^[k] n := by
  induction k with
  | zero => intro n h; exact h
  | succ k ih => intro n h; rw [iterate_succ_apply]; exact ih _ (step_pos h)

/-! ## The finite check on residues mod 432 -/

/-- The absorbing classes `{13, 20, 26}`. -/
def inH (r : ℕ) : Bool := [13, 20, 26].contains r

/-- The closed tail. -/
def inTail (r : ℕ) : Bool := [1, 2, 4, 7, 8, 11, 14, 17, 19, 22, 23, 25].contains r

/-- The per-class descent test: `B`, `RB`, `RRBB` drop to a smaller tail point unless the orbit
meets `H` first; the remaining words meet `H` within four steps. -/
def C (r : ℕ) : Bool :=
  if r % 2 = 0 then inH (shortcutStep^[1] r % 27) || inTail (shortcutStep^[1] r % 27)
  else if r % 4 = 1 then
    inH (shortcutStep^[1] r % 27) || inH (shortcutStep^[2] r % 27) ||
      inTail (shortcutStep^[2] r % 27)
  else if r % 16 = 3 then
    inH (shortcutStep^[1] r % 27) || inH (shortcutStep^[2] r % 27) ||
      inH (shortcutStep^[3] r % 27) || inH (shortcutStep^[4] r % 27) ||
      inTail (shortcutStep^[4] r % 27)
  else
    inH (shortcutStep^[1] r % 27) || inH (shortcutStep^[2] r % 27) ||
      inH (shortcutStep^[3] r % 27) || inH (shortcutStep^[4] r % 27)

theorem check : ∀ r < 432, inTail (r % 27) = true → C r = true := by decide +kernel

/-! ## Hitting `20 mod 27` from `H` -/

/-- The orbit of `x` visits `20 mod 27`. -/
def Hit (x : ℕ) : Prop := ∃ i, shortcutStep^[i] x % 27 = 20

theorem hit_shift {x : ℕ} (h : Hit (shortcutStep x)) : Hit x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [iterate_succ_apply]; exact hi⟩

theorem hit_iter {x : ℕ} (j : ℕ) (h : Hit (shortcutStep^[j] x)) : Hit x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + j, by rw [iterate_add_apply]; exact hi⟩

theorem hit_thirteen {x : ℕ} (h : x % 27 = 13) : Hit x := by
  rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
  · exact hit_shift ⟨0, by rw [step_even]; show t % 27 = 20; omega⟩
  · exact hit_shift ⟨0, by rw [step_odd]; show (3 * t + 2) % 27 = 20; omega⟩

theorem hit_of_twentysix :
    ∀ k x, x % 27 = 26 → shortcutStep^[k] x % 2 = 0 → Hit x := by
  intro k
  induction k with
  | zero =>
    intro x h he
    have he' : x % 2 = 0 := he
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_even]; exact hit_thirteen (by omega))
  | succ k ih =>
    intro x h he
    rcases Nat.mod_two_eq_zero_or_one x with e | o
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      exact hit_shift (by rw [step_even]; exact hit_thirteen (by omega))
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
      rw [iterate_succ_apply, step_odd] at he
      exact hit_shift (by rw [step_odd]; exact ih (3 * t + 2) (by omega) he)

theorem hit_of_inH {x : ℕ} (h : inH (x % 27) = true) : Hit x := by
  have h' : x % 27 = 13 ∨ x % 27 = 20 ∨ x % 27 = 26 := by
    simpa [inH] using h
  rcases h' with h' | h' | h'
  · exact hit_thirteen h'
  · exact ⟨0, h'⟩
  · obtain ⟨i, hi⟩ := exists_even_iterate x
    exact hit_of_twentysix i x h' hi

/-! ## Reaching `1` or hitting `20 mod 27` -/

/-- The orbit of `x` reaches `1` or visits `20 mod 27`. -/
def Good (x : ℕ) : Prop := (∃ i, shortcutStep^[i] x = 1) ∨ Hit x

theorem good_iter {x : ℕ} (j : ℕ) (h : Good (shortcutStep^[j] x)) : Good x := by
  rcases h with ⟨i, hi⟩ | h
  · exact Or.inl ⟨i + j, by rw [iterate_add_apply]; exact hi⟩
  · exact Or.inr (hit_iter j h)

theorem good_shift {x : ℕ} (h : Good (shortcutStep x)) : Good x := good_iter 1 h

theorem value_two (t : ℕ) : shortcutStep^[2] (4 * t + 1) = 3 * t + 1 := by
  show shortcutStep (shortcutStep (4 * t + 1)) = 3 * t + 1
  rw [show 4 * t + 1 = 2 * (2 * t) + 1 by ring, step_odd,
    show 3 * (2 * t) + 2 = 2 * (3 * t + 1) by ring, step_even]

theorem value_four (t : ℕ) : shortcutStep^[4] (16 * t + 3) = 9 * t + 2 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * t + 3)))) = 9 * t + 2
  rw [show 16 * t + 3 = 2 * (8 * t + 1) + 1 by ring, step_odd,
    show 3 * (8 * t + 1) + 2 = 2 * (12 * t + 2) + 1 by ring, step_odd,
    show 3 * (12 * t + 2) + 2 = 2 * (18 * t + 4) by ring, step_even,
    show 18 * t + 4 = 2 * (9 * t + 2) by ring, step_even]

/-- The tail: strong induction on `x`, using the check mod 432. -/
theorem tail_good : ∀ x, 0 < x → inTail (x % 27) = true → Good x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro px ht
  rcases (show x = 1 ∨ 1 < x by omega) with rfl | hx1
  · exact Or.inl ⟨0, rfl⟩
  have hc := check (x % 432) (Nat.mod_lt _ (by norm_num))
    (by rwa [Nat.mod_mod_of_dvd x (by norm_num : 27 ∣ 432)])
  have useH : ∀ j, j ≤ 4 → inH (shortcutStep^[j] (x % 432) % 27) = true → Good x := by
    intro j hj h
    rw [transfer x j hj] at h
    exact Or.inr (hit_iter j (hit_of_inH h))
  have useT : ∀ j, j ≤ 4 → inTail (shortcutStep^[j] (x % 432) % 27) = true →
      shortcutStep^[j] x < x → Good x := by
    intro j hj h lt
    rw [transfer x j hj] at h
    exact good_iter j (ih _ lt (iter_pos j x px) h)
  unfold C at hc
  by_cases e2 : x % 2 = 0
  · rw [if_pos (by omega)] at hc
    simp only [Bool.or_eq_true] at hc
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    have v : shortcutStep^[1] (2 * t) = t := step_even t
    rcases hc with h | h
    · exact useH 1 (by norm_num) h
    · exact useT 1 (by norm_num) h (by rw [v]; omega)
  rw [if_neg (by omega)] at hc
  by_cases e4 : x % 4 = 1
  · rw [if_pos (by omega)] at hc
    simp only [Bool.or_eq_true] at hc
    obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t + 1 := ⟨x / 4, by omega⟩
    rcases hc with (h | h) | h
    · exact useH 1 (by norm_num) h
    · exact useH 2 (by norm_num) h
    · exact useT 2 (by norm_num) h (by rw [value_two]; omega)
  rw [if_neg (by omega)] at hc
  by_cases e16 : x % 16 = 3
  · rw [if_pos (by omega)] at hc
    simp only [Bool.or_eq_true] at hc
    obtain ⟨t, rfl⟩ : ∃ t, x = 16 * t + 3 := ⟨x / 16, by omega⟩
    rcases hc with ((((h | h) | h) | h) | h)
    · exact useH 1 (by norm_num) h
    · exact useH 2 (by norm_num) h
    · exact useH 3 (by norm_num) h
    · exact useH 4 (by norm_num) h
    · exact useT 4 (by norm_num) h (by rw [value_four]; omega)
  rw [if_neg (by omega)] at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with (((h | h) | h) | h)
  · exact useH 1 (by norm_num) h
  · exact useH 2 (by norm_num) h
  · exact useH 3 (by norm_num) h
  · exact useH 4 (by norm_num) h

theorem tail_of {x : ℕ} (px : 0 < x) (c : ℕ) (h : x % 27 = c) (hc : inTail c = true) : Good x :=
  tail_good x px (by rw [h]; exact hc)

theorem good_sixteen {x : ℕ} (h : x % 27 = 16) : Good x := by
  rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
  · exact good_shift (by rw [step_even]; exact tail_of (by omega) 8 (by omega) (by decide))
  · exact good_shift (by rw [step_odd]; exact tail_of (by omega) 11 (by omega) (by decide))

theorem good_five {x : ℕ} (h : x % 27 = 5) : Good x := by
  rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
  · exact good_shift (by rw [step_even]; exact good_sixteen (by omega))
  · exact good_shift (by rw [step_odd]; exact tail_of (by omega) 8 (by omega) (by decide))

theorem good_ten {x : ℕ} (h : x % 27 = 10) : Good x := by
  rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
  · exact good_shift (by rw [step_even]; exact good_five (by omega))
  · exact good_shift (by rw [step_odd]; exact tail_of (by omega) 2 (by omega) (by decide))

theorem good_not_three {x : ℕ} (px : 0 < x) (h3 : x % 3 ≠ 0) : Good x := by
  have : x % 27 = 1 ∨ x % 27 = 2 ∨ x % 27 = 4 ∨ x % 27 = 5 ∨ x % 27 = 7 ∨ x % 27 = 8 ∨
      x % 27 = 10 ∨ x % 27 = 11 ∨ x % 27 = 13 ∨ x % 27 = 14 ∨ x % 27 = 16 ∨ x % 27 = 17 ∨
      x % 27 = 19 ∨ x % 27 = 20 ∨ x % 27 = 22 ∨ x % 27 = 23 ∨ x % 27 = 25 ∨ x % 27 = 26 := by
    omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  first
  | exact good_five h
  | exact good_ten h
  | exact good_sixteen h
  | exact Or.inr (hit_of_inH (by rw [h]; decide))
  | exact tail_of px _ h (by decide)

theorem good_of_three :
    ∀ k x, 0 < x → x % 3 = 0 → shortcutStep^[k] x % 2 = 1 → Good x := by
  intro k
  induction k with
  | zero =>
    intro x _ h3 ho
    have ho' : x % 2 = 1 := ho
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact good_shift (by rw [step_odd]; exact good_not_three (by omega) (by omega))
  | succ k ih =>
    intro x px h3 ho
    rcases Nat.mod_two_eq_zero_or_one x with e | o
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      rw [iterate_succ_apply, step_even] at ho
      exact good_shift (by rw [step_even]; exact ih t (by omega) (by omega) ho)
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
      exact good_shift (by rw [step_odd]; exact good_not_three (by omega) (by omega))

theorem good (x : ℕ) (px : 0 < x) : Good x := by
  by_cases h3 : x % 3 = 0
  · obtain ⟨i, hi⟩ := exists_odd_iterate x px
    exact good_of_three i x px h3 hi
  · exact good_not_three px h3

/-! ## The three statements -/

/-- **Monks Thm 6.4, first form.** Every positive orbit reaches `1` or visits `20 mod 27`. -/
theorem orbit_hits_twenty_mod_27_or_reaches_one (x : ℕ) (px : 0 < x) :
    (∃ i, shortcutStep^[i] x = 1) ∨ ∃ i, shortcutStep^[i] x % 27 = 20 :=
  good x px

/-- An orbit that never reaches `1` visits `20 mod 27` at arbitrarily late times. -/
theorem nonreaching_hits_twenty_mod_27_infinitely (x : ℕ) (px : 0 < x) (h : ¬ ReachesOne x) :
    ∀ N, ∃ i, N ≤ i ∧ shortcutStep^[i] x % 27 = 20 := by
  intro N
  rcases good (shortcutStep^[N] x) (iter_pos N x px) with ⟨i, hi⟩ | ⟨i, hi⟩
  · exfalso
    apply h
    rw [reachesOne_iff_shortcut]
    exact ⟨i + N, by rw [iterate_add_apply]; exact hi⟩
  · exact ⟨i + N, by omega, by rw [iterate_add_apply]; exact hi⟩

/-- Every cycle that avoids `1` contains a point `≡ 20 mod 27`. -/
theorem cycle_meets_twenty_mod_27 (x p : ℕ) (px : 0 < x) (hp : 0 < p)
    (hcyc : shortcutStep^[p] x = x) (h1 : ∀ i < p, shortcutStep^[i] x ≠ 1) :
    ∃ i < p, shortcutStep^[i] x % 27 = 20 := by
  have per : IsPeriodicPt shortcutStep p x := hcyc
  rcases good x px with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact absurd (by rw [per.iterate_mod_apply]; exact hi) (h1 (i % p) (Nat.mod_lt _ hp))
  · exact ⟨i % p, Nat.mod_lt _ hp, by rw [per.iterate_mod_apply]; exact hi⟩

#print axioms orbit_hits_twenty_mod_27_or_reaches_one
#print axioms nonreaching_hits_twenty_mod_27_infinitely
#print axioms cycle_meets_twenty_mod_27

end CollatzConjecture.OrbitHitsTwentyModTwentySeven
