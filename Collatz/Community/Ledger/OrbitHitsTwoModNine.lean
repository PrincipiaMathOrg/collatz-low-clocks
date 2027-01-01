import Collatz.Community.Ledger.OneFamilyTowerForm

/-! # Every positive orbit visits the class 2 mod 9

An unconditional forward fact about the shortcut map `T` (it is Corollary 5.8 of Monks, Monks,
Monks, Monks, "Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1
graph", as quoted in n-c7e997aefe; the proof here is a direct residue automaton):

* `exists_even_iterate`: every orbit contains an even number (`2^k ∣ x + 1` along an odd run);
* `exists_odd_iterate`: every positive orbit contains an odd number;
* `every_orbit_hits_two_mod_nine`: for every `x > 0` there is `i` with `T^i x ≡ 2 mod 9`.

Residues mod 9 under `T`: even `r ↦ 5r`, odd `r ↦ 6r + 5`. From `4` both moves give `2`; from `1`
and `7` the odd move gives `2`; from `8` the even move gives `4` and the odd move stays at `8`,
which cannot last; `5` goes to `7` or `8`; multiples of `3` go to `5` at their first odd step.

The gate endpoints of the one-family line sit at `B ≡ 1` and `9B - 1 ≡ 8 mod 9`; this gives a
common residue class that both arms must visit, nothing more. No link is proved. -/

namespace CollatzConjecture.OrbitHitsTwoModNine

open Function OneFamilyTowerForm

/-- The orbit of `x` visits `2 mod 9`. -/
def Hit (x : ℕ) : Prop := ∃ i, shortcutStep^[i] x % 9 = 2

theorem hit_shift {x : ℕ} (h : Hit (shortcutStep x)) : Hit x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [iterate_succ_apply]; exact hi⟩

theorem pow_dvd_of_odd_run :
    ∀ k x, (∀ i, i < k → shortcutStep^[i] x % 2 = 1) → 2 ^ k ∣ x + 1 := by
  intro k
  induction k with
  | zero => intro x _; rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    intro x h
    have hx : x % 2 = 1 := h 0 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    have h' : ∀ i, i < k → shortcutStep^[i] (shortcutStep (2 * t + 1)) % 2 = 1 := by
      intro i hi
      have := h (i + 1) (by omega)
      rwa [iterate_succ_apply] at this
    have d := ih _ h'
    rw [step_odd, show 3 * t + 2 + 1 = 3 * (t + 1) by ring] at d
    have c : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by decide)
    obtain ⟨q, hq⟩ := c.dvd_of_dvd_mul_left d
    exact ⟨q, by rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, hq, pow_succ]; ring⟩

theorem pow_dvd_of_even_run :
    ∀ k x, (∀ i, i < k → shortcutStep^[i] x % 2 = 0) → 2 ^ k ∣ x := by
  intro k
  induction k with
  | zero => intro x _; rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    intro x h
    have hx : x % 2 = 0 := h 0 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    have h' : ∀ i, i < k → shortcutStep^[i] (shortcutStep (2 * t)) % 2 = 0 := by
      intro i hi
      have := h (i + 1) (by omega)
      rwa [iterate_succ_apply] at this
    have d := ih _ h'
    rw [step_even] at d
    obtain ⟨q, hq⟩ := d
    exact ⟨q, by rw [hq, pow_succ]; ring⟩

theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem exists_even_iterate (x : ℕ) : ∃ i, shortcutStep^[i] x % 2 = 0 := by
  by_contra h
  have all : ∀ i, i < x + 1 → shortcutStep^[i] x % 2 = 1 := by
    intro i _
    have : ¬ shortcutStep^[i] x % 2 = 0 := fun e => h ⟨i, e⟩
    omega
  have d := pow_dvd_of_odd_run (x + 1) x all
  have le := Nat.le_of_dvd (by omega) d
  have lt := lt_two_pow (x + 1)
  omega

theorem exists_odd_iterate (x : ℕ) (px : 0 < x) : ∃ i, shortcutStep^[i] x % 2 = 1 := by
  by_contra h
  have all : ∀ i, i < x → shortcutStep^[i] x % 2 = 0 := by
    intro i _
    have : ¬ shortcutStep^[i] x % 2 = 1 := fun e => h ⟨i, e⟩
    omega
  have d := pow_dvd_of_even_run x x all
  have le := Nat.le_of_dvd px d
  have lt := lt_two_pow x
  omega

theorem hit_two {x : ℕ} (h : x % 9 = 2) : Hit x := ⟨0, h⟩

theorem hit_four {x : ℕ} (h : x % 9 = 4) : Hit x := by
  rcases Nat.mod_two_eq_zero_or_one x with e | o
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_even]; exact hit_two (by omega))
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_odd]; exact hit_two (by omega))

theorem hit_eight_even {x : ℕ} (h : x % 9 = 8) (e : x % 2 = 0) : Hit x := by
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
  exact hit_shift (by rw [step_even]; exact hit_four (by omega))

theorem hit_of_eight :
    ∀ k x, x % 9 = 8 → shortcutStep^[k] x % 2 = 0 → Hit x := by
  intro k
  induction k with
  | zero =>
    intro x h8 he
    have he' : x % 2 = 0 := he
    exact hit_eight_even h8 he'
  | succ k ih =>
    intro x h8 he
    rcases Nat.mod_two_eq_zero_or_one x with e | o
    · exact hit_eight_even h8 e
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
      rw [iterate_succ_apply, step_odd] at he
      exact hit_shift (by rw [step_odd]; exact ih (3 * t + 2) (by omega) he)

theorem hit_eight {x : ℕ} (h : x % 9 = 8) : Hit x := by
  obtain ⟨i, hi⟩ := exists_even_iterate x
  exact hit_of_eight i x h hi

theorem hit_seven {x : ℕ} (h : x % 9 = 7) : Hit x := by
  rcases Nat.mod_two_eq_zero_or_one x with e | o
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_even]; exact hit_eight (by omega))
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_odd]; exact hit_two (by omega))

theorem hit_five {x : ℕ} (h : x % 9 = 5) : Hit x := by
  rcases Nat.mod_two_eq_zero_or_one x with e | o
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_even]; exact hit_seven (by omega))
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_odd]; exact hit_eight (by omega))

theorem hit_one {x : ℕ} (h : x % 9 = 1) : Hit x := by
  rcases Nat.mod_two_eq_zero_or_one x with e | o
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_even]; exact hit_five (by omega))
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_odd]; exact hit_two (by omega))

theorem hit_of_three :
    ∀ k x, 0 < x → x % 3 = 0 → shortcutStep^[k] x % 2 = 1 → Hit x := by
  intro k
  induction k with
  | zero =>
    intro x _ h3 ho
    have ho' : x % 2 = 1 := ho
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    exact hit_shift (by rw [step_odd]; exact hit_five (by omega))
  | succ k ih =>
    intro x px h3 ho
    rcases Nat.mod_two_eq_zero_or_one x with e | o
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      rw [iterate_succ_apply, step_even] at ho
      exact hit_shift (by rw [step_even]; exact ih t (by omega) (by omega) ho)
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
      exact hit_shift (by rw [step_odd]; exact hit_five (by omega))

/-- Every positive shortcut orbit visits the residue class `2 mod 9`. -/
theorem every_orbit_hits_two_mod_nine (x : ℕ) (px : 0 < x) :
    ∃ i, shortcutStep^[i] x % 9 = 2 := by
  have cases : x % 3 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨
      x % 9 = 8 := by omega
  rcases cases with h | h | h | h | h | h | h
  · obtain ⟨i, hi⟩ := exists_odd_iterate x px
    exact hit_of_three i x px h hi
  · exact hit_one h
  · exact hit_two h
  · exact hit_four h
  · exact hit_five h
  · exact hit_seven h
  · exact hit_eight h

#print axioms exists_even_iterate
#print axioms every_orbit_hits_two_mod_nine

end CollatzConjecture.OrbitHitsTwoModNine
