import Mathlib

/-!
# Multiplicity from size bounds and spacing (think-5e71de7fe944, part 357)

`card_le_of_spaced`: a finite set of naturals inside `[L, L + n]` whose distinct elements are at
least `D > 0` apart has at most `n / D + 1` elements.

With the stopped-word size bounds `3^s - 2^s ≤ F ≤ 3^(s-1)(6s+3)/7` and spacing `≥ 4·3^s`
between distinct values in one `G`-class, a class has at most `2` members for `s ≤ 30`
(`mult_le_two`) and at most `3` for `s ≤ 44` (`mult_le_three`). The `G`-class is abstract here:
any finite set of `F`-values obeying the bounds and the spacing.
-/

namespace CollatzConjecture.SpacedMultiplicityBound


theorem card_le_of_spaced (L D : ℕ) (hD : 0 < D) : ∀ (n : ℕ) (X : Finset ℕ),
    (∀ x ∈ X, L ≤ x ∧ x ≤ L + n) → (∀ x ∈ X, ∀ y ∈ X, x < y → x + D ≤ y) →
      X.card ≤ n / D + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hsp
    rcases X.eq_empty_or_nonempty with h | hne
    · simp [h]
    set m := X.max' hne with hm
    have hmX : m ∈ X := X.max'_mem hne
    have hY : ∀ y ∈ X.erase m, L ≤ y ∧ y + D ≤ m := by
      intro y hy
      have hyX := Finset.mem_of_mem_erase hy
      have hlt : y < m := lt_of_le_of_ne (X.le_max' y hyX) (Finset.ne_of_mem_erase hy)
      exact ⟨(hX y hyX).1, hsp y hyX m hmX hlt⟩
    have hcard : X.card = (X.erase m).card + 1 := (Finset.card_erase_add_one hmX).symm
    rcases lt_or_ge n D with hnD | hnD
    · rcases (X.erase m).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
      · rw [hcard, h0]; simp
      · have := hY y hy
        have := (hX m hmX).2
        omega
    · have hsub := ih (n - D) (by omega) (X.erase m)
        (fun y hy => ⟨(hY y hy).1, by have := hY y hy; have := (hX m hmX).2; omega⟩)
        (fun x hx y hy hxy => hsp x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
      have hdiv : (n - D) / D + 1 = n / D := (Nat.div_eq_sub_div hD hnD).symm
      rw [hcard, ← hdiv]
      exact Nat.add_le_add_right hsub 1

/-- Lower size bound `3^s - 2^s`. -/
def lo (s : ℕ) : ℕ := 3 ^ s - 2 ^ s

/-- Upper size bound `3^(s-1)(6s+3)/7`. -/
def hi (s : ℕ) : ℕ := 3 ^ (s - 1) * (6 * s + 3) / 7

/-- Any set of `F`-values within the size bounds, spaced `≥ 4·3^s`, has at most
`(hi - lo)/(4·3^s) + 1` elements. -/
theorem mult_le (s : ℕ) (X : Finset ℕ) (hX : ∀ x ∈ X, lo s ≤ x ∧ x ≤ hi s)
    (hsp : ∀ x ∈ X, ∀ y ∈ X, x < y → x + 4 * 3 ^ s ≤ y) :
    X.card ≤ (hi s - lo s) / (4 * 3 ^ s) + 1 :=
  card_le_of_spaced (lo s) (4 * 3 ^ s) (by positivity) (hi s - lo s) X
    (fun x hx => ⟨(hX x hx).1, by have := hX x hx; omega⟩) hsp

theorem width_two : ∀ s < 31, (hi s - lo s) / (4 * 3 ^ s) ≤ 1 := by decide +kernel

theorem width_three : ∀ s < 45, (hi s - lo s) / (4 * 3 ^ s) ≤ 2 := by decide +kernel

/-- Multiplicity at most `2` for `s ≤ 30`. -/
theorem mult_le_two (s : ℕ) (hs : s ≤ 30) (X : Finset ℕ) (hX : ∀ x ∈ X, lo s ≤ x ∧ x ≤ hi s)
    (hsp : ∀ x ∈ X, ∀ y ∈ X, x < y → x + 4 * 3 ^ s ≤ y) : X.card ≤ 2 := by
  exact (mult_le s X hX hsp).trans (Nat.add_le_add_right (width_two s (by omega)) 1)

/-- Multiplicity at most `3` for `s ≤ 44`. -/
theorem mult_le_three (s : ℕ) (hs : s ≤ 44) (X : Finset ℕ) (hX : ∀ x ∈ X, lo s ≤ x ∧ x ≤ hi s)
    (hsp : ∀ x ∈ X, ∀ y ∈ X, x < y → x + 4 * 3 ^ s ≤ y) : X.card ≤ 3 := by
  exact (mult_le s X hX hsp).trans (Nat.add_le_add_right (width_three s (by omega)) 1)

/-- The bound `2` is not available at `s = 31` from size and spacing alone: the width allows
three spaced values. -/
theorem width_31 : (hi 31 - lo 31) / (4 * 3 ^ 31) = 2 := by decide +kernel

end CollatzConjecture.SpacedMultiplicityBound
