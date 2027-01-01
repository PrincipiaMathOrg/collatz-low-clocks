import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Affine maps commuting with the shortcut step

Part lean-bac361b7d916. `Tz` is the shortcut step on `ℤ`; `shortcutStep_cast` shows it extends the
landed `CollatzConjecture.shortcutStep`. An affine `α(n) = A n + C` with `A C : ℚ`, integer-valued
on `D`, commutes with `T` on `D` when for each `n ∈ D` there is `k : ℤ` with `k = A n + C` and
`A · Tz n + C = Tz k`.

* `even_classification`: `D` an infinite set of even integers ⇒ `C = 0 ∨ (A = 0 ∧ C = -1)`
  (`α ≡ -1`).
* `odd_classification`: `D` an infinite set of odd integers ⇒ `A - C = 1 ∨ (A = 0 ∧ C = 0)`
  (`α ≡ 0`).
* `const_neg_one_commutes`, `const_zero_commutes`: both exceptional constants really commute.
* `identity_of_commuting_pair`: commuting on an infinite even set and an infinite odd set, plus
  `α(9B - 1) = 9 α(B) - 1` for a single `B`, forces `A = 1 ∧ C = 0`.
-/

namespace CollatzConjecture.AffineCommuting

/-- The shortcut step on `ℤ`. -/
def Tz (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem Tz_even (m : ℤ) : Tz (2 * m) = m := by
  unfold Tz
  split_ifs <;> omega

theorem Tz_odd (m : ℤ) : Tz (2 * m + 1) = 3 * m + 2 := by
  unfold Tz
  split_ifs <;> omega

/-- `Tz` extends the landed `shortcutStep`. -/
theorem shortcutStep_cast (n : ℕ) : ((shortcutStep n : ℕ) : ℤ) = Tz (n : ℤ) := by
  show ((if Even n then n / 2 else (3 * n + 1) / 2 : ℕ) : ℤ) = Tz (n : ℤ)
  unfold Tz
  by_cases h : n % 2 = 0
  · have h2 : (n : ℤ) % 2 = 0 := by omega
    rw [if_pos (Nat.even_iff.mpr h), if_pos h2]
    first | omega | (push_cast; omega) | (simp only [Int.natCast_div]; omega)
  · have h2 : ¬ (n : ℤ) % 2 = 0 := by omega
    rw [if_neg (fun he => h (Nat.even_iff.mp he)), if_neg h2]
    first | omega | (push_cast; omega) | (simp only [Int.natCast_div]; omega)

/-- Commuting of `α = A · + C` with `T` at `n`, `α(n)` integral. -/
def CommutesAt (A C : ℚ) (n : ℤ) : Prop :=
  ∃ k : ℤ, (k : ℚ) = A * n + C ∧ A * (Tz n : ℚ) + C = (Tz k : ℚ)

/-- Pointwise dichotomy at an even point. -/
theorem even_point {A C : ℚ} {n : ℤ} (hn : Even n) (h : CommutesAt A C n) :
    C = 0 ∨ 2 * A * n + C + 1 = 0 := by
  obtain ⟨k, hk, hc⟩ := h
  obtain ⟨m, hm⟩ := hn
  have hm2 : n = 2 * m := by rw [hm]; ring
  subst hm2
  rw [Tz_even] at hc
  rcases Int.even_or_odd' k with ⟨j, hj | hj⟩ <;> subst hj
  · left
    rw [Tz_even] at hc
    push_cast at hk hc
    linear_combination 2 * hc + hk
  · right
    rw [Tz_odd] at hc
    push_cast at hk hc ⊢
    linear_combination (-3) * hk + (-2) * hc

/-- Pointwise dichotomy at an odd point. -/
theorem odd_point {A C : ℚ} {n : ℤ} (hn : Odd n) (h : CommutesAt A C n) :
    A - C = 1 ∨ 2 * A * n + A + C = 0 := by
  obtain ⟨k, hk, hc⟩ := h
  obtain ⟨m, hm⟩ := hn
  subst hm
  rw [Tz_odd] at hc
  rcases Int.even_or_odd' k with ⟨j, hj | hj⟩ <;> subst hj
  · right
    rw [Tz_even] at hc
    push_cast at hk hc ⊢
    linear_combination hk + 2 * hc
  · left
    rw [Tz_odd] at hc
    push_cast at hk hc
    linear_combination 3 * hk + 2 * hc

/-- Two distinct points of an infinite set. -/
theorem two_points {D : Set ℤ} (hD : D.Infinite) : ∃ a ∈ D, ∃ b ∈ D, a ≠ b :=
  hD.nontrivial

/-- **Even classification.** -/
theorem even_classification {A C : ℚ} {D : Set ℤ} (hD : D.Infinite)
    (heven : ∀ n ∈ D, Even n) (hcomm : ∀ n ∈ D, CommutesAt A C n) :
    C = 0 ∨ (A = 0 ∧ C = -1) := by
  by_cases hC : C = 0
  · exact Or.inl hC
  right
  have key : ∀ n ∈ D, 2 * A * n + C + 1 = 0 := fun n hn =>
    (even_point (heven n hn) (hcomm n hn)).resolve_left hC
  obtain ⟨a, ha, b, hb, hab⟩ := two_points hD
  have h1 := key a ha
  have h2 := key b hb
  have hne : ((a : ℚ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hA : A = 0 := by
    have : 2 * A * ((a : ℚ) - b) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  refine ⟨hA, ?_⟩
  rw [hA] at h1
  linarith

/-- **Odd classification.** -/
theorem odd_classification {A C : ℚ} {D : Set ℤ} (hD : D.Infinite)
    (hodd : ∀ n ∈ D, Odd n) (hcomm : ∀ n ∈ D, CommutesAt A C n) :
    A - C = 1 ∨ (A = 0 ∧ C = 0) := by
  by_cases h1 : A - C = 1
  · exact Or.inl h1
  right
  have key : ∀ n ∈ D, 2 * A * n + A + C = 0 := fun n hn =>
    (odd_point (hodd n hn) (hcomm n hn)).resolve_left h1
  obtain ⟨a, ha, b, hb, hab⟩ := two_points hD
  have e1 := key a ha
  have e2 := key b hb
  have hne : ((a : ℚ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hA : A = 0 := by
    have : 2 * A * ((a : ℚ) - b) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  refine ⟨hA, ?_⟩
  rw [hA] at e1
  linarith

/-- The constant `-1` commutes with `T` everywhere. -/
theorem const_neg_one_commutes (n : ℤ) : CommutesAt 0 (-1) n :=
  ⟨-1, by first | (push_cast; ring) | simp, by
    have : Tz (-1) = -1 := by first | decide | rfl | (unfold Tz; norm_num) | (unfold Tz; decide)
    rw [this]; first | (push_cast; ring) | simp⟩

/-- The constant `0` commutes with `T` everywhere. -/
theorem const_zero_commutes (n : ℤ) : CommutesAt 0 0 n :=
  ⟨0, by first | (push_cast; ring) | simp, by
    have : Tz 0 = 0 := by first | decide | rfl | (unfold Tz; norm_num) | (unfold Tz; decide)
    rw [this]; first | (push_cast; ring) | simp⟩

/-- **Corollary.** Commuting on infinitely many even and infinitely many odd integers, and
pair-preserving `α(9B - 1) = 9 α(B) - 1` at one `B`, forces `α = id`. -/
theorem identity_of_commuting_pair {A C : ℚ} {D₀ D₁ : Set ℤ}
    (h₀ : D₀.Infinite) (heven : ∀ n ∈ D₀, Even n) (hc₀ : ∀ n ∈ D₀, CommutesAt A C n)
    (h₁ : D₁.Infinite) (hodd : ∀ n ∈ D₁, Odd n) (hc₁ : ∀ n ∈ D₁, CommutesAt A C n)
    (B : ℤ) (hpair : A * ((9 * B - 1 : ℤ) : ℚ) + C = 9 * (A * (B : ℚ) + C) - 1) :
    A = 1 ∧ C = 0 := by
  have hp : A = 1 - 8 * C := by
    push_cast at hpair
    linear_combination (-1 : ℚ) * hpair
  rcases even_classification h₀ heven hc₀ with hC | ⟨hA, hC⟩ <;>
    rcases odd_classification h₁ hodd hc₁ with h | ⟨hA', hC'⟩
  · constructor <;> linarith
  · exfalso; rw [hA', hC'] at hp; norm_num at hp
  · exfalso; rw [hA, hC] at hp; norm_num at hp
  · exfalso; rw [hC] at hC'; norm_num at hC'

end CollatzConjecture.AffineCommuting

#print axioms CollatzConjecture.AffineCommuting.shortcutStep_cast
#print axioms CollatzConjecture.AffineCommuting.even_classification
#print axioms CollatzConjecture.AffineCommuting.odd_classification
#print axioms CollatzConjecture.AffineCommuting.identity_of_commuting_pair
