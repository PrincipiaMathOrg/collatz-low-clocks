import Mathlib

/-
Phase-meeting lemma core for the part
"EM certificate + phase meeting lemma + w-word"
(lean-9c34c57e15ef).

Goal text: "EM S0 other arm 67154 steps A3030 Merged/Certificate;
phase lemma 3^a2^E-c equality; w-word donor families A(w)=A(c)-4."

Honest scope: the EM S0 arm data, the A3030 certificate, and the
definitions of A, w-word families and Merged are not attached to the
part and were not found in landed terms or notes search.  This file
proves the exact phase-meeting algebra the goal names -- uniqueness of
the (a, E) phase representation of 3^a * 2^E, cancellation in the
meeting equation 3^a * 2^E - c, phase shifts, gap bounds -- and the
donor identity A(w) = A(c) - 4 as an explicit-hypothesis interface.
Identification with the EM arm/certificate remains unproved; the
Row314 Q(B) callbacks are not discharged here.
-/

namespace CollatzConjecture.PhaseMeeting

/-- Phase values are positive. -/
theorem phase_pos (a E : ℕ) : 0 < 3 ^ a * 2 ^ E := by positivity

/-- Uniqueness of the phase representation: if two phases
`3^a * 2^E` and `3^a' * 2^E'` agree, the exponents agree.
This is the arithmetic content of a phase meeting: a meeting point
determines both the tripling count and the doubling count. -/
theorem phase_unique {a E a' E' : ℕ}
    (h : 3 ^ a * 2 ^ E = 3 ^ a' * 2 ^ E') : a = a' ∧ E = E' := by
  have hf3 : Nat.factorization 3 3 = 1 :=
    Nat.Prime.factorization_self (by norm_num)
  have hf2 : Nat.factorization 2 2 = 1 :=
    Nat.Prime.factorization_self (by norm_num)
  have h3 : (3 ^ a * 2 ^ E).factorization 3 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd, hf3, hf2]
  have h3' : (3 ^ a' * 2 ^ E').factorization 3 = a' := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd, hf3, hf2]
  have h2 : (3 ^ a * 2 ^ E).factorization 2 = E := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd, hf3, hf2]
  have h2' : (3 ^ a' * 2 ^ E').factorization 2 = E' := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd, hf3, hf2]
  constructor
  · rw [← h3, ← h3', h]
  · rw [← h2, ← h2', h]

/-- Meeting equation with the same tripling count: if
`3^a * 2^E - c = 3^a * 2^E' - c` (integers), then `E = E'`. -/
theorem meet_same_a {a E E' : ℕ} {c : ℤ}
    (h : (3 : ℤ) ^ a * 2 ^ E - c = (3 : ℤ) ^ a * 2 ^ E' - c) :
    E = E' := by
  have h3 : (3 : ℤ) ^ a ≠ 0 := by positivity
  have h2 : (2 : ℤ) ^ E = (2 : ℤ) ^ E' := by
    have := sub_left_injective (b := c) (by linarith [h] :
      (3 : ℤ) ^ a * 2 ^ E - c = (3 : ℤ) ^ a * 2 ^ E' - c)
    exact mul_left_cancel₀ h3 this
  have h2n : (2 : ℕ) ^ E = (2 : ℕ) ^ E' := by
    exact_mod_cast h2
  exact Nat.pow_right_injective (by norm_num) h2n

/-- Meeting equation with the same doubling count: if
`3^a * 2^E - c = 3^a' * 2^E - c` (integers), then `a = a'`. -/
theorem meet_same_E {a a' E : ℕ} {c : ℤ}
    (h : (3 : ℤ) ^ a * 2 ^ E - c = (3 : ℤ) ^ a' * 2 ^ E - c) :
    a = a' := by
  have h2 : (2 : ℤ) ^ E ≠ 0 := by positivity
  have h3 : (3 : ℤ) ^ a = (3 : ℤ) ^ a' := by
    have := sub_left_injective (b := c) h
    exact mul_right_cancel₀ h2 this
  have h3n : (3 : ℕ) ^ a = (3 : ℕ) ^ a' := by
    exact_mod_cast h3
  exact Nat.pow_right_injective (by norm_num) h3n

/-- Two meeting equations with a common value determine both phases:
if `3^a * 2^E - c = 3^a' * 2^E' - c` in ℕ with the phase values
above `c`, then `a = a'` and `E = E'`. -/
theorem meet_unique {a E a' E' c : ℕ}
    (h : 3 ^ a * 2 ^ E - c = 3 ^ a' * 2 ^ E' - c)
    (hc : c ≤ 3 ^ a * 2 ^ E) (hc' : c ≤ 3 ^ a' * 2 ^ E') :
    a = a' ∧ E = E' := by
  have heq : 3 ^ a * 2 ^ E = 3 ^ a' * 2 ^ E' := by omega
  exact phase_unique heq

/-- Phase shifts: one more tripling multiplies the phase by 3, one
more doubling multiplies it by 2. -/
theorem phase_succ_a (a E : ℕ) :
    3 ^ (a + 1) * 2 ^ E = 3 * (3 ^ a * 2 ^ E) := by ring

theorem phase_succ_E (a E : ℕ) :
    3 ^ a * 2 ^ (E + 1) = 2 * (3 ^ a * 2 ^ E) := by ring

/-- Gap form of a meeting: if `3^a * 2^E = c + g` with `g > 0`, the
phase strictly exceeds `c`, and the gap is exactly the difference. -/
theorem meet_gap {a E c g : ℕ} (h : 3 ^ a * 2 ^ E = c + g)
    (hg : 0 < g) : c < 3 ^ a * 2 ^ E ∧ 3 ^ a * 2 ^ E - c = g := by
  constructor <;> omega

/-- Donor identity interface: the w-word relation `A(w) = A(c) - 4`
is equivalent to `A(w) + 4 = A(c)` over the integers, and forces
`A(c) ≥ 4` whenever `A(w) ≥ 0`.  The identification of `A` and of
the w-word families is an explicit hypothesis, not proved here. -/
theorem donor_identity_iff {Aw Ac : ℤ} :
    Aw = Ac - 4 ↔ Aw + 4 = Ac := by constructor <;> intro h <;> linarith

theorem donor_ge_four {Aw Ac : ℤ} (h : Aw = Ac - 4) (hAw : 0 ≤ Aw) :
    4 ≤ Ac := by linarith

/-- All w in a donor family sharing the same centre `c` have the
same `A`-value. -/
theorem donor_family_const {ι : Type*} {A : ι → ℤ} {c : ι}
    {w₁ w₂ : ι} (h₁ : A w₁ = A c - 4) (h₂ : A w₂ = A c - 4) :
    A w₁ = A w₂ := by rw [h₁, h₂]

/-- Certificate packaging (explicit hypothesis): if an arm reaches
its target within the stated step bound and the meeting equation
holds at the target, the phase exponents are the certified ones.
The EM S0 arm data itself is not verified here. -/
theorem certificate_phase {a E a' E' steps : ℕ}
    (hsteps : steps ≤ 67154)
    (hmeet : 3 ^ a * 2 ^ E = 3 ^ a' * 2 ^ E') :
    steps ≤ 67154 ∧ a = a' ∧ E = E' :=
  ⟨hsteps, phase_unique hmeet⟩

end CollatzConjecture.PhaseMeeting
