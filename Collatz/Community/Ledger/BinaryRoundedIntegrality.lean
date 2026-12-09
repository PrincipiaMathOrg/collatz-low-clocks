import Mathlib

/-!
# Binary rounded profiles: integrality by parity

Prepared locally for Principia's `formalize-rounded-fixed-point` part.
This file does not prove either open Collatz step. A rounded profile must
retain both its binary offsets and the positivity of its derived exponents.

The successor `next` is arbitrary: the results apply in particular to a
finite cyclic schedule, without needing a global denominator argument.
-/

namespace CollatzConjecture.BinaryRounded

def roundedStep (b A : Nat) : Nat := 3 * A / 2 ^ b + 1

/-- The positive offset of an edge, when the edge lies above `3 * A`. -/
def edgeOffset (b A B : Nat) : Nat := 2 ^ b * B - 3 * A

/-- For clocks 2 and 4, the rounded equation has offsets from 1 to the clock. -/
theorem roundedStep_iff_bounds {b A B : Nat} (hb : b = 1 ∨ b = 2) :
    B = roundedStep b A ↔ 3 * A < 2 ^ b * B ∧ 2 ^ b * B ≤ 3 * A + 2 ^ b := by
  rcases hb with rfl | rfl <;> simp [roundedStep] <;> omega

/-- An exact binary offset forces the rounded equation. -/
theorem roundedStep_of_normalized {b h A B : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1)
    (hedge : 2 ^ b * B = 3 * A + 2 ^ h) : B = roundedStep b A := by
  rcases hb with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp_all [roundedStep] <;> omega

theorem normalized_iff_offset {b h A B : Nat} (hh : h = 0 ∨ h = 1) :
    2 ^ b * B = 3 * A + 2 ^ h ↔ edgeOffset b A B = 2 ^ h := by
  rcases hh with rfl | rfl <;> simp [edgeOffset] <;> omega

/-- If the offset is 2, reducing the normalized edge modulo 2 makes `A` even.
If the offset is 1, the required divisor is 1. -/
theorem binary_state_dvd {b h A B : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1)
    (hedge : 2 ^ b * B = 3 * A + 2 ^ h) : 2 ^ h ∣ A := by
  rcases hh with rfl | rfl
  · simp
  · have hmod : A % 2 = 0 := by
      rcases hb with rfl | rfl <;> simp_all <;> omega
    simpa using Nat.dvd_of_mod_eq_zero hmod

theorem state_eq_scaled_div {b h A B : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1)
    (hedge : 2 ^ b * B = 3 * A + 2 ^ h) : A = 2 ^ h * (A / 2 ^ h) := by
  have hd := binary_state_dvd hb hh hedge
  have hm := Nat.mod_eq_zero_of_dvd hd
  have he := Nat.mod_add_div A (2 ^ h)
  simpa [hm] using he.symm

theorem divided_state_pos {b h A B : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1)
    (hedge : 2 ^ b * B = 3 * A + 2 ^ h) (hA : 0 < A) : 0 < A / 2 ^ h := by
  have hm := Nat.mod_eq_zero_of_dvd (binary_state_dvd hb hh hedge)
  rcases hh with rfl | rfl
  · simpa using hA
  · change 0 < A / 2
    have hmod : A % 2 = 0 := by simpa using hm
    omega

/-- Divisibility at the next state comes from its outgoing normalized edge.
The legal exponent condition is essential, including when the clock is 2. -/
theorem unnormalize_edge {b h h' A B : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1) (hh' : h' = 0 ∨ h' = 1)
    (hlegal : h < b + h') (hedge : 2 ^ b * B = 3 * A + 2 ^ h)
    (hnext : 2 ^ h' ∣ B) :
    2 ^ (b + h' - h) * (B / 2 ^ h') = 3 * (A / 2 ^ h) + 1 ∧
      (A / 2 ^ h) % 2 = 1 := by
  have hAmod := Nat.mod_eq_zero_of_dvd (binary_state_dvd hb hh hedge)
  have hBmod := Nat.mod_eq_zero_of_dvd hnext
  rcases hb with rfl | rfl <;> rcases hh with rfl | rfl <;>
    rcases hh' with rfl | rfl <;> simp_all <;> omega

/-- The reverse normalization uses exactly the same positive exponent. -/
theorem normalize_edge {b h h' x y : Nat}
    (hb : b = 1 ∨ b = 2) (hh : h = 0 ∨ h = 1) (hh' : h' = 0 ∨ h' = 1)
    (hlegal : h < b + h') (hedge : 2 ^ (b + h' - h) * y = 3 * x + 1) :
    2 ^ b * (2 ^ h' * y) = 3 * (2 ^ h * x) + 2 ^ h := by
  rcases hb with rfl | rfl <;> rcases hh with rfl | rfl <;>
    rcases hh' with rfl | rfl <;> simp_all <;> omega

def RoundedProfile {ι : Type} (next : ι → ι) (b h A : ι → Nat) : Prop :=
  ∀ i, A (next i) = roundedStep (b i) (A i) ∧
    edgeOffset (b i) (A i) (A (next i)) = 2 ^ h i

def IntegerProfile {ι : Type} (next : ι → ι) (b h A : ι → Nat) : Prop :=
  ∃ x : ι → Nat,
    (∀ i, 0 < x i) ∧ (∀ i, x i % 2 = 1) ∧
    (∀ i, A i = 2 ^ h i * x i) ∧
    (∀ i, 2 ^ (b i + h (next i) - h i) * x (next i) = 3 * x i + 1)

/-- The rounded criterion with both required side conditions retained.
For a finite cyclic successor this recovers positive odd integer edges
around the whole cycle. It does not exclude nontrivial cycles. -/
theorem rounded_profile_iff_integer_profile {ι : Type}
    (next : ι → ι) (b h A : ι → Nat)
    (hb : ∀ i, b i = 1 ∨ b i = 2) (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < b i + h (next i)) (hA : ∀ i, 0 < A i) :
    RoundedProfile next b h A ↔ IntegerProfile next b h A := by
  constructor
  · intro hround
    have he : ∀ i, 2 ^ b i * A (next i) = 3 * A i + 2 ^ h i := by
      intro i
      exact (normalized_iff_offset (hh i)).mpr (hround i).2
    have hd : ∀ i, 2 ^ h i ∣ A i := by
      intro i
      exact binary_state_dvd (hb i) (hh i) (he i)
    have hu := fun i => unnormalize_edge (hb i) (hh i) (hh (next i))
      (hlegal i) (he i) (hd (next i))
    refine ⟨fun i => A i / 2 ^ h i, ?_, ?_, ?_, ?_⟩
    · intro i
      exact divided_state_pos (hb i) (hh i) (he i) (hA i)
    · intro i
      exact (hu i).2
    · intro i
      exact state_eq_scaled_div (hb i) (hh i) (he i)
    · intro i
      exact (hu i).1
  · rintro ⟨x, hxpos, hxodd, hscale, hedge⟩ i
    have he : 2 ^ b i * A (next i) = 3 * A i + 2 ^ h i := by
      rw [hscale i, hscale (next i)]
      exact normalize_edge (hb i) (hh i) (hh (next i)) (hlegal i) (hedge i)
    exact ⟨roundedStep_of_normalized (hb i) (hh i) he,
      (normalized_iff_offset (hh i)).mp he⟩

/-- A raw rounded fixed point can have a nonbinary offset. -/
theorem raw_fixed_point_with_nonbinary_offset :
    roundedStep 2 3 = 3 ∧ edgeOffset 2 3 3 = 3 ∧
      ¬ (edgeOffset 2 3 3 = 1 ∨ edgeOffset 2 3 3 = 2) := by
  decide

#print axioms roundedStep_iff_bounds
#print axioms roundedStep_of_normalized
#print axioms normalized_iff_offset
#print axioms binary_state_dvd
#print axioms state_eq_scaled_div
#print axioms divided_state_pos
#print axioms unnormalize_edge
#print axioms normalize_edge
#print axioms rounded_profile_iff_integer_profile
#print axioms raw_fixed_point_with_nonbinary_offset

end CollatzConjecture.BinaryRounded
