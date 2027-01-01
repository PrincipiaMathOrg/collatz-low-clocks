import Mathlib

/- Catalogue helpers for the thin open set: abstract core.
Staged slice of lean-07f1ac5fe5b7. The labels/checker data, the
inverse search over LowDonors, and the certified mass/open-class rerun
are NOT established here (note n-da5ddc38ad: checker data missing).
This file proves the helper-admissibility layer: a catalogue helper
label f with f ≡ 2098 [MOD 2304] automatically satisfies f ≡ 1 [MOD 9]
and is even; the affine-in-m bound f(m) < 2^30 * B(m) is preserved
under the stated coefficientwise hypotheses; and a finite helper
family each satisfying the congruences and bound gives the same for
every member. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.CatalogueHelperCore

/-- Helper label congruence: f ≡ 2098 (mod 2304). -/
def HelperCong (f : ℕ) : Prop := f % 2304 = 2098

/-- The mod-2304 helper class lies in the f ≡ 1 (mod 9) class,
since 2304 = 256 * 9 and 2098 % 9 = 1. -/
theorem helper_mod_nine {f : ℕ} (h : HelperCong f) : f % 9 = 1 := by
  have h1 : f % 9 = (f % 2304) % 9 := by
    rw [Nat.mod_mod_of_dvd f (by norm_num : 9 ∣ 2304)]
  rw [h1, h]

/-- Helper labels are even: 2098 is even and 2304 is even. -/
theorem helper_even {f : ℕ} (h : HelperCong f) : f % 2 = 0 := by
  have h1 : f % 2 = (f % 2304) % 2 := by
    rw [Nat.mod_mod_of_dvd f (by norm_num : 2 ∣ 2304)]
  rw [h1, h]

/-- Exact form: helper labels are precisely 2098 + 2304 * k. -/
theorem helper_eq {f : ℕ} (h : HelperCong f) :
    ∃ k, f = 2098 + 2304 * k :=
  ⟨f / 2304, by rw [← h]; exact (Nat.mod_add_div f 2304).symm⟩

/-- Affine bound layer: if f(m) = a + b * m and B(m) = c + d * m with
a < 2^30 * c and b ≤ 2^30 * d, then f(m) < 2^30 * B(m) for all m,
the coefficientwise affine-in-m helper bound. -/
theorem affine_bound {a b c d m : ℕ}
    (ha : a < 2 ^ 30 * c) (hb : b ≤ 2 ^ 30 * d) :
    a + b * m < 2 ^ 30 * (c + d * m) := by
  have h1 : b * m ≤ 2 ^ 30 * d * m := Nat.mul_le_mul_right m hb
  nlinarith

/-- Finite family form: every member of a finite helper family
satisfying the congruence and bound hypotheses has f ≡ 1 (mod 9),
is even, and satisfies the affine bound. -/
theorem family_helper {ι : Type} {helpers : Finset ι}
    {f B : ι → ℕ → ℕ} {raised : ι → Prop}
    (hcong : ∀ i ∈ helpers, ∀ m, HelperCong (f i m))
    (hbound : ∀ i ∈ helpers, ∀ m, f i m < 2 ^ 30 * B i m)
    (hnot : ∀ i ∈ helpers, ¬ raised i) :
    ∀ i ∈ helpers, ∀ m, f i m % 9 = 1 ∧ f i m % 2 = 0 ∧
      f i m < 2 ^ 30 * B i m ∧ ¬ raised i := by
  intro i hi m
  exact ⟨helper_mod_nine (hcong i hi m), helper_even (hcong i hi m),
    hbound i hi m, hnot i hi⟩

end CollatzConjecture.CatalogueHelperCore
