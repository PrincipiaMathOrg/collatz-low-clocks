import Mathlib

/-!
Exit-form identity for signed donors.

Source part `lean-5dd63c4291cb`, Lemma 1 of `n-5f1feab349`:
for the signed shortcut step `T x = x/2` (even) /
`(3x+1)/2` (odd), all `w u : ℤ`, `b : ℕ`,
`T^[b] (2^b * w + u) = 3^(oddCount u b) * w + T^[b] u`,
where `oddCount u b` counts `j < b` with `T^[j] u` odd
(defined recursively here, which is that count), plus the
parity statement for `j < b`.

This is proved unconditionally by induction on `b`.  It
lets the growing-menu obstruction count distinct exit forms
instead of offsets, limiting StepOnS receipts on the
(2;1,4) family.  No chain from this lemma alone to
`noDivergentOrbit` or `noNontrivialCycle` is claimed.
-/

namespace CollatzConjecture.SignedExitFormCore

/-- Signed shortcut step. -/
def T (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

/-- Number of `j < b` with `T^[j] u` odd, recursively. -/
def oddCount : ℤ → ℕ → ℕ
  | _, 0 => 0
  | u, b + 1 => (if Odd u then 1 else 0) + oddCount (T u) b

theorem T_of_even {x : ℤ} (hx : Even x) : T x = x / 2 := by
  simp [T, hx]

theorem T_of_not_even {x : ℤ} (hx : ¬ Even x) :
    T x = (3 * x + 1) / 2 := by
  simp [T, hx]

/-- One-step form: shifting by `2^(b+1) * w` commutes with
one `T` step up to the stated factor. -/
theorem step_form (w u : ℤ) (b : ℕ) :
    T (2 ^ (b + 1) * w + u) =
      2 ^ b * (if Odd u then 3 * w else w) + T u := by
  rcases Int.even_or_odd u with hu | hu
  · have hnotodd : ¬ Odd u := Int.not_odd_iff_even.mpr hu
    have hueven : Even u := hu
    obtain ⟨r, hr⟩ := hu
    have harg : Even (2 ^ (b + 1) * w + u) := by
      rw [hr]
      exact ⟨2 ^ b * w + r, by rw [pow_succ]; ring⟩
    rw [T_of_even harg, T_of_even hueven]
    simp [hnotodd]
    have hA : (2 : ℤ) ^ (b + 1) * w = 2 * (2 ^ b * w) := by
      rw [pow_succ]; ring
    rw [hr, hA]
    omega
  · have hnoteven : ¬ Even u := Int.not_even_iff_odd.mpr hu
    have huodd : Odd u := hu
    obtain ⟨r, hr⟩ := hu
    have harg : ¬ Even (2 ^ (b + 1) * w + u) := by
      rw [Int.not_even_iff_odd, hr]
      exact ⟨2 ^ b * w + r, by rw [pow_succ]; ring⟩
    rw [T_of_not_even harg, T_of_not_even hnoteven]
    simp [huodd]
    have hA : (2 : ℤ) ^ (b + 1) * w = 2 * (2 ^ b * w) := by
      rw [pow_succ]; ring
    have h3 : (2 : ℤ) ^ b * (3 * w) = 3 * (2 ^ b * w) := by ring
    rw [hr, hA, h3]
    omega

/-- Exit-form identity, unconditional. -/
theorem exit_form : ∀ (b : ℕ) (w u : ℤ),
    T^[b] (2 ^ b * w + u) =
      3 ^ (oddCount u b) * w + T^[b] u := by
  intro b
  induction b with
  | zero =>
      intro w u
      simp [oddCount]
  | succ b ih =>
      intro w u
      have hstep := step_form w u b
      have hiter : T^[b + 1] (2 ^ (b + 1) * w + u) =
          T^[b] (T (2 ^ (b + 1) * w + u)) := by
        rw [Function.iterate_succ_apply]
      rw [hiter, hstep]
      rcases Int.even_or_odd u with hu | hu
      · have hnotodd : ¬ Odd u := Int.not_odd_iff_even.mpr hu
        simp only [hnotodd, if_false]
        rw [ih w (T u)]
        have hoc : oddCount u (b + 1) = oddCount (T u) b := by
          simp [oddCount, hnotodd]
        rw [hoc, Function.iterate_succ_apply]
      · simp only [hu, if_true]
        rw [ih (3 * w) (T u)]
        have hoc : oddCount u (b + 1) =
            1 + oddCount (T u) b := by
          simp [oddCount, hu]
        have hpow : (3 : ℤ) ^ (1 + oddCount (T u) b) =
            3 * 3 ^ (oddCount (T u) b) := by
          rw [pow_add]; norm_num
        rw [hoc, hpow, Function.iterate_succ_apply]
        ring

/-- Parity statement: for `j < b`, `T^[j] (2^b * w + u)`
has the same parity as `T^[j] u`. -/
theorem parity_same {b j : ℕ} (hj : j < b) (w u : ℤ) :
    Even (T^[j] (2 ^ b * w + u)) ↔ Even (T^[j] u) := by
  obtain ⟨k, hk⟩ : ∃ k, b = j + 1 + k := ⟨b - j - 1, by omega⟩
  have hsplit : (2 : ℤ) ^ b * w =
      2 ^ j * (2 ^ (k + 1) * w) := by
    rw [hk]
    rw [pow_add, pow_add]
    ring
  have hform := exit_form j (2 ^ (k + 1) * w) u
  rw [hsplit] at *
  rw [hform]
  have heven : Even (3 ^ (oddCount u j) * (2 ^ (k + 1) * w)) := by
    apply Even.mul_left
    exact ⟨2 ^ k * w, by rw [pow_succ]; ring⟩
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h
    obtain ⟨s, hs⟩ := heven
    exact ⟨r - s, by omega⟩
  · intro h
    exact heven.add h
end CollatzConjecture.SignedExitFormCore
