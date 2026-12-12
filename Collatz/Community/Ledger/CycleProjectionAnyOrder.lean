import Mathlib

/-!
# Integral periodic solutions of the projected cycle recurrence, at every order

For integers `A, B` with `IsCoprime A B`, an order `d > 0` with `A^d ≠ B^d`, and a
`d`-periodic forcing `u`, the recurrence `A * x (i+1) - B * x i = u i` has a
`d`-periodic integer solution iff the single congruence
`(A^d - B^d) ∣ W d 0` holds, where `W` is the twisted forcing sum
`W 0 j = 0`, `W (n+1) j = B * W n j + A^n * u (n+j)`,
i.e. `W n j = ∑_{i<n} A^i * B^(n-1-i) * u (i+j)`.

This is the all-order form of `CycleOrderThree.projection_integrality_iff`
(order three, there under the extra hypothesis `IsCoprime 3 (A-B)`), and it
needs no hypothesis on `A - B`. The spread cutoff at every order is
`CyclicLatticeCrossing.constant_of_lattice_span` (with `g = 1`).
Part explore-gcd-period (Cycle arithmetic route).
-/

namespace CollatzConjecture.CycleProjectionAnyOrder

/-- The twisted forcing sum. -/
def W (A B : ℤ) (u : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, j => B * W A B u n j + A^n * u (n+j)

theorem W_eq_sum (A B : ℤ) (u : ℕ → ℤ) (n j : ℕ) :
    W A B u n j = ∑ i ∈ Finset.range n, A^i * B^(n-1-i) * u (i+j) := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [W, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e : n+1-1-i = (n-1-i)+1 := by omega
      rw [e, pow_succ]
      ring
    · have e : n+1-1-n = 0 := by omega
      rw [e]
      ring

/-- Iterating the recurrence `n` times. -/
theorem iterate_rec {A B : ℤ} {u x : ℕ → ℤ} (h : ∀ i, A * x (i+1) - B * x i = u i)
    (n j : ℕ) : A^n * x (j+n) = B^n * x j + W A B u n j := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have hs := h (j+n)
    rw [W, show j+(n+1) = (j+n)+1 by omega, pow_succ,
      show n+j = j+n by omega]
    calc A^n*A*x (j+n+1) = A^n*(A*x (j+n+1)) := by ring
      _ = A^n*(B*x (j+n) + u (j+n)) := by rw [← hs]; ring
      _ = B*(A^n*x (j+n)) + A^n*u (j+n) := by ring
      _ = _ := by rw [ih]; ring

/-- The shift identity of the twisted sum. -/
theorem W_shift (A B : ℤ) (u : ℕ → ℤ) (n j : ℕ) :
    A * W A B u n (j+1) = B * W A B u n j + A^n * u (n+j) - B^n * u j := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    simp only [W]
    rw [show n+(j+1) = (n+1)+j by omega]
    calc A*(B*W A B u n (j+1) + A^n*u ((n+1)+j))
        = B*(A*W A B u n (j+1)) + A^(n+1)*u ((n+1)+j) := by ring
      _ = _ := by rw [ih]; ring

theorem W_periodic {A B : ℤ} {u : ℕ → ℤ} {d : ℕ} (hu : ∀ i, u (i+d) = u i)
    (n j : ℕ) : W A B u n (j+d) = W A B u n j := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    simp only [W, ih]
    rw [show n+(j+d) = (n+j)+d by omega, hu]

/-- **Exact integrality of the order-`d` projection.** -/
theorem periodic_solution_iff {A B : ℤ} (cop : IsCoprime A B) {d : ℕ}
    (hN : A^d ≠ B^d) (u : ℕ → ℤ) (hu : ∀ i, u (i+d) = u i) :
    (∃ x : ℕ → ℤ, (∀ i, x (i+d) = x i) ∧ ∀ i, A * x (i+1) - B * x i = u i) ↔
      (A^d - B^d) ∣ W A B u d 0 := by
  have hN0 : A^d - B^d ≠ 0 := sub_ne_zero.mpr hN
  constructor
  · rintro ⟨x, px, hx⟩
    refine ⟨x 0, ?_⟩
    have it := iterate_rec hx d 0
    have p := px 0
    rw [zero_add] at p it
    rw [p] at it
    linear_combination -it
  · intro hdiv
    have copN : IsCoprime (A^d - B^d) A := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp at hN
      · have c1 : IsCoprime A (B^d) := cop.pow_right
        have c2 : IsCoprime A (-(B^d) + A * A^(d-1)) := c1.neg_right.add_mul_left_right _
        have e : -(B^d) + A * A^(d-1) = A^d - B^d := by
          rw [← pow_succ', show d-1+1 = d by omega]; ring
        rw [e] at c2
        exact c2.symm
    have all : ∀ j, (A^d - B^d) ∣ W A B u d j := by
      intro j
      induction j with
      | zero => exact hdiv
      | succ j ih =>
        have sh := W_shift A B u d j
        rw [show d+j = j+d by omega, hu] at sh
        have : (A^d - B^d) ∣ A * W A B u d (j+1) := by
          rw [sh]
          obtain ⟨c, hc⟩ := ih
          exact ⟨B*c + u j, by rw [hc]; ring⟩
        exact copN.dvd_of_dvd_mul_left this
    choose x hx using all
    refine ⟨x, ?_, ?_⟩
    · intro i
      apply mul_left_cancel₀ hN0
      rw [← hx, ← hx, W_periodic hu]
    · intro i
      apply mul_left_cancel₀ hN0
      have sh := W_shift A B u d i
      rw [show d+i = i+d by omega, hu, hx, hx] at sh
      linear_combination sh

#print axioms W_eq_sum
#print axioms iterate_rec
#print axioms periodic_solution_iff

end CollatzConjecture.CycleProjectionAnyOrder
