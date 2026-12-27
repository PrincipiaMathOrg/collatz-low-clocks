import Mathlib

/-!
[lean-b] Companion to UCoordModShift (n-bcc1412fb8): parity
entry-mode arithmetic for the u-coordinate letters. A/I outputs
are even, J output is even under 8|u, D output 2u-9 is odd,
O output parity is pinned
by u/2, H output odd iff v2(u+9) = 1 in factorization form.
Abstract only; no reachability or invariant claim.
-/

namespace CollatzConjecture.UCoordParityEntry

theorem A_even (u : ℤ) : Even (4 * u) := ⟨2 * u, by ring⟩

theorem I_even {u : ℤ} (hu : 3 ∣ (u - 9)) :
    Even (2 * (u - 9) / 3) := by
  obtain ⟨s, hs⟩ := hu
  exact ⟨s, by omega⟩

/-- O output: u = 2m gives O = 3m + 9, so O odd iff m even. -/
theorem O_odd_iff {u m : ℤ} (hu : u = 2 * m) :
    Odd (3 * u / 2 + 9) ↔ Even m := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    exact ⟨t - 4 - m, by omega⟩
  · intro h
    obtain ⟨t, ht⟩ := h
    exact ⟨3 * t + 4, by omega⟩

/-- H output odd exactly in the v2(u+9) = 1 regime:
u + 9 = 2 * t with t odd gives H output t, odd; if
u + 9 = 4 * t then H output 2t is even. -/
theorem H_odd_of_v2_eq_one {u t : ℤ} (hf : u + 9 = 2 * t)
    (ht : Odd t) : (u + 9) / 2 = t ∧ Odd ((u + 9) / 2) := by
  obtain ⟨k, hk⟩ := ht
  exact ⟨by omega, ⟨k, by omega⟩⟩

theorem H_even_of_v2_ge_two {u t : ℤ} (hf : u + 9 = 4 * t) :
    (u + 9) / 2 = 2 * t ∧ Even ((u + 9) / 2) := by
  exact ⟨by omega, ⟨t, by omega⟩⟩

/-- D is the only letter besides H/O that can output odd
unconditionally: D output is always odd (restated in entry
form), while A and I outputs are never odd. -/
theorem A_not_odd (u : ℤ) : ¬ Odd (4 * u) := by
  rintro ⟨t, ht⟩; omega

theorem I_not_odd {u : ℤ} (hu : 3 ∣ (u - 9)) :
    ¬ Odd (2 * (u - 9) / 3) := by
  obtain ⟨s, hs⟩ := hu
  rintro ⟨t, ht⟩; omega

theorem J_not_odd {u : ℤ} (hu : 8 ∣ u) : ¬ Odd (u / 4) := by
  obtain ⟨m, rfl⟩ := hu
  rintro ⟨t, ht⟩; omega

/-- D output 2u - 9 is always odd (D_upper formula, 9f2f). -/
theorem D_odd (u : ℤ) : Odd (2 * u - 9) := ⟨u - 5, by ring⟩

end CollatzConjecture.UCoordParityEntry
