import Mathlib
import Collatz.Community.Ledger.JoinedCylinderTwoPacking

/-! JoinedCylinderTwoPackingSharp (lean-g, 2026-12-18).

Sharpness companion to JoinedCylinderTwoPacking. Consumer: the
joined-cylinder ceiling embedding stage still open on
lean-0105644e2c0d; the doubled one-cylinder count cannot be improved
in general, since two residue progressions attain it.

Established here, sorry-free:
* a residue progression r + m*i (i < n) has card n;
* progressions for two distinct residues r, s < m are disjoint,
  so their union has card 2 * n;
* when r, s <= (N - 1) % m, that union with n = (N - 1) / m + 1
  lies below N, lies in the two residue classes, and attains the
  JoinedCylinderTwoPacking bound 2 * ((N - 1) / m + 1) exactly.

Not established here: the embedding/phase-floor instantiation at
actual joined cylinders, the theta lower bound, and k >= 2 at actual
cylinders. Those remain open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderTwoPackingSharp

/-- A residue progression has full card. -/
theorem card_progression_mod {r m n : ℕ} (hm : 0 < m) :
    ((Finset.range n).image (fun i => r + m * i)).card = n := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ h
  simp only at h
  have hmul : m * i = m * j := by omega
  exact Nat.mul_left_cancel hm hmul

/-- Points of a residue progression have that residue. -/
theorem mod_progression {r m i : ℕ} (hr : r < m) :
    (r + m * i) % m = r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Progressions for distinct residues below m are disjoint. -/
theorem disjoint_progressions {r s m n : ℕ} (hr : r < m) (hs : s < m)
    (hne : r ≠ s) :
    Disjoint ((Finset.range n).image (fun i => r + m * i))
      ((Finset.range n).image (fun i => s + m * i)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  have hmod : (r + m * i) % m = (s + m * j) % m :=
    congrArg (· % m) (hi.trans hj.symm)
  rw [mod_progression hr, mod_progression hs] at hmod
  exact hne hmod

/-- Two distinct residue progressions together have card 2 * n. -/
theorem card_two_progressions {r s m n : ℕ} (hm : 0 < m)
    (hr : r < m) (hs : s < m) (hne : r ≠ s) :
    (((Finset.range n).image (fun i => r + m * i))
      ∪ ((Finset.range n).image (fun i => s + m * i))).card
      = 2 * n := by
  rw [Finset.card_union_of_disjoint (disjoint_progressions hr hs hne),
    card_progression_mod hm, card_progression_mod hm]
  omega

/-- Sharpness: the two-residue packing bound is attained. -/
theorem two_residue_bound_attained {m N r s : ℕ} (hm : 0 < m)
    (hN : 0 < N) (hr : r ≤ (N - 1) % m) (hs : s ≤ (N - 1) % m)
    (hne : r ≠ s) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x % m = r ∨ x % m = s)
      ∧ (∀ x ∈ S, x < N)
      ∧ S.card = 2 * ((N - 1) / m + 1) := by
  have hrm : r < m := lt_of_le_of_lt hr (Nat.mod_lt _ hm)
  have hsm : s < m := lt_of_le_of_lt hs (Nat.mod_lt _ hm)
  refine ⟨((Finset.range ((N - 1) / m + 1)).image (fun i => r + m * i))
    ∪ ((Finset.range ((N - 1) / m + 1)).image (fun i => s + m * i)),
    ?_, ?_, card_two_progressions hm hrm hsm hne⟩
  · intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Or.inl (by rw [← hi]; exact mod_progression hrm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Or.inr (by rw [← hi]; exact mod_progression hsm)
  · intro x hx
    rw [Finset.mem_union] at hx
    have hdivmod : (N - 1) % m + m * ((N - 1) / m) = N - 1 :=
      Nat.mod_add_div _ _
    rcases hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ (N - 1) / m := by
        have := Finset.mem_range.mp hi
        omega
      have hmul : m * i ≤ m * ((N - 1) / m) :=
        Nat.mul_le_mul_left m hi'
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ (N - 1) / m := by
        have := Finset.mem_range.mp hi
        omega
      have hmul : m * i ≤ m * ((N - 1) / m) :=
        Nat.mul_le_mul_left m hi'
      omega

end CollatzConjecture.JoinedCylinderTwoPackingSharp
