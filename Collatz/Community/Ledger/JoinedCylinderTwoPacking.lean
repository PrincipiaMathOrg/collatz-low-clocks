import Mathlib
import Collatz.Community.Ledger.JoinedCylinderWindow

/-! JoinedCylinderTwoPacking (lean-g, 2026-12-18).

Two-cylinder companion to JoinedCylinderPacking (landed
8c05744738b24aff88053b653e7eff17) and JoinedCylinderWindow.
Consumer: the joined-cylinder ceiling embedding stage still open on
lean-0105644e2c0d, where a joined pair contributes points from two
f-cylinders; the count input is the sum of the two one-cylinder
counts, with no double counting when the base residues differ.

Established here, sorry-free:
* a finite set below N whose points lie in two residue classes mod m
  has card <= 2 * ((N - 1) / m + 1);
* hence points of two f-cylinders below N likewise;
* an interval [A, A+L) contains at least 2 * (L / m) points of two
  distinct residue classes mod m;
* hence at least 2 * (L / 2^f) points of two f-cylinders with
  distinct base residues in [A, A+L), for bases <= A.

Not established here: the embedding/phase-floor instantiation at
actual joined cylinders, the theta lower bound, and k >= 2 at actual
cylinders. Those remain open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderTwoPacking

open CollatzConjecture.JoinedCylinderPacking
open CollatzConjecture.JoinedCylinderWindow

/-- Two residue classes below N: packing bound doubles. -/
theorem card_le_of_two_residues {m N r s : ℕ} (hm : 0 < m) (hN : 0 < N)
    (S : Finset ℕ) (hres : ∀ x ∈ S, x % m = r ∨ x % m = s)
    (hbound : ∀ x ∈ S, x < N) :
    S.card ≤ 2 * ((N - 1) / m + 1) := by
  have hsplit : (S.filter (fun x => x % m = r)).card
      + (S.filter (fun x => ¬x % m = r)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun x => x % m = r)
  have h1 : (S.filter (fun x => x % m = r)).card ≤ (N - 1) / m + 1 := by
    apply card_le_of_same_residue hm hN
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      exact hbound x (Finset.mem_filter.mp hx).1
  have h2 : (S.filter (fun x => ¬x % m = r)).card ≤ (N - 1) / m + 1 := by
    apply card_le_of_same_residue hm hN
    · intro x hx
      obtain ⟨hxS, hxnot⟩ := Finset.mem_filter.mp hx
      rcases hres x hxS with h | h
      · exact absurd h hxnot
      · exact h
    · intro x hx
      exact hbound x (Finset.mem_filter.mp hx).1
  omega

/-- Points of two f-cylinders below N: packing bound doubles. -/
theorem card_two_cylinders_le {f k1 k2 a b N : ℕ} (hN : 0 < N)
    (S : Finset ℕ)
    (hcyl : ∀ x ∈ S, (a ≤ x ∧ 2 ^ f ∣ 3 ^ k1 * (x - a))
      ∨ (b ≤ x ∧ 2 ^ f ∣ 3 ^ k2 * (x - b)))
    (hbound : ∀ x ∈ S, x < N) :
    S.card ≤ 2 * ((N - 1) / 2 ^ f + 1) := by
  refine card_le_of_two_residues (r := a % 2 ^ f) (s := b % 2 ^ f)
    (by positivity) hN S ?_ hbound
  intro x hx
  rcases hcyl x hx with ⟨ha, h1⟩ | ⟨hb, h2⟩
  · exact Or.inl (mod_eq_of_cylinder ha h1)
  · exact Or.inr (mod_eq_of_cylinder hb h2)

/-- Two distinct residue classes in an interval: lower count doubles. -/
theorem card_filter_Ico_two_residues_ge {m A L r s : ℕ} (hm : 0 < m)
    (hr : r < m) (hs : s < m) (hne : r ≠ s) :
    2 * (L / m) ≤ ((Finset.Ico A (A + L)).filter
      (fun x => x % m = r ∨ x % m = s)).card := by
  have hsub : ((Finset.Ico A (A + L)).filter (fun x => x % m = r))
      ∪ ((Finset.Ico A (A + L)).filter (fun x => x % m = s))
      ⊆ (Finset.Ico A (A + L)).filter
        (fun x => x % m = r ∨ x % m = s) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_filter]
    rcases hx with hx | hx
    · obtain ⟨hxI, hxr⟩ := Finset.mem_filter.mp hx
      exact ⟨hxI, Or.inl hxr⟩
    · obtain ⟨hxI, hxs⟩ := Finset.mem_filter.mp hx
      exact ⟨hxI, Or.inr hxs⟩
  have hdisj : Disjoint ((Finset.Ico A (A + L)).filter (fun x => x % m = r))
      ((Finset.Ico A (A + L)).filter (fun x => x % m = s)) := by
    rw [Finset.disjoint_filter]
    intro x _ hxr hxs
    exact hne (hxr.symm.trans hxs)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have h1 := card_filter_Ico_residue_ge (m := m) (A := A) (L := L)
    (r := r) hm hr
  have h2 := card_filter_Ico_residue_ge (m := m) (A := A) (L := L)
    (r := s) hm hs
  omega

/-- Two f-cylinders with distinct base residues contribute at least
2 * (L / 2^f) points to [A, A+L), for bases <= A. The counted set is
the residue union, which contains every cylinder point in the window
and, by exists_unique_cylinder_window applied per period block, is
exactly the union of the two cylinder point sets there. -/
theorem card_filter_Ico_two_cylinders_ge {f a b A L : ℕ}
    (hne : a % 2 ^ f ≠ b % 2 ^ f) :
    2 * (L / 2 ^ f) ≤ ((Finset.Ico A (A + L)).filter
      (fun x => x % 2 ^ f = a % 2 ^ f ∨ x % 2 ^ f = b % 2 ^ f)).card :=
  card_filter_Ico_two_residues_ge (by positivity)
    (Nat.mod_lt a (by positivity)) (Nat.mod_lt b (by positivity)) hne

end CollatzConjecture.JoinedCylinderTwoPacking
