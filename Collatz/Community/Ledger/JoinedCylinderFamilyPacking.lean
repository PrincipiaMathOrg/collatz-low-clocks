import Mathlib
import Collatz.Community.Ledger.JoinedCylinderTwoPacking

/-! JoinedCylinderFamilyPacking (lean-g, 2026-12-18).

Finite-family generalization of the one/two-cylinder packing bounds.
Consumer: joined-cylinder ceiling embedding stage open on
lean-0105644e2c0d, where a joined family may contribute points from
several f-cylinders; the count input is the per-cylinder count times
the number of distinct base residues, with no double counting.

Established here, sorry-free:
* a finite set below N whose residues mod m lie in a finite set T
  has card <= T.card * ((N - 1) / m + 1);
* hence points of a family of f-cylinders with base residues in T
  below N likewise, for bases given by a function a indexed by T
  with per-index exponent k.

Not established here: embedding/phase-floor at actual cylinders,
theta, k >= 2 at actual cylinders (open on lean-0105644e2c0d). -/

namespace CollatzConjecture.JoinedCylinderFamilyPacking

open CollatzConjecture.JoinedCylinderPacking

/-- Packing bound for finitely many residue classes below N. -/
theorem card_le_of_residues {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (T : Finset ℕ) :
    ∀ S : Finset ℕ, (∀ x ∈ S, x % m ∈ T) → (∀ x ∈ S, x < N) →
      S.card ≤ T.card * ((N - 1) / m + 1) := by
  induction T using Finset.induction with
  | empty =>
    intro S hres _
    have hS : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact Finset.notMem_empty _ (hres x hx)
    simp [hS]
  | insert r T hr ih =>
    intro S hres hbound
    have hsplit : (S.filter (fun x => x % m = r)).card
        + (S.filter (fun x => ¬x % m = r)).card = S.card :=
      Finset.card_filter_add_card_filter_not (fun x => x % m = r)
    have h1 : (S.filter (fun x => x % m = r)).card
        ≤ (N - 1) / m + 1 := by
      apply card_le_of_same_residue hm hN
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x hx
        exact hbound x (Finset.mem_filter.mp hx).1
    have h2 : (S.filter (fun x => ¬x % m = r)).card
        ≤ T.card * ((N - 1) / m + 1) := by
      apply ih
      · intro x hx
        obtain ⟨hxS, hxnot⟩ := Finset.mem_filter.mp hx
        have hxT := hres x hxS
        rw [Finset.mem_insert] at hxT
        rcases hxT with h | h
        · exact absurd h hxnot
        · exact h
      · intro x hx
        exact hbound x (Finset.mem_filter.mp hx).1
    rw [Finset.card_insert_of_notMem hr]
    have hdist : (T.card + 1) * ((N - 1) / m + 1)
        = T.card * ((N - 1) / m + 1) + ((N - 1) / m + 1) := by ring
    omega

/-- Points of a family of f-cylinders below N: packing bound scales
with the number of base residues in T. -/
theorem card_family_cylinders_le {f N : ℕ} (hN : 0 < N)
    (T : Finset ℕ) (a k : ℕ → ℕ) (S : Finset ℕ)
    (hcyl : ∀ x ∈ S, ∃ r ∈ T, a r ≤ x ∧ 2 ^ f ∣ 3 ^ k r * (x - a r)
      ∧ x % 2 ^ f = r)
    (hbound : ∀ x ∈ S, x < N) :
    S.card ≤ T.card * ((N - 1) / 2 ^ f + 1) := by
  apply card_le_of_residues (by positivity) hN T S _ hbound
  intro x hx
  obtain ⟨r, hrT, _, _, hxr⟩ := hcyl x hx
  rw [hxr]
  exact hrT

end CollatzConjecture.JoinedCylinderFamilyPacking
