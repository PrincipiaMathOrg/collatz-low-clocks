import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.CofinalPositiveMarksCore

/- Abstract conditional core for lean-78d5fe884e70
(Cofinal positive marks inverse branch selection, n-29f5a8bf32).

Proved from the stated hypotheses alone:
(1) if a set `S ⊆ ℕ` of selected owners is infinite, then it is
    cofinal: for every bound `N` there is `x ∈ S` with `N ≤ x`;
(2) if every selected owner carries a primitive terminal and an
    inverse-branch guard (abstract predicates), then cofinally
    many owners carry both;
(3) obstruction form: if selected owners are bounded above,
    the selected set is finite.
NOT proved here: existence of cofinally many nonmerged
companion-five owners, primitive terminals, inverse branch
guards, or any obstruction invariant for actual quantities.
Collatz is not proved. -/

theorem cofinal_of_infinite {S : Set ℕ} (hS : S.Infinite) (N : ℕ) :
    ∃ x ∈ S, N ≤ x := by
  by_contra hc
  push_neg at hc
  exact hS (Set.finite_lt_nat N |>.subset
    (fun x hx => by
      have := hc x hx
      omega))

theorem cofinal_marks {S : Set ℕ} {P Q : ℕ → Prop}
    (hS : S.Infinite) (hP : ∀ x ∈ S, P x) (hQ : ∀ x ∈ S, Q x)
    (N : ℕ) : ∃ x ≥ N, x ∈ S ∧ P x ∧ Q x := by
  obtain ⟨x, hxS, hxN⟩ := cofinal_of_infinite hS N
  exact ⟨x, hxN, hxS, hP x hxS, hQ x hxS⟩

theorem finite_of_bounded {S : Set ℕ} {N : ℕ}
    (h : ∀ x ∈ S, x < N) : S.Finite :=
  (Set.finite_lt_nat N).subset h

end CollatzConjecture.CofinalPositiveMarksCore
