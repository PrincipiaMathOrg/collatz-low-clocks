import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.SplitResidueCore

/- Split residue identity core for lean-2e52a98b6a54.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem split_sum {a b total : ℚ} (h : a + b = total) :
    a = total - b := by linarith
theorem complement {a total : ℚ} (h : 0 ≤ a) (h2 : a ≤ total) :
    0 ≤ total - a := by linarith
theorem face_bound {a total : ℚ} (h : 0 ≤ a) (h2 : a ≤ total) :
    a ≤ total ∧ total - a ≤ total := ⟨h2, by linarith⟩
theorem equidist_exact {n : ℕ} (hn : 0 < n) :
    (n:ℚ) * (1 / n) = 1 := by
  field_simp
theorem block_split_three {a b c total : ℚ}
    (h : a + b + c = total) : a + b = total - c := by linarith
theorem residue_class_count {k : ℕ} : k % 2 = 0 ∨ k % 2 = 1 := by omega
theorem trivial_bound {x M : ℚ} (h : |x| ≤ M) : -M ≤ x ∧ x ≤ M :=
  abs_le.mp h

end CollatzConjecture.SplitResidueCore
