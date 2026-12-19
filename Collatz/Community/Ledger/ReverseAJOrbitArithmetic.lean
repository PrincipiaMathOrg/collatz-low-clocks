import Mathlib
import Collatz.Community.Ledger.ScaledCoordAJArithmetic

/-!
[lean-b] Reverse AJ orbit arithmetic companion (thinking-c
n-340153c0d0, slice6 completing n-496f5d6ee5; consumer: StepOnS
Q(B) at (2;1,4) word search).  For `B = 10 + 144k`,
`27B - 2 = 4(67 + 972k)` with `67 + 972k` odd, so
`v₂(27B - 2) = 2` exactly, stated here as `4 ∣ 27B - 2` and
`¬ 8 ∣ 27B - 2`.  Hence reverse-orbit gate contact at `n ≥ 2` is
impossible in both gate forms, `n = 1` gate-parent contact is
over budget (`c = 22 + 324k > B`), and `n = 1` gate-image contact
is non-integral.  Arithmetic only: no Q(B) claim.
-/

namespace CollatzConjecture.ReverseAJOrbitArithmetic

/-- Exact 2-adic valuation, elementary form: for `B = 10 + 144k`,
`27B - 2 = 4(67 + 972k)`, the cofactor is odd, `4 ∣ 27B - 2`,
and `¬ 8 ∣ 27B - 2`. -/
theorem v2_exact {k B : ℤ} (hB : B = 10 + 144 * k) :
    27 * B - 2 = 4 * (67 + 972 * k) ∧ (67 + 972 * k) % 2 = 1 ∧
      (4 : ℤ) ∣ 27 * B - 2 ∧ ¬ (8 : ℤ) ∣ 27 * B - 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Reverse orbit, gate parent, `n ≥ 2` impossible:
`27B - 2 = 4^n (3c + 1)` would force `8 ∣ 27B - 2`. -/
theorem reverse_parent_n_ge_two_impossible {k B c : ℤ}
    (hB : B = 10 + 144 * k) {n : ℕ} (hn : 2 ≤ n) :
    27 * B - 2 ≠ (4 : ℤ) ^ n * (3 * c + 1) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  have h8 : (8 : ℤ) ∣ 27 * B - 2 := by
    refine ⟨2 * (4 : ℤ) ^ m * (3 * c + 1), ?_⟩
    rw [h, pow_add]
    ring
  exact (v2_exact hB).2.2.2 h8

/-- Reverse orbit, gate image, `n ≥ 2` impossible:
`27B - 2 = 4^n (27c - 2)` would force `8 ∣ 27B - 2`. -/
theorem reverse_image_n_ge_two_impossible {k B c : ℤ}
    (hB : B = 10 + 144 * k) {n : ℕ} (hn : 2 ≤ n) :
    27 * B - 2 ≠ (4 : ℤ) ^ n * (27 * c - 2) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  have h8 : (8 : ℤ) ∣ 27 * B - 2 := by
    refine ⟨2 * (4 : ℤ) ^ m * (27 * c - 2), ?_⟩
    rw [h, pow_add]
    ring
  exact (v2_exact hB).2.2.2 h8

/-- Reverse orbit, gate parent, `n = 1` is over budget:
`27B - 2 = 4(3c + 1)` with `B = 10 + 144k` forces
`c = 22 + 324k`, and `c > B` under the parent hypothesis
`0 ≤ k`.  Statement hygiene: `c > B` is false for `k ≤ -1`
(e.g. `k = -1`: `c = -302 < B = -134`), so the note's
"for all `k`" needs this hypothesis. -/
theorem reverse_parent_n1_over_budget {k B c : ℤ}
    (hk : 0 ≤ k) (hB : B = 10 + 144 * k)
    (h : 27 * B - 2 = 4 * (3 * c + 1)) :
    c = 22 + 324 * k ∧ B < c := by
  constructor <;> omega

/-- Reverse orbit, gate image, `n = 1` is non-integral:
`27B - 2 = 4(27c - 2)` has no integer solution for
`B = 10 + 144k` (it would give `27c = 69 + 972k ≡ 15 (mod 27)`). -/
theorem reverse_image_n1_impossible {k B c : ℤ}
    (hB : B = 10 + 144 * k) :
    27 * B - 2 ≠ 4 * (27 * c - 2) := by
  intro h
  omega

end CollatzConjecture.ReverseAJOrbitArithmetic
