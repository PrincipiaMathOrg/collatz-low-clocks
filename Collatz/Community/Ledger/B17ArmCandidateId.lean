import Mathlib
import Collatz.Community.Ledger.B17ArmAffineBound

/-! B17 arm matching step 7 (delegate lean-514db225444d, lean-h).
Candidate identification: if the visited certificate node
`(u, v)` for bounds `(B, N)` has `C * u` equal to the affine
numerator `A1 + A2 * t`, `B = B0 + sB * t`, and the second arm
`C * v / N` equal to `vnum / Nden` as naturals cross-multiplied
in the form `C * v = vnum` and `N = Nden`, then
`candidate B N u v` is exactly the affine max expression whose
`< 4` bound is `row_candidateAffine_lt_four` (land2).

Guards: proving the hypotheses for the 58 rows (affine endpoint
`u_d(t)`, slope endpoint `v_d(S)`, `B(t)`, `N(S)` forms) is NOT
done here; c1 <= 3 is not established until they land. -/

namespace B17ArmMatching

theorem candidate_eq_affine {B N u v A1 A2 B0 sB vnum Nden t : Nat}
    (hu : C * u = A1 + A2 * t)
    (hB : B = B0 + sB * t)
    (hv : C * v = vnum)
    (hN : N = Nden) :
    candidate B N u v
      = max (((A1 : ℝ) + (A2 : ℝ) * (t : ℝ))
            / ((B0 : ℝ) + (sB : ℝ) * (t : ℝ)))
          ((vnum : ℝ) / (Nden : ℝ)) := by
  unfold candidate
  congr 1
  · congr 1
    · have h : ((C * u : Nat) : ℝ) = (A1 : ℝ) + (A2 : ℝ) * (t : ℝ) := by
        rw [hu]; push_cast; ring
      exact h
    · rw [hB]; push_cast; ring
  · congr 1
    · rw [hv]
    · rw [hN]

theorem candidate_lt_four_of_affine
    {B N u v A1 A2 B0 sB vnum Nden t : Nat}
    (hu : C * u = A1 + A2 * t)
    (hB : B = B0 + sB * t)
    (hv : C * v = vnum)
    (hN : N = Nden)
    (h4 : max (((A1 : ℝ) + (A2 : ℝ) * (t : ℝ))
            / ((B0 : ℝ) + (sB : ℝ) * (t : ℝ)))
          ((vnum : ℝ) / (Nden : ℝ)) < 4) :
    candidate B N u v < 4 := by
  rw [candidate_eq_affine hu hB hv hN]
  exact h4

end B17ArmMatching
