import Mathlib
import Collatz.Community.Ledger.B17ArmPath

/-! B17 arm matching step 5 (delegate lean-514db225444d, lean-h).
Uniform-in-parameter visit-bound lemmas for certificate path
nodes. A path node coordinate is affine in `t`
(`u(t) = u0 + su * t`, bound `B(t) = B0 + sB * t`): the visit
bound `C * u(t) <= 4 * B(t)` for all `t` follows from the
intercept bound at `t = 0` (identPath) and the slope bound
`C * su <= 4 * sB` (slope_cross + identPath normalized bound).
The second arm is `S`-uniform after cross-multiplication:
`v(S) = 2^(11+S-j+Fk) * 3^(7+o-k)` against
`N(S) = 9663676416 * 2^S = 2^(S+32) * 3^2`-form bounds reduce
to the `S`-free normalized inequality checked in identPath.

Guards: instantiating `u0, su` per path node of the 58 rows
(affinity of intermediate nodes, `m_j` formula) is NOT done
here; c1 <= 3 is not established until that instantiation and
the candidate identification land. -/

namespace B17ArmMatching

theorem visit_bound_affine {u0 su B0 sB t : Nat}
    (h0 : C * u0 ≤ 4 * B0) (hslope : C * su ≤ 4 * sB) :
    C * (u0 + su * t) ≤ 4 * (B0 + sB * t) := by
  have h1 : C * (u0 + su * t) = C * u0 + (C * su) * t := by ring
  have h2 : 4 * (B0 + sB * t) = 4 * B0 + (4 * sB) * t := by ring
  rw [h1, h2]
  exact Nat.add_le_add h0 (Nat.mul_le_mul_right t hslope)

theorem visit_bound_affine_strict {u0 su B0 sB t : Nat}
    (h0 : C * u0 < 4 * B0) (hslope : C * su ≤ 4 * sB) :
    C * (u0 + su * t) < 4 * (B0 + sB * t) := by
  have h1 : C * (u0 + su * t) = C * u0 + (C * su) * t := by ring
  have h2 : 4 * (B0 + sB * t) = 4 * B0 + (4 * sB) * t := by ring
  rw [h1, h2]
  exact Nat.add_lt_add_of_lt_of_le h0
    (Nat.mul_le_mul_right t hslope)

/-- Slope bound from the normalized identPath inequality, via
the slope cross identity shape: if `C * su * w = C * q * sB`
with `w > 0` and `C * q < 4 * w`, then `C * su < 4 * sB`
provided `sB > 0` is not needed; cancellation is by `w`. -/
theorem slope_bound_of_cross {su sB q w : Nat} (hw : 0 < w)
    (hcross : C * su * w = C * q * sB)
    (hlim : C * q < 4 * w) (hsB : 0 < sB) :
    C * su < 4 * sB := by
  by_contra h
  push_neg at h
  have h1 : (4 * sB) * w ≤ (C * su) * w :=
    Nat.mul_le_mul_right w h
  have h2 : C * q * sB < (4 * w) * sB := by
    have hlt : (C * q) * sB < (4 * w) * sB :=
      Nat.mul_lt_mul_of_pos_right hlim hsB
    calc C * q * sB = (C * q) * sB := by ring
      _ < (4 * w) * sB := hlt
  have h3 : (4 * sB) * w = (4 * w) * sB := by ring
  omega

end B17ArmMatching
