import Collatz.Community.Ledger.WeightedCentreGradeDigitLiftNow
import Collatz.Community.Ledger.WeightedCentrePhysicalUnitDigitNow

namespace CollatzConjecture.WeightedCentreWholePhaseUnitDigitNow
open Function TriplingNineStackedThree
open WeightedCentreGradeDigitLiftNow WeightedCentrePhysicalUnitDigitNow
set_option maxHeartbeats 5000000

/-- Once a live unit phase is fixed, all its three lookahead
children keep both actual inverse arms and allow any one next
residual digit. The words on a chosen child are constant for
every subsequent refinement. This is a prospective theorem of
the physical phase compiler, not a universal terminal claim. -/
theorem whole_digit (q w z c d j : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v))
    (hy : ∀ v, 3^(q+2)*y v+d=z*(2:ℕ)^(66*3^q*v))
    (hxu : x j%3≠0) (hyu : y j%3≠0) (r : Fin 3) :
    ∃ ix iy : ℕ, 0 < ix ∧ ix≤6 ∧ 0 < iy ∧ iy≤6 ∧
      ∀ v : ℕ, ∃ X Y : ℕ,
        0 < X ∧ 0 < Y ∧ X%3≠0 ∧ Y%3≠0 ∧
        shortcutStep^[6] X=x (j+9*v) ∧ shortcutStep^[6] Y=y (j+9*v) ∧
        3*X+2^(6-ix)=2^6*x (j+9*v) ∧
        3*Y+2^(6-iy)=2^6*y (j+9*v) ∧
        X%3=(Y+r.val)%3 ∧
        (x (j+9*v)≠y (j+9*v) → X≠Y) := by
  let rx : Fin 9 := ⟨x j%9,Nat.mod_lt _ (by decide)⟩
  let ry : Fin 9 := ⟨y j%9,Nat.mod_lt _ (by decide)⟩
  have hrx : rx.val%3≠0 := by dsimp [rx];omega
  have hry : ry.val%3≠0 := by dsimp [ry];omega
  obtain ⟨ix,iy,hi,hi6,hj,hj6,hw⟩ := unit_digit rx ry hrx hry r
  refine ⟨ix,iy,hi,hi6,hj,hj6,?_⟩
  intro v
  have ex := quotient_period q 2 w c x hx j v
  have ey := quotient_period q 2 z d y hy j v
  have ex' : x (j+9*v)%9=rx.val := by exact ex
  have ey' : y (j+9*v)%9=ry.val := by exact ey
  exact hw _ _ ex' ey'

/-- Affine phase update after a literal padded one-odd block.
It increments the common denominator exponent by one and retains
a constant positive offset; no parity assumption is hidden here. -/
theorem affine_update (q K w c x X i A : ℕ)
    (hx : 3^(q+2)*x+c=w*A)
    (hb : 3*X+2^(K-i)=2^K*x) :
    3^(q+3)*X+(3^(q+2)*2^(K-i)+2^K*c)=2^K*w*A := by
  calc
    _=3^(q+2)*(3*X+2^(K-i))+2^K*c := by
      rw [show q+3=q+2+1 by omega,pow_succ]
      ring
    _=2^K*(3^(q+2)*x+c) := by rw [hb];ring
    _=_ := by rw [hx];ring

#print axioms whole_digit
#print axioms affine_update
end CollatzConjecture.WeightedCentreWholePhaseUnitDigitNow
