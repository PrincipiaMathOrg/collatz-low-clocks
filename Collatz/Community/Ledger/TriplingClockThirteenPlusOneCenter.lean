import Mathlib

namespace CollatzConjecture.TriplingClockThirteenPlusOneCenter

/-- The dyadic numerator of the ternary center and the number of inverse odd steps. -/
abbrev Site := ℤ × ℕ

def predecessors (halfDen : ℤ) (x : Site) : List Site :=
  let diff := x.1 - halfDen
  (x.1, x.2) :: (if diff % 3 = 0 then [(diff / 3, x.2+1)] else [])

def layer (p : ℤ) : ℕ → List Site
  | 0 => [(p,0)]
  | n+1 => (layer p n).flatMap (predecessors ((2:ℤ)^(10-n)))

def earlyMatch (p q : ℤ) (n : ℕ) : Bool :=
  let den := (2:ℤ)^(11-n)
  let ys := layer q n
  (layer p n).any fun x =>
    decide (2^n ≤ 8*3^x.2 ∧ (x.1-den)%9=0) &&
    ys.any fun y => decide (y.1=9*x.1-den ∧ x.2=y.2+2)

/- Both orientations of the exact adjacent heads, up to the integer boundary. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 500000 in
theorem noEarlyMatch : ∀ n : Fin 11,
    earlyMatch 2767 719 n = false ∧ earlyMatch 719 2767 n = false := by
  decide +kernel

theorem positiveBoundary : (layer 719 11).length = 20 ∧
    (layer 719 11).all (fun x => decide (3 ≤ x.1)) = true := by
  decide +kernel

/-- The two possible slope inequalities squeeze an admissible integer center to
    one. At that center the original ternary surcharge exceeds the parent slope. -/
theorem chargedSlope {c : ℤ} {a : ℚ} (hc : 1 ≤ c) (adm : c%9=1) (price : a≤1)
    (bounds : 9*(c:ℚ)-1 ≤ 9*a*(719/256) ∨ (c:ℚ) ≤ a*(719/256)) :
    c=1 ∧ 1 < 1048576*a := by
  have small : (c:ℚ) < 3 := by rcases bounds with h | h <;> linarith
  have hsmall : c < 3 := by exact_mod_cast small
  have one : c=1 := by omega
  refine ⟨one,?_⟩
  rcases bounds with h | h <;> rw [one] at h <;> norm_num at h <;> linarith

#print axioms noEarlyMatch
#print axioms positiveBoundary
#print axioms chargedSlope
end CollatzConjecture.TriplingClockThirteenPlusOneCenter
