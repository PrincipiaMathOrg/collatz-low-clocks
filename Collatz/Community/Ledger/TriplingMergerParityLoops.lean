import Mathlib

namespace CollatzConjecture.TriplingMergerParityLoops

structure State where
  a : ℤ
  d : ℤ
  c : ℤ
  deriving DecidableEq, Repr

def advance (s : State) (bit : Bool) : State :=
  let i : ℤ := if bit then 1 else 0
  let j := (i+s.c)%2
  let m := 1+2*i
  let n := 1+2*j
  let g : ℤ := (s.a*n).gcd (s.d*m)
  ⟨s.a*n/g,s.d*m/g,(m*n*s.c+s.d*m*j-s.a*n*i)/(2*g)⟩

def good (s : State) : Bool := decide (s ≠ ⟨1,1,0⟩)
def loop (s : State) (bits : List Bool) : Bool :=
  ((bits.scanl advance s).all good) && decide (bits.foldl advance s = s)

def evenState : State := ⟨27,1,-16⟩
def oddState : State := ⟨9,1,-25⟩

theorem loops :
    loop evenState [false,false,false,true] = true ∧
    loop evenState [true,true,false,true,false,false] = true ∧
    loop oddState [false,false,true,true] = true ∧
    loop oddState [true,true,true,false,false] = true ∧
    [true,false,false,false,true].foldl advance ⟨81,1,0⟩ = evenState ∧
    [true,false,false,true,true,true].foldl advance ⟨81,1,0⟩ = oddState := by decide +kernel

/-- An arithmetic edge certificate transports the relation between the two arms. -/
theorem edge_sound (a d c A D C x y X Y m n i j : ℤ)
    (hd : d ≠ 0) (old : d*y=a*x+c)
    (lower : 2*X=m*x+i) (upper : 2*Y=n*y+j)
    (slopes : d*A*m = D*n*a)
    (offsets : 2*d*C = D*n*c+d*D*j-d*A*i) : D*Y=A*X+C := by
  apply mul_left_cancel₀ (show (2*d : ℤ) ≠ 0 by exact mul_ne_zero (by decide) hd)
  linear_combination d*D*upper - d*A*lower + D*n*old - x*slopes - offsets

end CollatzConjecture.TriplingMergerParityLoops
