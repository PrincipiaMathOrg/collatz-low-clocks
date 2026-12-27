import Mathlib

/-!
Odd departures on the Collatz shortcut, with the mod-12 and mod-24
readings retained. All sums here are over actual occurrences, with repetitions.
The analytic benchmark and the comparison with stopped visits are separate inputs.
-/
namespace CollatzPrimeInterface
set_option maxHeartbeats 2000000

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def odd (n : Nat) : Int := if n%2=1 then 1 else 0
def c3 (x : Nat) : Int := if x%3=1 then 1 else -1
def c4 (x : Nat) : Int := if x%4=1 then 1 else -1
def c8 (x : Nat) : Int := if x%8=1 ∨ x%8=7 then 1 else -1

/-- On units, this is the sum of four signed Dirichlet characters.
The last character is the product of those of conductors 4 and 8. -/
def H (x : Nat) : Int :=
  if x%2=0 ∨ x%3=0 then 0 else c3 x + c4 x - c8 x - c4 x*c8 x

def H12 (x : Nat) : Int :=
  if x%2=0 ∨ x%3=0 then 0 else 2*c4 x - c3 x

def F (x : Nat) : Int :=
  -(if x%3=2 then 1 else 0) -
    (if x%2=0 ∧ (x%3=1 ∨ x%4=0) then 2 else 0)

def F12 (x : Nat) : Int :=
  if x%3=2 then (if x%2=1 then 1 else -1) else 0

def loss (x : Nat) : Int := if x%24=16 then 1 else 0
def loss12 (x : Nat) : Int := if x%12=4 then 1 else 0

private theorem nextMod (x : Nat) : T (x%24)%12 = T x%12 := by
  unfold T
  split <;> split <;> omega

private theorem table : ∀ a : Fin 24, a.val%3 ≠ 0 →
    (3*odd a + H12 a + 4*loss12 a = 2+2*F12 a-2*F12 (T a)) ∧
    (4*odd a + H a + 4*loss a = 2+2*F a-2*F (T a)) := by decide

theorem tick (x : Nat) (hx : x%3 ≠ 0) :
    (3*odd x + H12 x + 4*loss12 x = 2+2*F12 x-2*F12 (T x)) ∧
    (4*odd x + H x + 4*loss x = 2+2*F x-2*F (T x)) := by
  have h := table ⟨x%24,by omega⟩ (by dsimp; omega)
  dsimp only at h
  have e3 : T (x%24)%3 = T x%3 := by have := nextMod x; omega
  have e4 : T (x%24)%4 = T x%4 := by have := nextMod x; omega
  have e2 : T (x%24)%2 = T x%2 := by have := nextMod x; omega
  have m2 : x%24%2=x%2 := by omega
  have m3 : x%24%3=x%3 := by omega
  have m4 : x%24%4=x%4 := by omega
  have m8 : x%24%8=x%8 := by omega
  have m12 : x%24%12=x%12 := by omega
  simpa only [odd,H,H12,c3,c4,c8,loss12,loss,F12,F,e3,e4,e2,m2,m3,m4,m8,m12,Nat.mod_mod] using h

theorem nextUnit {x : Nat} (hx : x%3 ≠ 0) : T x%3 ≠ 0 := by
  unfold T
  split <;> omega

def visits (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, x => f x + visits f n (T x)

def endAt : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => endAt n (T x)

theorem telescope (n x : Nat) (hx : x%3 ≠ 0) :
    (3*visits odd n x + visits H12 n x + 4*visits loss12 n x =
      2*(n:Int)+2*F12 x-2*F12 (endAt n x)) ∧
    (4*visits odd n x + visits H n x + 4*visits loss n x =
      2*(n:Int)+2*F x-2*F (endAt n x)) := by
  induction n generalizing x with
  | zero => simp [visits,endAt]
  | succ n ih =>
    have h := ih (T x) (nextUnit hx)
    have a := tick x hx
    simp only [visits,endAt]
    omega

theorem row (m x : Nat) (hx : x%3 ≠ 0) :
    4*visits odd (64*m) x + visits H (64*m) x ≤ 128*(m:Int)+6 := by
  have nonneg (n y : Nat) : 0 ≤ visits loss n y := by
    induction n generalizing y with
    | zero => exact Int.le_refl 0
    | succ n ih =>
      rw [visits]
      have h := ih (T y)
      unfold loss at *
      split <;> omega
  have bd (y : Nat) : -3 ≤ F y ∧ F y ≤ 0 := by
    unfold F
    split <;> split <;> omega
  have := (telescope (64*m) x hx).2
  have a := nonneg (64*m) x
  have b := bd x
  have c := bd (endAt (64*m) x)
  omega

/-- A is the complete-block count, G the row count, R the sum of row
budgets, J the odd count, S the sum of H and B the allowed loss. -/
theorem conditionalBound (A G R J S B : Int)
    (price : 832*A ≤ 13*R + 21*J)
    (rows : 4*J + S ≤ 128*A + 6*G)
    (transfer : 4*S ≥ -3*J - 4*B) :
    64*A ≤ 169*R + 504*G + 84*B := by omega

/-- Both signs of the meeting character can be kept separately.
Each uniform four-element packet has zero score for every multiplier. -/
theorem balancedPackets (d : Nat) :
    (H (d%24) + H ((11*d)%24) + H ((13*d)%24) + H ((23*d)%24) = 0) ∧
    (H ((5*d)%24) + H ((7*d)%24) + H ((17*d)%24) + H ((19*d)%24) = 0) := by
  have t : ∀ a : Fin 24,
      (H a.val + H ((11*a.val)%24) + H ((13*a.val)%24) + H ((23*a.val)%24) = 0) ∧
      (H ((5*a.val)%24) + H ((7*a.val)%24) + H ((17*a.val)%24) +
        H ((19*a.val)%24) = 0) := by decide
  have h := t ⟨d%24,by omega⟩
  dsimp only at h
  have mulmod (a : Nat) : (a*(d%24))%24 = (a*d)%24 := by
    exact Nat.mul_mod_mod a d 24
  simpa only [mulmod] using h

#print axioms balancedPackets
#print axioms tick
#print axioms telescope
#print axioms row
#print axioms conditionalBound
end CollatzPrimeInterface
