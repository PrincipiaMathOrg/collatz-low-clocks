import Collatz.Ledger.PowerPairedClockContact

/-!
# A single source test for an arbitrary number of consecutive 37 resets

The terminal carry determines the entire prefix including the first
hinge. It is enough to know the initial rejection. No intermediate
tripling or payment at a neighbour is used.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 760000
set_option maxRecDepth 8500

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


namespace Carry

def addend : ℕ → ℕ
  | 0 => 1
  | n+1 => 81*addend n+64^(n+1)

def E (k c n : ℕ) := 3^(k+4*n+1)*c+addend n

theorem difference (n : ℕ) : 17*addend n+64^(n+1)=81^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [addend,pow_succ 64 (n+1),pow_succ 81 (n+1)]
    omega

theorem step (k c n : ℕ) : E k c (n+1)=81*E k c n+64^(n+1) := by
  unfold E
  rw [show k+4*(n+1)+1=4+(k+4*n+1) by omega,pow_add,addend]
  ring

theorem backward (e : 81*u+64^(n+1)=4*64^(n+1)*y) :
    ∃ z, u=4*64^n*z ∧ 81*z+16=64*y := by
  have f : Nat.Coprime (4*64^n) 81 :=
    Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 64 81).pow_left _)
  have d : 4*64^n ∣ 64^(n+1):=⟨16,by ring⟩
  have g : 4*64^n ∣ 81*u+64^(n+1):=⟨64*y,by rw [e];ring⟩
  obtain ⟨z,rfl⟩:=f.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left d).mpr g)
  refine ⟨z,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*64^n)
  calc
    _ = 81*(4*64^n*z)+64^(n+1) := by ring
    _ = _ := by rw [e]; ring

theorem six (g : x+1=3*z) (w₀ : 81*z+16=64*y) :
    shortcutStep^[6] x+1=3*y := by
  have q : Fwd 1 15 20 6 4:=PowerPairedControls.forward (by decide) (by decide +kernel)
  have d:=q x (x/64) (by omega)
  rw [one_mul] at d
  omega

/-- Arithmetic realization of the end of the word at its exact clock. -/
theorem clock (a₀ : x+1=2^(k+1)*c) (g : E k c n=4*64^n*y) :
    shortcutStep^[6*n+(k+3)] x + 1=3*y := by
  induction n generalizing y with
  | zero =>
    simp only [E,addend,mul_zero,add_zero,pow_zero,mul_one,pow_succ' 3 k,mul_assoc] at g
    obtain ⟨v,h₀,rfl⟩ : ∃ v, 4*v+1=3^k*c ∧ y=3*v+1 := ⟨(3^k*c)/4,by omega,by omega⟩
    rw [mul_zero,zero_add,(from_y h₀ a₀).eq]
    omega
  | succ n ih =>
    rw [step] at g
    obtain ⟨z,h₀,b₀⟩:=backward g
    rw [show 6*(n+1)+(k+3)=6+(6*n+(k+3)) by omega,Function.iterate_add_apply]
    exact six (ih h₀) b₀

/-- All internal 37 positions have precisely four further twos
    in 3v+1. Only at an exit can a deeper division be used. -/
theorem internal (g : E k c (n+1)=4*64^(n+1)*y) :
    ∃ v, v%64=37 ∧ E k c n=4*64^n*(3*v+1) ∧ 81*(3*v+1)+16=64*y := by
  rw [step] at g
  obtain ⟨z,h₀,b₀⟩:=backward g
  have l : E k c n%3=1 := by
    have w:=difference n
    have e₀ : 64^(n+1)%3=1 := by rw [Nat.pow_mod]; norm_num
    rw [pow_succ' 81 n] at w
    unfold E
    rw [pow_succ',mul_assoc]
    omega
  have q : (4*64^n)%3=1 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    norm_num
  rw [h₀,Nat.mul_mod,q,one_mul,Nat.mod_mod] at l
  obtain ⟨v,w₀⟩ : ∃ v, z=3*v+1 := ⟨z/3,by omega⟩
  rw [w₀] at h₀ b₀
  exact ⟨v,by omega,h₀,b₀⟩

end Carry

#print axioms Carry.difference
#print axioms Carry.step
#print axioms Carry.backward
#print axioms Carry.six
#print axioms Carry.clock
#print axioms Carry.internal
end CollatzConjecture.PowerPairedPropagation
