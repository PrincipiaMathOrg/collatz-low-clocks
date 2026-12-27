import Collatz.Community.Ledger.OriginalElasticInversePair
import Collatz.Community.Ledger.OriginalTernaryReturnWords

/-! # The three elastic descents as letters returning to the original pair

Increasing the parent by a full ternary period increases its child by
nine times a power of two. This allows each descent to deliver any
prescribed admissible ternary digits for the next descent.
-/
namespace CollatzConjecture.OriginalElasticInverseLetter

open OriginalElasticInversePair (Branch base child Address Return address_class at_index headMass intercept)
open OriginalTernaryReturnWords (Letter lift_progression)
open private select_index from Collatz.Community.Ledger.OriginalElasticInversePair

structure Edge (b : Branch) (n Y C : ℕ) : Prop where
  address : Address b n Y
  result : Return n Y C
  profile : C%144=base b%144
  balance : 3^(n+11)*C+(3^n*intercept b+5*2^(n+12))=2^(n+17)*Y

private theorem at_parameter {b : Branch} {n Y t : ℕ} (phase : Address b n Y)
    (idx : 2^n*(32*Y-5)=3^n*(headMass b+3^13*t)) : Edge b n Y (child b t) := by
  have room : 5≤32*Y := by have mark : Y%27=1 := phase.mod27;omega
  have aff : 3^11*child b t+intercept b=2^12*(headMass b+3^13*t) := by
    cases b <;> dsimp only [child,base,intercept,headMass] <;> ring
  refine ⟨phase,at_index phase idx,?_,?_⟩
  · unfold child
    rw [show 36864*t=144*(256*t) by ring,Nat.add_mul_mod_self_left]
  · calc
      _=3^n*(3^11*child b t+intercept b)+5*2^(n+12) := by rw [pow_add];ring
      _=2^12*(3^n*(headMass b+3^13*t))+5*2^(n+12) := by rw [aff];ring
      _=2^12*(2^n*((32*Y-5)+5)) := by rw [←idx,pow_add];ring
      _=_ := by rw [Nat.sub_add_cancel room,pow_add];ring

/-- A complete arithmetic progression with a ternary-unit child stride. -/
theorem progression (b : Branch) (n : ℕ) :
    ∃ a c, a%27=1 ∧ c%9=1 ∧
      ∀ s, Edge b n (a+3^(n+13)*s) (c+9*2^(n+17)*s) := by
  obtain ⟨a,_,select⟩:=address_class b n
  have start:= (select a).mpr (Nat.ModEq.refl a)
  have mark : a%27=1 := start.mod27
  obtain ⟨t,eqn⟩:=select_index start
  refine ⟨a,child b t,mark,(at_index start eqn).admitted,fun s=>?_⟩
  have phase : Address b n (a+3^(n+13)*s) :=
    (select _).mpr (by change (a+3^(n+13)*s)%(3^(n+13))=a%(3^(n+13));rw [Nat.add_mul_mod_self_left])
  have split : 32*(a+3^(n+13)*s)-5=(32*a-5)+32*(3^(n+13)*s) := by omega
  have next : 2^n*(32*(a+3^(n+13)*s)-5)=3^n*(headMass b+3^13*(t+2^(n+5)*s)) := by
    rw [split,Nat.mul_add,eqn,pow_add (2:ℕ) n 5,pow_add (3:ℕ) n 13];ring
  have same : child b (t+2^(n+5)*s)=child b t+9*2^(n+17)*s := by
    unfold child;rw [pow_add,pow_add];ring
  exact same ▸ at_parameter phase next

def letter (b : Branch) (n : ℕ) : Letter where
  clock := n+17
  crossed := true
  edge := Edge b n
  endpoints := fun e=>⟨e.result.lower,e.result.upper_arm⟩
  lift := by
    obtain ⟨a,c,pa,pc,steps⟩:=progression b n
    exact lift_progression (q:=n+13) (u:=2^(n+17)) (by omega) (by omega) pc
      ((by decide : Nat.Coprime 3 2).pow_right _) (by positivity) steps (fun t=>(steps t).result.smaller)

#print axioms progression
#print axioms letter
end CollatzConjecture.OriginalElasticInverseLetter
