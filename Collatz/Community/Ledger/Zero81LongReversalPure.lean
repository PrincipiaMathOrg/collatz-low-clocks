import Collatz.Community.Ledger.Zero81LongReversalTariff

namespace CollatzConjecture.Zero81LongReversalPure
open Zero81LongReversalTariff

set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

def seed (i : Fin 4) : ℕ := ![107533000,6148422847,4507923529,8541541036] i
def omitted (i : Fin 4) : List ℕ :=
  ![[2,4,6,11,12,13,14,20,21],[0,1,6,7,10,17,18,19,26],
    [2,9,10,11,18,19,20,25,26],[0,7,8,9,14,15,18,25,26]] i

def grade (i : Fin 4) (r : Fin 27) (u : ℕ) : ℕ :=
  seed i+stride i*(r.val+27*u)

private def modulus (i : Fin 4) : ℕ := (buyer i).slope*27
private def pin (i : Fin 4) (r : Fin 27) : ℕ :=
  Nat.powMod 2 (812+66*grade i r 0) (modulus i)
private def phase (i : Fin 4) (r : Fin 27) : ℕ :=
  (pin i r-((buyer i).constant+12))/(buyer i).slope

private theorem table (i : Fin 4) (r : Fin 27) :
    pin i r = (buyer i).constant+12+(buyer i).slope*phase i r ∧
    phase i r<27 ∧
    (funded i (phase i r) ↔ r.val ∉ omitted i) ∧
    (pin i r*Nat.powMod 2 (66*(stride i*27)) (modulus i))%modulus i=pin i r := by
  delta funded
  fin_cases i <;> fin_cases r <;> decide +kernel

private theorem lift (i : Fin 4) (r : Fin 27) (u : ℕ) (allowed : r.val ∉ omitted i) :
    ∃ n, funded i n ∧ 2^(812+66*grade i r u)=B i n+12 := by
  have modPos : 0 < modulus i := by fin_cases i <;> decide +kernel
  have small : pin i r < modulus i := by
    unfold pin
    rw [Nat.powMod_def]
    exact Nat.mod_lt _ modPos
  have base : 2^(812+66*grade i r 0) ≡ pin i r [MOD modulus i] := by
    change _%_ = _%_
    rw [Nat.mod_eq_of_lt small]
    exact (Nat.powMod_def ..).symm
  have jump : pin i r*2^(66*(stride i*27)) ≡ pin i r [MOD modulus i] := by
    have factor : 2^(66*(stride i*27)) ≡
        Nat.powMod 2 (66*(stride i*27)) (modulus i) [MOD modulus i] := by
      rw [Nat.powMod_def]
      exact (Nat.mod_modEq ..).symm
    have e : (pin i r*Nat.powMod 2 (66*(stride i*27)) (modulus i))%modulus i =
        pin i r%modulus i := (table i r).2.2.2.trans (Nat.mod_eq_of_lt small).symm
    exact (factor.mul_left _).trans e
  have aligned : 2^(812+66*grade i r u) ≡ pin i r [MOD modulus i] := by
    induction u with
    | zero => exact base
    | succ u ih =>
      rw [show 812+66*grade i r (u+1) = (812+66*grade i r u)+66*(stride i*27) by
        unfold grade
        ring, pow_add]
      exact (ih.mul_right _).trans jump
  let y := 2^(812+66*grade i r u)
  have hy : y%modulus i=pin i r := Eq.trans aligned (Nat.mod_eq_of_lt small)
  have split := Nat.mod_add_div y (modulus i)
  rw [hy,(table i r).1] at split
  refine ⟨phase i r+27*(y/modulus i),?_,?_⟩
  · have ok := (table i r).2.2.1.mpr allowed
    change phase i r%27 ∉ excluded i at ok
    change (phase i r+27*(y/modulus i))%27 ∉ excluded i
    rwa [Nat.add_mul_mod_self_left]
  · change y = (buyer i).constant+(buyer i).slope*(phase i r+27*(y/modulus i))+12
    calc
      y = (buyer i).constant+12+(buyer i).slope*phase i r+modulus i*(y/modulus i) := split.symm
      _ = _ := by unfold modulus; ring

theorem removed (i : Fin 4) (r : Fin 27) (u : ℕ) (allowed : r.val ∉ omitted i) :
    Removed (2^(812+66*grade i r u)-12) := by
  obtain ⟨n,ok,eq⟩ := lift i r u allowed
  exact ⟨i,n,ok,by rw [eq,Nat.add_sub_cancel]⟩

end CollatzConjecture.Zero81LongReversalPure
