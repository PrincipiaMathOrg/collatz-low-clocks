import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.HeightOneJacobiRadix
open HeightOneSparseJacobiOriginal (Accepts actual_membership)

inductive Radix | two | three | six deriving DecidableEq

def width : Radix → ℕ | .two => 2 | .three => 3 | .six => 6
def inc2 : Radix → ℕ | .three => 0 | _ => 1
def inc3 : Radix → ℕ | .two => 0 | _ => 1
def modulus (a e : ℕ) := 2^a * 3^e

/-- All tests at R read the same complex coefficient, irrespective of the test divisor. -/
noncomputable def digit (j : Radix) (B R M : ℕ) : ℕ := by
  classical
  exact match j with
  | .two => if Accepts B R (2*M) then 0 else 1
  | .three => if Accepts B R (3*M) then 0 else if Accepts B (R+M) (3*M) then 1 else 2
  | .six =>
    let even := decide (Accepts B R (2*M))
    if Accepts B R (3*M) then (if even then 0 else 3)
    else if Accepts B (R+M) (3*M) then (if even then 4 else 1)
    else (if even then 2 else 5)

private theorem read_residue {B R M t j p : ℕ} (buyer : B=R+M*t) (pos : 0 < M)
    (small : j < p) (smooth : ∃ a e : ℕ, p*M=2^a*3^e) :
    Accepts B (R+M*j) (p*M) ↔ t%p=j := by
  obtain ⟨a,e,h⟩ := smooth
  rw [h,actual_membership,←h]
  constructor
  · rintro ⟨v,hit⟩
    have eqn : R+M*t=R+M*(j+p*v) := by rw [←buyer,hit]; ring
    have ht := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eqn)
    simp [ht,Nat.add_mod,Nat.mod_eq_of_lt small]
  · intro hit
    refine ⟨t/p,?_⟩
    have eqn : t=j+p*(t/p) := hit ▸ (Nat.mod_add_div t p).symm
    calc
      B = R+M*(j+p*(t/p)) := by rw [←eqn,buyer]
      _ = _ := by ring

theorem digit_correct {B R a e t : ℕ} (buyer : B=R+modulus a e*t) (j : Radix) :
    digit j B R (modulus a e) = t % width j := by
  have pos : 0 < modulus a e := by unfold modulus; positivity
  have two : ∃ i k : ℕ, 2*modulus a e=2^i*3^k := ⟨a+1,e,by unfold modulus; rw [pow_succ]; ring⟩
  have three : ∃ i k : ℕ, 3*modulus a e=2^i*3^k := ⟨a,e+1,by unfold modulus; rw [pow_succ]; ring⟩
  have b := read_residue buyer pos (show 0 < 2 by decide) two
  have c := read_residue buyer pos (show 0 < 3 by decide) three
  have d := read_residue buyer pos (show 1 < 3 by decide) three
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at b c d
  cases j <;> simp only [digit,width,b,c,d] <;>
    split_ifs <;> simp_all <;> omega

def period : List Radix → ℕ | [] => 1 | j::rest => width j * period rest
def charges : List Radix → ℕ | [] => 0 | j::rest => (if j = .two then 1 else 2) + charges rest

noncomputable def decode (B R a e : ℕ) : List Radix → ℕ
  | [] => 0
  | j::rest =>
    let n := digit j B R (modulus a e)
    n + width j * decode B (R+modulus a e*n) (a+inc2 j) (e+inc3 j) rest

private theorem grow (a e : ℕ) (j : Radix) :
    modulus (a+inc2 j) (e+inc3 j) = modulus a e * width j := by
  cases j <;> simp [modulus,inc2,inc3,width,pow_succ] <;> ring

theorem decode_spec {B R a e t : ℕ} (buyer : B=R+modulus a e*t) (steps : List Radix) :
    decode B R a e steps < period steps ∧
      ∃ v, t=decode B R a e steps + period steps*v := by
  induction steps generalizing R a e t with
  | nil => exact ⟨by simp [decode,period], t,by simp [decode,period]⟩
  | cons j rest ih =>
    let p := width j
    have pp : 0 < p := by cases j <;> decide
    have eqn : t=t%p + p*(t/p) := (Nat.mod_add_div t p).symm
    have next : B=(R+modulus a e*(t%p))+modulus (a+inc2 j) (e+inc3 j)*(t/p) := by
      calc B = R+modulus a e*(t%p+p*(t/p)) := by rw [←eqn,buyer]
           _ = _ := by rw [grow]; dsimp [p]; ring
    obtain ⟨bound,v,ht⟩ := ih next
    simp only [decode,period,digit_correct buyer]
    constructor
    · have small := Nat.mod_lt t pp
      have mult := Nat.mul_le_mul_left p (Nat.succ_le_of_lt bound)
      rw [Nat.mul_succ] at mult
      change t%p + p*_ < p*_
      dsimp only [p] at small mult ⊢
      omega
    · refine ⟨v,?_⟩
      calc t = t%p + p*(t/p) := eqn
           _ = _ := by rw [ht]; dsimp [p]; ring

theorem decode_mod {B R a e t : ℕ} (buyer : B=R+modulus a e*t) (steps : List Radix) :
    decode B R a e steps = t % period steps := by
  obtain ⟨lt,v,h⟩ := decode_spec buyer steps
  conv_rhs => rw [h]
  simp [Nat.add_mod,Nat.mod_eq_of_lt lt]

def q0Schedule := List.replicate 14 Radix.six ++ List.replicate 27 Radix.two

theorem q0 (t : ℕ) :
    decode (154+144*t) 154 4 2 q0Schedule = t % 10517860061584293888 ∧
      charges q0Schedule = 55 := by
  have h := decode_mod (B:=154+144*t) (R:=154) (a:=4) (e:=2) (t:=t) rfl q0Schedule
  exact ⟨h,by decide⟩

def b14Schedule := List.replicate 33 Radix.six ++ List.replicate 187 Radix.two

theorem b14 (j : ℕ) :
    decode (1863442+9437184*j) 1863442 20 2 b14Schedule = j % (2^220*3^33) ∧
      charges b14Schedule = 253 := by
  have h := decode_mod (B:=1863442+9437184*j) (R:=1863442) (a:=20) (e:=2) (t:=j) rfl b14Schedule
  have p : period b14Schedule = 2^220*3^33 := by decide +kernel
  exact ⟨p ▸ h,by decide +kernel⟩

#print axioms b14
#print axioms decode_mod
#print axioms q0
end CollatzConjecture.HeightOneJacobiRadix
