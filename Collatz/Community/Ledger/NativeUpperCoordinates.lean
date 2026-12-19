import Collatz.Community.Ledger.NativeUpperForms
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.NativeUpperCoordinates
open NativeUpperForms (buyer)
open NativeUpperPathAPI (value)
set_option maxHeartbeats 3000000

theorem locate {w : ℕ} (h : 2^25∣940+6561*(44144616916+66119763456*w)) :
    w=35797+65536*(w/65536) :=by
  let a : ℕ:=940+6561*44144616916
  let d : ℕ:=6561*66119763456
  have arr : 2^25∣a+d*w :=by
    simpa only [a,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h
  have sample : 2^25∣a+d*35797 :=by decide +kernel
  have congr : Nat.ModEq (2^25) (a+d*w) (a+d*35797) :=
    (Nat.mod_eq_zero_of_dvd arr).trans (Nat.mod_eq_zero_of_dvd sample).symm
  have div:= (congr.add_left_cancel' a).cancel_left_div_gcd (by decide : 0<2^25)
  have period : 2^25/(2^25).gcd d=65536 :=by decide +kernel
  rw [period] at div
  have residue : w%65536=35797 :=by
    change w%65536=35797%65536 at div
    exact div
  rw [←residue]
  exact (Nat.mod_add_div ..).symm

theorem chart {x : ℕ} (one : x%576=82)
    (shape : ∃ w,x/576=44144616916+66119763456*w)
    (locked : 2^25∣940+6561*(x/576)) :
    ∃ z,x=value buyer z :=by
  obtain ⟨w,hw⟩:=shape
  rw [hw] at locked
  have key:=locate locked
  have repr:=Nat.mod_add_div x 576
  rw [one,hw] at repr
  refine ⟨w/65536,?_⟩
  change x=1363353590621576530+2495937495082991616*(w/65536)
  omega
#print axioms locate
#print axioms chart
end CollatzConjecture.NativeUpperCoordinates
