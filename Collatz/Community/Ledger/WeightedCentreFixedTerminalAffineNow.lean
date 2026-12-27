import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreFixedTerminalAffineNow
open Function
open PreparedDebtConstructiveNow (S)
open OriginalDirectSixRowsNow (C X row six_prefix)
open UniversalIntegerRelay (W)
set_option maxHeartbeats 6000000

/-- `three` selects the frozen three-odd instead of two-odd terminal;
`r` selects the row244 instead of row303 and `seven` the centre -7.
Only the four distinguished residue witnesses from each pinned menu
are used, not a new menu census or a new grade evaluation. -/
def precision (three r : Bool) : ℕ :=
  if three then if r then 6 else 8 else if r then 5 else 7
def centre (seven : Bool) : ℕ := if seven then 7 else 1

def mult (three r seven : Bool) : ℕ :=
  if three then
    if r then if seven then 256 else 16384
    else if seven then 131072 else 134217728
  else
    if r then if seven then 384 else 8192
    else if seven then 4294967296 else 8589934592

def offset (three r seven : Bool) : ℕ :=
  if three then
    if r then if seven then 3 else 51
    else if seven then 143 else 13641
  else
    if r then if seven then 11 else 51
    else if seven then 13992521 else 2618489

def word (three r seven : Bool) : List Bool :=
  if three then
    if r then
      if seven then List.replicate 4 false ++ [true,true,false,false,true]
      else List.replicate 12 false ++ [true,true,true]
    else
      if seven then [false,true] ++ List.replicate 12 false ++ [true,false,false,true]
      else List.replicate 8 false ++ [true,false,false,false,true,false,false,true] ++ List.replicate 12 false
  else
    if r then
      if seven then [false,false,false,true,false,false,false,false]
      else List.replicate 12 false ++ [true,true]
    else
      if seven then List.replicate 29 false ++ [true,false,false,true]
      else List.replicate 4 false ++ [true] ++ List.replicate 10 false ++ [true] ++ List.replicate 18 false

def ticks (three r seven : Bool) : ℕ :=
  if three then
    if r then if seven then 9 else 15
    else if seven then 18 else 28
  else
    if r then if seven then 8 else 14
    else if seven then 33 else 34

def odds (three r seven : Bool) : ℕ :=
  if three then 3 else if r && seven then 1 else 2

def carry (three r seven : Bool) : ℕ :=
  if three then
    if r then if seven then 496 else 77824
    else if seven then 180242 else 47360
  else
    if r then if seven then 8 else 20480
    else if seven then 5905580032 else 32816

theorem data (three r seven : Bool) :
    (word three r seven).length=ticks three r seven ∧
    (word three r seven).count true=odds three r seven ∧
    S (word three r seven)=carry three r seven := by
  cases three <;> cases r <;> cases seven <;> decide +kernel

/-- An explicitly affine donor for each of the eight selected witnesses.
The cleared linear identity is stronger than a rounded cash cap. -/
theorem fixed_affine (three r seven : Bool) (x v : ℕ)
    (hx : 1<x) (ho : x%2=1)
    (hbal : x+centre seven=3^(precision three r)*v) :
    ∃ z : ℕ, z+offset three r seven=mult three r seven*v ∧
      0<C r z ∧ C r z%576=row r ∧ C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[6+ticks three r seven] (C r z)=shortcutStep x := by
  have hv : 0<v := by
    by_contra! h
    have he : v=0 := by omega
    rw [he,mul_zero] at hbal
    omega
  let z := mult three r seven*v-offset three r seven
  have hz : z+offset three r seven=mult three r seven*v := by
    dsimp [z]
    apply Nat.sub_add_cancel
    cases three <;> cases r <;> cases seven <;> norm_num [mult,offset] <;> omega
  have htx := two_mul_shortcutStep_of_mod_two_eq_one ho
  have eq : 3^(odds three r seven)*X r z+carry three r seven=
      2^(ticks three r seven)*shortcutStep x := by
    cases three <;> cases r <;> cases seven <;>
      norm_num [odds,X,carry,ticks,centre,precision,mult,offset] at hz hbal ⊢ <;>
      omega
  obtain ⟨hl,hc,hs⟩ := data three r seven
  have pres : 3^(word three r seven).count true*X r z+S (word three r seven)=
      2^(word three r seven).length*shortcutStep x := by
    rw [hl,hc,hs]
    exact eq
  have hit := shortcutIterate_of_prescribedWord pres
  rw [hl] at hit
  obtain ⟨hp,hr,hu,hw,hpre⟩ := six_prefix r z
  refine ⟨z,hz,hp,hr,hu,hw,?_⟩
  rw [Nat.add_comm 6,iterate_add_apply,hpre,hit]

/-- Cleared exact price with a positive debt independent of the
physical quotient. The debt is not a rounded terminal exponent. -/
def priceDebt (three r seven : Bool) : ℕ :=
  576*offset three r seven-(if r then 244 else 379)

theorem price_balance (three r seven : Bool) (z v : ℕ)
    (hz : z+offset three r seven=mult three r seven*v) :
    C r z+priceDebt three r seven=576*mult three r seven*v := by
  cases three <;> cases r <;> cases seven <;>
    norm_num [C,priceDebt,offset,mult] at hz ⊢ <;> omega

theorem debt_bounds (three r seven : Bool) :
    0<priceDebt three r seven ∧ priceDebt three r seven<2^33 := by
  cases three <;> cases r <;> cases seven <;> decide +kernel

theorem attach (three r seven : Bool) (x v J b : ℕ)
    (hx : 1<x) (ho : x%2=1) (hJ : 0<J)
    (hbal : x+centre seven=3^(precision three r)*v)
    (hit : shortcutStep^[J] x=b) :
    ∃ z : ℕ, z+offset three r seven=mult three r seven*v ∧
      0<C r z ∧ C r z%576=row r ∧ C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[J+5+ticks three r seven] (C r z)=b := by
  obtain ⟨z,hz,hp,hr,hu,hw,ht⟩ := fixed_affine three r seven x v hx ho hbal
  refine ⟨z,hz,hp,hr,hu,hw,?_⟩
  rw [show J+5+ticks three r seven=(J-1)+(6+ticks three r seven) by omega,
    iterate_add_apply,ht]
  rw [show J=(J-1)+1 by omega,iterate_add_apply] at hit
  simpa using hit

#print axioms data
#print axioms fixed_affine
#print axioms price_balance
#print axioms debt_bounds
#print axioms attach
end CollatzConjecture.WeightedCentreFixedTerminalAffineNow
