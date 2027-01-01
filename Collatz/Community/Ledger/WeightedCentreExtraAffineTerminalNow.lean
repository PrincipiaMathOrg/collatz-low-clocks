import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreExtraAffineTerminalNow
open Function
open PreparedDebtConstructiveNow (S)
open OriginalDirectSixRowsNow (C X row six_prefix)
open UniversalIntegerRelay (W)
set_option maxHeartbeats 6000000

/-- Five additional/minimal-precision literal witnesses, projected from the
pinned two/three-odd menus. No new menu or grade search. -/
inductive Case where
  | even244 | five244 | seven244 | five303 | seven303
  deriving DecidableEq

def r : Case → Bool
  | .even244 => true
  | .five244 => true
  | .seven244 => true
  | .five303 => false
  | .seven303 => false

def centre : Case → ℕ
  | .even244 => 1
  | .five244 => 5
  | .seven244 => 7
  | .five303 => 5
  | .seven303 => 7

def precision : Case → ℕ
  | .even244 => 3
  | .five244 => 5
  | .seven244 => 4
  | .five303 => 7
  | .seven303 => 6

def mult : Case → ℕ
  | .even244 => 2048
  | .five244 => 128
  | .seven244 => 128
  | .five303 => 65536
  | .seven303 => 17179869184

def offset : Case → ℕ
  | .even244 => 51
  | .five244 => 3
  | .seven244 => 11
  | .five303 => 143
  | .seven303 => 157109001

def word : Case → List Bool
  | .even244 => [false, false, false, false, false, false, false, false, false, false, false, false]
  | .five244 => [false, false, false, false, true, true, false, false]
  | .seven244 => [false, false, false, true, false, false, false, false]
  | .five303 => [false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false]
  | .seven303 => [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

def ticks : Case → ℕ
  | .even244 => 12
  | .five244 => 8
  | .seven244 => 8
  | .five303 => 17
  | .seven303 => 35

def odds : Case → ℕ
  | .even244 => 0
  | .five244 => 2
  | .seven244 => 1
  | .five303 => 2
  | .seven303 => 1

def carry : Case → ℕ
  | .even244 => 0
  | .five244 => 80
  | .seven244 => 8
  | .five303 => 16390
  | .seven303 => 64


theorem data (c : Case) :
    (word c).length=ticks c ∧ (word c).count true=odds c ∧
    S (word c)=carry c := by
  cases c <;> decide +kernel

theorem fixed_affine (c : Case) (x v : ℕ)
    (hx : 1<x) (ho : x%2=1)
    (hbal : x+centre c=3^(precision c)*v) :
    ∃ z : ℕ, z+offset c=mult c*v ∧
      0<C (r c) z ∧ C (r c) z%576=row (r c) ∧
      C (r c) z%9=1 ∧ W (C (r c) z)=81000*C (r c) z ∧
      shortcutStep^[6+ticks c] (C (r c) z)=shortcutStep x := by
  have hv : 0<v := by
    by_contra! h
    have he : v=0 := by omega
    rw [he,mul_zero] at hbal
    omega
  let z := mult c*v-offset c
  have hz : z+offset c=mult c*v := by
    dsimp [z]
    apply Nat.sub_add_cancel
    cases c <;> norm_num [mult,offset] <;> omega
  have htx := two_mul_shortcutStep_of_mod_two_eq_one ho
  have eq : 3^(odds c)*X (r c) z+carry c=2^(ticks c)*shortcutStep x := by
    cases c <;> norm_num [odds,X,carry,ticks,centre,precision,mult,offset,r] at hz hbal ⊢ <;> omega
  obtain ⟨hl,hc,hs⟩ := data c
  have pres : 3^(word c).count true*X (r c) z+S (word c)=
      2^(word c).length*shortcutStep x := by
    rw [hl,hc,hs]
    exact eq
  have hit := shortcutIterate_of_prescribedWord pres
  rw [hl] at hit
  obtain ⟨hp,hr,hu,hw,hpre⟩ := six_prefix (r c) z
  refine ⟨z,hz,hp,hr,hu,hw,?_⟩
  rw [Nat.add_comm 6,iterate_add_apply,hpre,hit]

def priceDebt (c : Case) : ℕ :=
  576*offset c-(if r c then 244 else 379)

theorem price_balance (c : Case) (z v : ℕ)
    (hz : z+offset c=mult c*v) :
    C (r c) z+priceDebt c=576*mult c*v := by
  cases c <;> norm_num [C,priceDebt,offset,mult,r] at hz ⊢ <;> omega

theorem debt_bounds (c : Case) :
    0<priceDebt c ∧ priceDebt c<2^37 := by
  cases c <;> decide +kernel

theorem attach (c : Case) (x v J b : ℕ)
    (hx : 1<x) (ho : x%2=1) (hJ : 0<J)
    (hbal : x+centre c=3^(precision c)*v)
    (hit : shortcutStep^[J] x=b) :
    ∃ z : ℕ, z+offset c=mult c*v ∧ 0<C (r c) z ∧
      C (r c) z%576=row (r c) ∧ C (r c) z%9=1 ∧
      W (C (r c) z)=81000*C (r c) z ∧
      shortcutStep^[J+5+ticks c] (C (r c) z)=b := by
  obtain ⟨z,hz,hp,hr,hu,hw,ht⟩ := fixed_affine c x v hx ho hbal
  refine ⟨z,hz,hp,hr,hu,hw,?_⟩
  rw [show J+5+ticks c=(J-1)+(6+ticks c) by omega,
    iterate_add_apply,ht]
  rw [show J=(J-1)+1 by omega,iterate_add_apply] at hit
  simpa using hit

#print axioms data
#print axioms fixed_affine
#print axioms price_balance
#print axioms debt_bounds
#print axioms attach
end CollatzConjecture.WeightedCentreExtraAffineTerminalNow
