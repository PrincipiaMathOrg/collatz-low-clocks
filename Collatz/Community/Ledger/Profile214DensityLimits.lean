import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Collatz.Community.Ledger.Return214Below

namespace CollatzConjecture.Profile214IncidenceCertificate
open Function

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

inductive Tree where
  | dead
  | hit
  | fork (even odd : Tree)

def mass : Tree→ℚ
  | .dead => 0
  | .hit => 1
  | .fork even odd => mass even + mass odd/3

def stopsAt (cap : ℚ) : Tree→ℚ→Prop
  | .dead, _ => True
  | .hit, slope => slope≤cap
  | .fork even odd, slope => stopsAt cap even (2*slope) ∧ stopsAt cap odd (2*slope/3)

def potential (cap slope : ℚ) := (cap/slope)^2

theorem weight_balance (cap slope : ℚ) (positive : 0<slope) :
    potential cap (2*slope)+potential cap (2*slope/3)/3=potential cap slope := by
  unfold potential
  field_simp
  <;> ring

theorem first_hits {cap slope : ℚ} (positive : 0<slope) (tree : Tree) (early : stopsAt cap tree slope) :
    mass tree≤potential cap slope := by
  induction tree generalizing slope with
  | dead => exact sq_nonneg _
  | hit =>
    change slope ≤ cap at early
    have one : 1≤cap/slope := (le_div_iff₀ positive).mpr (by simpa using early)
    unfold mass potential
    nlinarith
  | fork even odd ihE ihO =>
    change stopsAt cap even (2*slope) ∧ stopsAt cap odd (2*slope/3) at early
    have pe : 0<2*slope := by positivity
    have po : 0<2*slope/3 := by positivity
    change mass even+mass odd/3≤potential cap slope
    rw [←weight_balance cap slope positive]
    exact add_le_add (ihE pe early.1) (div_le_div_of_nonneg_right (ihO po early.2) (by norm_num))

def unit : ℕ := 1000000000
def sourceSlope : ℕ := 73728
def cap : ℕ := 663552

def ceil (n d : ℕ) := (n+d-1)/d

def incidence (parent a b e : ℕ) : ℕ :=
  if b%16≠0 then 0 else
  (if a%16=10 ∧ (b<sourceSlope ∨ b=sourceSlope ∧ a<parent) ∧
      a%3^(min 2 e)=1%3^(min 2 e) then ceil unit (3^(2-e)) else 0) +
  (if a%16=9 ∧ (b<cap ∨ b=cap ∧ a<9*parent-1) ∧
      a%3^(min 4 e)=8%3^(min 4 e) then ceil unit (3^(4-e)) else 0)

private def remainingEvenRuns (recurse : ℕ→ℕ→ℕ) (a b e denom : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => unit
  | fuel+1, r, mass =>
    if unit ≤ mass then unit else
    let x:=a*2^(r+1)
    let y:=b*2^(r+1)
    let numerator:=16*cap^2*3^(e+1)
    let divisor:=15*y^2
    if y*2^(e-1)>cap*3^e ∧ 4*denom*numerator<divisor then
      min unit (mass+ceil (unit*numerator) divisor)
    else remainingEvenRuns recurse a b e denom fuel (r+2) (mass+recurse ((x-1)/3) (y/3))

def bound (parent : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0, _, b, _ => min unit (ceil (unit*cap^2) (b*b))
  | e+1, a, b, denom =>
    if a%3=0 then 0 else
    if b*2^(e+1)>cap*3^(e+1) ∧ denom*cap^2*3^(e+1)<b*b then
      ceil (unit*cap^2*3^(e+1)) (b*b)
    else
      remainingEvenRuns (fun x y=>bound parent e x y (8*denom)) a b (e+1) denom 80
        (if a%3=2 then 0 else 1)
        (incidence parent a b (e+1)+incidence parent (2*a) (2*b) (e+1))

theorem seed25_bound : bound 3610 11 8674 177147 10=716344760 := by
  decide +kernel

theorem seed25_below_three_quarters : 4*bound 3610 11 8674 177147 10<3*unit := by
  rw [seed25_bound]
  decide +kernel

theorem seed25_normal (h : ℕ) :
    shortcutStep^[12] (5+72*(25+512*h))=971+19683*h ∧
    shortcutStep^[10] (101+1458*(25+512*h))=8674+177147*h := by
  have l : 5+72*(25+512*h)=1805+2^12*(9*h) := by omega
  have r : 101+1458*(25+512*h)=36551+2^10*(729*h) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 1805=971 by decide +kernel,
      show shortcutStep^[10] 36551=8674 by decide +kernel,
      show shortcutSlope 12 1805=2187 by decide +kernel,
      show shortcutSlope 10 36551=243 by decide +kernel]
  omega

#print axioms weight_balance
#print axioms first_hits
#print axioms seed25_bound
#print axioms seed25_normal
end CollatzConjecture.Profile214IncidenceCertificate

namespace CollatzConjecture.Profile214DensityLower
open Function
open TriplingProfile214 (Q target_iff)
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

set_option maxHeartbeats 1500000

def closes (k : ℕ) : Prop := k%512=182 ∨ k%256=246

instance (k : ℕ) : Decidable (closes k) := by
  unfold closes
  infer_instance

private theorem code182 (t : ℕ) :
    shortcutStep^[4] (5+72*(182+512*t))=2458+6912*t ∧
    shortcutStep^[10] (101+1458*(182+512*t))=shortcutStep^[8] (9*(2458+6912*t)-1) := by
  have x : 5+72*(182+512*t)=13109+2^4*(2304*t) := by omega
  have y : 101+1458*(182+512*t)=265457+2^10*(729*t) := by omega
  have z : 9*(2458+6912*t)-1=22121+2^8*(243*t) := by omega
  rw [x,y,z,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[4] 13109=2458 by decide +kernel,
    show shortcutSlope 4 13109=3 by decide +kernel,
    show shortcutStep^[10] 265457=20999 by decide +kernel,
    show shortcutStep^[8] 22121=20999 by decide +kernel,
    show shortcutSlope 10 265457=81 by decide +kernel,
    show shortcutSlope 8 22121=243 by decide +kernel]
  omega

private theorem code246 (t : ℕ) :
    shortcutStep^[4] (5+72*(246+256*t))=3322+3456*t ∧
    shortcutStep^[9] (101+1458*(246+256*t))=shortcutStep^[7] (9*(3322+3456*t)-1) := by
  have x : 5+72*(246+256*t)=17717+2^4*(1152*t) := by omega
  have y : 101+1458*(246+256*t)=358769+2^9*(729*t) := by omega
  have z : 9*(3322+3456*t)-1=29897+2^7*(243*t) := by omega
  rw [x,y,z,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[4] 17717=3322 by decide +kernel,
    show shortcutSlope 4 17717=3 by decide +kernel,
    show shortcutStep^[9] 358769=18920 by decide +kernel,
    show shortcutStep^[7] 29897=18920 by decide +kernel,
    show shortcutSlope 9 358769=27 by decide +kernel,
    show shortcutSlope 7 29897=81 by decide +kernel]
  omega

theorem return182 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (paid : Q P (2458+6912*t)) : Q P (10+144*(182+512*t)) := by
  obtain ⟨first,last⟩ := code182 t
  rw [target_iff inv]
  exact (transport (i:=4) (j:=0) inv first).trans (paid.trans (transport inv last).symm)

theorem return246 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (paid : Q P (3322+3456*t)) : Q P (10+144*(246+256*t)) := by
  obtain ⟨first,last⟩ := code246 t
  rw [target_iff inv]
  exact (transport (i:=4) (j:=0) inv first).trans (paid.trans (transport inv last).symm)

theorem returns_below {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : closes k) (below : ∀ c, 0<c → c%144=10 → c<10+144*k → Q P c) : Q P (10+144*k) := by
  rcases hit with first|second
  · let t:=k/512
    have address : k=182+512*t := by omega
    rw [address] at below ⊢
    exact return182 inv t (below _ (by omega) (by omega) (by omega))
  · let t:=k/256
    have address : k=246+256*t := by omega
    rw [address] at below ⊢
    exact return246 inv t (below _ (by omega) (by omega) (by omega))

theorem residues : ((List.range 512).filter (fun k => decide (closes k)))=[182,246,502] := by
  unfold closes
  decide +kernel

#print axioms return182
#print axioms return246
#print axioms returns_below
#print axioms residues
end CollatzConjecture.Profile214DensityLower
