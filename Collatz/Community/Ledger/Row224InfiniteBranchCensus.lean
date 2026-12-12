import Mathlib.Data.Nat.Basic

namespace CollatzConjecture.Row224InfiniteBranchCensus

/-- The index i represents h+10. The flag is true for the upper donor arm. -/
def priced (upper : Bool) (i e : ℕ) : Bool :=
  let o := upper.toNat
  decide (2*o ≤ i ∧
    2^e*3^i*751*2^10 ≤ 8192000*3^(3+2*o)*2^i)

def pricePairs (upper : Bool) : List (ℕ × ℕ) :=
  ((List.range 20).flatMap fun i => (List.range 11).map fun e => (i,e)).filter
    fun (i,e) => priced upper i e

def oddBudget : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, e, z =>
    let odd := if z%3=0 then 1+oddBudget fuel e (2*z/3) else 0
    let even := if e=0 then 0 else oddBudget fuel (e-1) (2*z+1)
    max odd even

def firstEvenCap (upper : Bool) : ℕ :=
  ((pricePairs upper).map fun (i,e) =>
    if e=0 then 0 else i-10+oddBudget 40 (e-1) 1).foldl max 0

def suffixCap (upper : Bool) : ℕ :=
  ((pricePairs upper).map fun (i,e) =>
    if e=0 then 0 else 10-i+oddBudget 40 (e-1) 1+e).foldl max 0

def halfMod (modulus value : ℕ) : ℕ :=
  if value%2=0 then value/2 else (value+modulus)/2

def initial (j : ℕ) : ℕ × ℕ :=
  let modulus := 3^(12+j)
  ((List.range j).foldl (fun value _ => halfMod modulus value)
    ((451622*3^j)%modulus),modulus)

inductive Step where
  | even
  | odd
  deriving DecidableEq

abbrev Row := ℕ × ℕ × ℕ × List Step

def admits (upper : Bool) (y : ℕ) : Bool :=
  if upper then y%81 == 9 else y%9 == 2

def inverseSuffix (upper : Bool) (j : ℕ)
    (fuel y modulus i e : ℕ) (rev : List Step) : List Row :=
  let here := if priced upper i e && admits upper y then [(j,i,e,rev.reverse)] else []
  match fuel with
  | 0 => here
  | f+1 =>
    let even := if e < (if upper then 10 else 8) then
        inverseSuffix upper j f ((2*y+modulus-1)%modulus) modulus i (e+1)
          (.even::rev)
      else []
    let odd := if (if upper then 2 else 0) < i && y%3 == 0 then
        inverseSuffix upper j f ((2*(y/3))%(modulus/3)) (modulus/3) (i-1) e
          (.odd::rev)
      else []
    here ++ even ++ odd

def rows (upper : Bool) : List Row :=
  let allOdd := (pricePairs upper).filterMap fun (i,e) =>
    if e=0 && 10 ≤ i && admits upper (initial (i-10)).1 then
      some (i-10,i,0,[]) else none
  let withEven := (List.range (firstEvenCap upper+1)).flatMap fun j =>
    let (y,modulus) := initial j
    inverseSuffix upper j 24 ((2*y+modulus-1)%modulus) modulus (10+j) 1 [.even]
  allOdd ++ withEven

theorem first_even_caps : firstEvenCap false = 4 ∧ firstEvenCap true = 7 := by
  decide +kernel

theorem suffix_caps : suffixCap false = 22 ∧ suffixCap true = 24 := by
  decide +kernel

theorem offset_fuel_bound : (3:ℕ)^9*2^25 < 3^25 := by
  decide +kernel

theorem even_caps :
    ((pricePairs false).map Prod.snd).foldl max 0 = 8 ∧
    ((pricePairs true).map Prod.snd).foldl max 0 = 10 := by
  decide +kernel

theorem price_range_boundary :
    priced false 20 0 = false ∧ priced true 20 0 = false ∧
    priced false 0 11 = false ∧ priced true 2 11 = false := by
  decide +kernel

open Step in
theorem direct_rows : rows false = [(0,10,0,[]),(0,8,3,[even,even,even,odd,odd])] := by
  decide +kernel

open Step in
theorem reverse_rows : rows true =
    [(0,5,8,[even,even,even,odd,odd,even,even,even,odd,even,even,odd,odd])] := by
  decide +kernel

#print axioms first_even_caps
#print axioms suffix_caps
#print axioms offset_fuel_bound
#print axioms even_caps
#print axioms price_range_boundary
#print axioms direct_rows
#print axioms reverse_rows

end CollatzConjecture.Row224InfiniteBranchCensus
