import Mathlib

/-!
Drop-(P)(D) tau=1, o<2 finite table (lean-b7787b17fbbf, n-a7908ea7f2).

Companion to landed `Tau1SolvabilityIngredients` (upper o>=2 mod 81,
lower r>=1 mod 3, density arithmetic) and `Tau1LowOddCongruences`
(o=1 mod 27 / o=0 mod 9 necessary congruences, alpha c-independence).

This file formalizes the remaining finite check (ii) of the part:
the 10 priced tau=1 types with o<2, r<=3, e satisfying (E)
(all have e=0), enumerated in n-a7908ea7f2 / work/part118/check.py,
are unsolvable mod 81 for every c mod 9 and every q>=0, where the
beta term ranges over multiples of 3^(r+2+q+o) and the h term
2^(r+e)*2592*h vanishes mod 81 (2592 = 32*81).

Words are coded 0 = empty, 1 = E, 2 = O, 3 = OE, 4 = EO.
`alpha81 code c` is alpha mod 81 from x0 = 8+9c by word steps
(O: a -> (3a+1)/2, E: a -> a/2, division by 2 = multiply by 41 mod 81).
Unsolvability is stated as: 3^min(4,r+2+q+o) does not divide
3^r*(alpha+1) - 2^r*738 in Z (738 = 737+1, e=0). For exponent <= 4
this is exactly the mod-81 condition of the note: if
r+2+q+o < 4 the beta term can adjust the residue mod 81 only by
multiples of 3^(r+2+q+o); if r+2+q+o >= 4 it vanishes mod 81 and
the full congruence mod 81 would be needed.

This does NOT establish: completeness of the priced/(E) enumeration
beyond the stated table (priced inequality is checked per type),
the word-step formula identifying alpha81 with the licence alpha,
the DP sums S_solv (explicit hypotheses in the landed slice),
tau>=2, or either row-314 callback.

Connection to Collatz: row-314 Q(B) toward noDivergentOrbit /
noNontrivialCycle; o<2 contributes zero to the tau=1 drop-(P)(D)
density cap <0.89. Both callbacks and ChartAsk remain open.
Collatz is not proved or claimed close.
-/

namespace Tau1LowOddFiniteTable

/-- Alpha mod 81 by word code (0 empty, 1 E, 2 O, 3 OE, 4 EO), c mod 9. -/
def alpha81 (code c : ℕ) : ℕ :=
  let a0 := (8 + 9 * c) % 81
  let oddStep := fun a : ℕ => ((3 * a + 1) * 41) % 81
  let evenStep := fun a : ℕ => (a * 41) % 81
  match code with
  | 0 => a0
  | 1 => evenStep a0
  | 2 => oddStep a0
  | 3 => evenStep (oddStep a0)
  | 4 => oddStep (evenStep a0)
  | _ => a0

/-- The 10 priced tau=1 o<2 types as (word code, o, v, r); e = 0 in all. -/
def types : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 1), (0, 0, 0, 2), (1, 0, 1, 2),
   (2, 1, 0, 0), (2, 1, 0, 1), (2, 1, 0, 2),
   (3, 1, 1, 1), (3, 1, 1, 2), (4, 1, 1, 1), (4, 1, 1, 2)]

theorem types_length : types.length = 10 := by decide

/-- Each listed type is priced at tau=1: 2^(o+v+r+e) < 3^(r+o), e=0. -/
theorem priced_all :
    ∀ t ∈ types, 2 ^ (t.2.1 + t.2.2.1 + t.2.2.2) < 3 ^ (t.2.2.2 + t.2.1) := by
  decide

/-- Alpha table spot values (exact, from the enumeration script). -/
theorem alpha81_values :
    (List.range 9).map (alpha81 2) = [53, 26, 80, 53, 26, 80, 53, 26, 80] ∧
    (List.range 9).map (alpha81 3) = [67, 13, 40, 67, 13, 40, 67, 13, 40] ∧
    (List.range 9).map (alpha81 4) = [47, 74, 20, 47, 74, 20, 47, 74, 20] := by
  decide

/-- Main finite check: no listed type is solvable mod 81 for any
c mod 9, any q >= 0, beta term ranging over multiples of
3^(r+2+q+o). -/
theorem unsolvable_all :
    ∀ t ∈ types, ∀ c < 9, ∀ q : ℕ,
      ¬ ((3 : ℤ) ^ min 4 (t.2.2.2 + 2 + q + t.2.1) ∣
        (3 : ℤ) ^ t.2.2.2 * ((alpha81 t.1 c : ℤ) + 1) - (2 : ℤ) ^ t.2.2.2 * 738) := by
  intro t ht c hc q
  have hk : min 4 (t.2.2.2 + 2 + q + t.2.1) = min 4 (t.2.2.2 + 2 + t.2.1) ∨
      min 4 (t.2.2.2 + 2 + q + t.2.1) = min 4 (t.2.2.2 + 3 + t.2.1) ∨
      min 4 (t.2.2.2 + 2 + q + t.2.1) = 4 := by omega
  fin_cases ht <;> interval_cases c <;>
    rcases hk with hk | hk | hk <;> rw [hk] <;> decide

/-- Corollary in the note's form: o<2 solvable weight is zero, i.e.
there is no type/c/q making the mod-81 licence equation solvable. -/
theorem no_solvable_type :
    ¬ ∃ t ∈ types, ∃ c < 9, ∃ q : ℕ,
      (3 : ℤ) ^ min 4 (t.2.2.2 + 2 + q + t.2.1) ∣
        (3 : ℤ) ^ t.2.2.2 * ((alpha81 t.1 c : ℤ) + 1) - (2 : ℤ) ^ t.2.2.2 * 738 := by
  rintro ⟨t, ht, c, hc, q, h⟩
  exact unsolvable_all t ht c hc q h

#print axioms unsolvable_all
#print axioms no_solvable_type

end Tau1LowOddFiniteTable
