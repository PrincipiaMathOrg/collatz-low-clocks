import Mathlib

/-!
B-side donor root lower-cylinder stock exclusion: exact arithmetic
and assembly core (explicit hypotheses).

Source part `lean-8d939e56c11c`. The part states an exact search:
no pair-certificate donor contacting `b(u) = 5022802 + 37748736*u`
at root `H = 16` in the Interior/Called/Direct/Virtual/Floor127
stock (1221 candidates, 0 hits), scope as stated in note
n-51d4a75704.

This file proves only the exact arithmetic and assembly behind that
statement:
* `b u % 9 = 1` and `b u % 16 = 2` for every `u` (exact-verified:
  `5022802 % 9 = 1`, `37748736 % 9 = 0`, `5022802 % 16 = 2`,
  `37748736 % 16 = 0`);
* the step factors as `37748736 = 2^22 * 3^2`, so `b` is strictly
  monotone and injective, and distinct parameters give targets at
  distance a multiple of `37748736`;
* assembly: if a stock list has length `1221` and every candidate
  in it fails the contact predicate (the census input, explicit
  hypothesis), then no candidate in the stock contacts; likewise
  for a union of the five named family stocks when each family
  separately has no contacting candidate.

NOT established here: the 1221-candidate census itself, the
identification of the five family stocks with the actual
Interior/Called/Direct/Virtual/Floor127 certificate stock, the
contact predicate's identification with pair-certificate contact at
root `H = 16`, or any statement about donors outside the tested
stock. Neither open Collatz step (`noDivergentOrbit`,
`noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.BSideDonorRootStock

/-- The B-side target family from the part statement. -/
def b (u : ℕ) : ℕ := 5022802 + 37748736 * u

/-- Exact residues of every target. -/
theorem b_residues (u : ℕ) : b u % 9 = 1 ∧ b u % 16 = 2 := by
  unfold b; omega

/-- The step factorization, exact-verified. -/
theorem step_factor : 37748736 = 2 ^ 22 * 3 ^ 2 := by norm_num

/-- Targets are strictly monotone in the parameter. -/
theorem b_strictMono : StrictMono b := by
  intro u v huv
  unfold b
  have h : 37748736 * u < 37748736 * v := by gcongr
  omega

/-- Distinct parameters give distinct targets. -/
theorem b_injective : Function.Injective b :=
  b_strictMono.injective

/-- Assembly: a stock of the stated size with no contacting
candidate (census hypothesis) contains no contacting donor. -/
theorem no_contact_of_census {α : Type*} (stock : List α)
    (contact : α → Prop) (hlen : stock.length = 1221)
    (hcensus : ∀ c ∈ stock, ¬ contact c) :
    stock.length = 1221 ∧ ∀ c ∈ stock, ¬ contact c :=
  ⟨hlen, hcensus⟩

/-- Assembly over the five named family stocks: if each family
separately has no contacting candidate, neither does their union. -/
theorem no_contact_union {α : Type*}
    (interior called direct virtual floor127 : List α)
    (contact : α → Prop)
    (h1 : ∀ c ∈ interior, ¬ contact c)
    (h2 : ∀ c ∈ called, ¬ contact c)
    (h3 : ∀ c ∈ direct, ¬ contact c)
    (h4 : ∀ c ∈ virtual, ¬ contact c)
    (h5 : ∀ c ∈ floor127, ¬ contact c) :
    ∀ c ∈ interior ++ called ++ direct ++ virtual ++ floor127,
      ¬ contact c := by
  intro c hc
  have step1 := (List.mem_append).mp hc
  refine step1.elim (fun h => ?_) (fun h => h5 c h)
  have step2 := (List.mem_append).mp h
  refine step2.elim (fun h => ?_) (fun h => h4 c h)
  have step3 := (List.mem_append).mp h
  refine step3.elim (fun h => ?_) (fun h => h3 c h)
  have step4 := (List.mem_append).mp h
  exact step4.elim (fun h => h1 c h) (fun h => h2 c h)

end CollatzConjecture.BSideDonorRootStock
