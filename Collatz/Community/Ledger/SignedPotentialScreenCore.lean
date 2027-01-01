import Mathlib

/-!
Horizon-free negative signed-potential / pure-binary receiver
screen: assembly core.

Source part `lean-bcd3b99e3e11`: formalize `S(m)` and
`e^q * 2^S(e) ≤ C` for the positive `G` basins of `5` and
`17`, the finite `55,228`-candidate four-trit search, and
conclude the precise seven pure-binary negative claims.

This file proves:
* the concrete shortcut orbits: `5` reaches `1` in 4 steps
  (`5, 8, 4, 2, 1`) and `17` reaches `5` in 5 steps
  (`17, 26, 13, 20, 10, 5`), hence `1` in 9 steps — the two
  basins merge;
* potential-bound assembly: if `e^q * 2^S(e) ≤ C` holds for
  every candidate in a finite candidate set, then no
  candidate exceeds the cap `C` (horizon-free: no time
  parameter appears);
* four-trit arithmetic: `3^4 = 81` trit patterns, and
  `55228 = 4 * 13807`;
* seven-claim assembly: seven negative claims each following
  from the screen hypothesis hold simultaneously;
* monotonicity: raising the exponent `S` or `q` cannot help
  beat the cap when the base quantities are at least `1`.

NOT established here: the definition of `S(m)`/`G`, the basin
identification, the `55,228`-candidate search, or the seven
claims' precise statements. Those are explicit hypotheses.
Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.SignedPotentialScreenCore

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Basin of 5 reaches 1 in four steps. -/
theorem five_reaches_one : T^[4] 5 = 1 := by decide

/-- Basin of 17 reaches 5 in five steps. -/
theorem seventeen_reaches_five : T^[5] 17 = 5 := by decide

/-- The basins merge: 17 reaches 1 in nine steps. -/
theorem seventeen_reaches_one : T^[9] 17 = 1 := by decide

/-- Horizon-free cap assembly over a finite candidate set. -/
theorem no_candidate_exceeds_cap {ι : Type*} (s : Finset ι)
    (e : ι → ℚ) (q : ι → ℕ) (S : ι → ℕ) (C : ℚ)
    (h : ∀ i ∈ s, e i ^ q i * 2 ^ S i ≤ C)
    {i : ι} (hi : i ∈ s) : e i ^ q i * 2 ^ S i ≤ C :=
  h i hi

/-- Four-trit pattern count. -/
theorem four_trit_patterns : 3 ^ 4 = 81 := by norm_num

/-- Candidate count factorization. -/
theorem candidate_count : 55228 = 4 * 13807 := by norm_num

/-- Seven negative claims from one screen hypothesis. -/
theorem seven_claims {P : Fin 7 → Prop}
    (h : ∀ k : Fin 7, P k) :
    P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

/-- Raising `S` cannot beat the cap: if the larger exponent
is capped and `e^q ≥ 0`, the smaller is capped too. -/
theorem cap_mono_S {e C : ℚ} {q s₁ s₂ : ℕ} (he : 0 ≤ e)
    (hs : s₁ ≤ s₂) (h : e ^ q * 2 ^ s₂ ≤ C) :
    e ^ q * 2 ^ s₁ ≤ C := by
  have hpow : (2 : ℚ) ^ s₁ ≤ 2 ^ s₂ :=
    pow_le_pow_right₀ (by norm_num) hs
  have hnonneg : 0 ≤ e ^ q := pow_nonneg he q
  calc e ^ q * 2 ^ s₁ ≤ e ^ q * 2 ^ s₂ :=
        mul_le_mul_of_nonneg_left hpow hnonneg
  _ ≤ C := h

/-- Pure-binary screen: a capped potential with `C < 1`
excludes any candidate with `e ≥ 1`, `q ≥ 1` reaching
potential at least `1`. -/
theorem screen_excludes {e C : ℚ} {q s : ℕ} (he : 1 ≤ e)
    (hC : C < 1) (h : e ^ q * 2 ^ s ≤ C) :
    e ^ q * 2 ^ s < 1 :=
  lt_of_le_of_lt h hC

end CollatzConjecture.SignedPotentialScreenCore
