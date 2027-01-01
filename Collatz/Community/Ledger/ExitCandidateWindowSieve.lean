import Collatz.Ledger.ExitCheck

/-!
# A dyadic sieve for the exit candidates of a cutoff

`CollatzConjecture.ExitCandidate X H x` (Collatz/Ledger/LastExit.lean) is the finite test a last
exit from `[0, X]` has to pass: `x ≤ X`, `x % 4 = 3`, `2 * X < 3 * x + 1`, and
`X < collatzStep^[k + 1] x` for every `k < H`. The ledger's `exitCandidate_of_finite_escape`
derives the residue test `x % 4 = 3` and the window `2 * X < 3 * x + 1` from the first three steps
of the escape. This file runs the same argument eight steps deep.

The mechanism is `lt_iterate_of_exitCandidate`: since `x ≤ X`, an exit candidate stays strictly
above its own value for the whole escape, so its classical stopping time exceeds `H`. Dyadic
classes whose stopping time is a constant therefore carry no exit candidate at all, and the four
classes `3, 11, 19, 23 mod 32` are of that kind (stopping times 6, 8, 6, 8). The surviving classes
are `7, 15, 27, 31 mod 32`, that is `x % 8 = 7` together with the single class `27 mod 32`, and on
`27 mod 32` the fifth iterate `(9 * x + 5) / 8` has to clear the cutoff as well, which confines
`x` to the top `1/9` of `[0, X]` instead of the top `1/3`:

`exitCandidate_sieve` : `8 ≤ H → ExitCandidate X H x → x % 8 = 7 ∨ (x % 32 = 27 ∧ 8 * X < 9 * x + 5)`.

The step counts are sharp. At `H = 5` exit candidates with `x ≡ 3 (mod 16)` exist (`x = 19` at
`X = 19`), and the surviving class `31 mod 32` is exactly where the known long escapes live: the
departure starts `2 ^ t ∣ x + 1` of `ExitHorizonBounds.exists_departure_band_start` are
`-1 mod 2 ^ t`.

`exitCertificate_of_sieved` feeds the sieve into the landed return-certificate reduction
(`Collatz.Ledger.ExitCheck`, `noDivergentOrbit_iff_unbounded_exit_checks`): a certificate only has
to be produced on the surviving classes. This is a localisation of the open step, not a step
toward proving it. `NoDivergentOrbit` and `Routes.LastExit.exists_smallExitWeight` stay open; by
`SmallExitWeight.statement_iff_noDivergentOrbit` (landed) the latter is equivalent to the former.
-/

namespace CollatzConjecture.ExitWindow

/-! ### One-step arithmetic

`cstep` restates the definition of `collatzStep` by `rfl`, so no equation lemma of a foreign
definition is generated. -/

private theorem cstep (n : ℕ) : collatzStep n = if Even n then n / 2 else 3 * n + 1 := rfl

private theorem stepE (n k : ℕ) (h : n = 2 * k) : collatzStep n = k := by
  have hev : Even n := by rw [Nat.even_iff]; omega
  rw [cstep, ite_eq_left hev]
  omega

private theorem stepO (n k r : ℕ) (h : n = 2 * k + 1) (hr : r = 6 * k + 4) :
    collatzStep n = r := by
  have hod : ¬ Even n := by rw [Nat.even_iff]; omega
  rw [cstep, ite_eq_right hod]
  omega

private theorem it5 (z : ℕ) : collatzStep^[5] z =
    collatzStep (collatzStep (collatzStep (collatzStep (collatzStep z)))) := rfl

private theorem it6 (z : ℕ) : collatzStep^[6] z =
    collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep z))))) := rfl

private theorem it8 (z : ℕ) : collatzStep^[8] z =
    collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep
      (collatzStep (collatzStep z))))))) := rfl

/-! ### An exit candidate never returns to its own value during the escape -/

/-- The whole content of the sieve: `x ≤ X` and `X < collatzStep^[k+1] x` give
`x < collatzStep^[k+1] x`, so the classical stopping time of an exit candidate exceeds `H`. -/
theorem lt_iterate_of_exitCandidate {X H x : ℕ} (h : ExitCandidate X H x) {k : ℕ} (hk : k < H) :
    x < collatzStep^[k + 1] x :=
  lt_of_le_of_lt h.1 (h.2.2.2 k hk)

private theorem die3 {X H x s : ℕ} (hH : 6 ≤ H) (h : ExitCandidate X H x)
    (hs : x = 32 * s + 3) : False := by
  have e1 : collatzStep (32 * s + 3) = 96 * s + 10 := stepO _ (16 * s + 1) _ (by ring) (by ring)
  have e2 : collatzStep (96 * s + 10) = 48 * s + 5 := stepE _ _ (by ring)
  have e3 : collatzStep (48 * s + 5) = 144 * s + 16 := stepO _ (24 * s + 2) _ (by ring) (by ring)
  have e4 : collatzStep (144 * s + 16) = 72 * s + 8 := stepE _ _ (by ring)
  have e5 : collatzStep (72 * s + 8) = 36 * s + 4 := stepE _ _ (by ring)
  have e6 : collatzStep (36 * s + 4) = 18 * s + 2 := stepE _ _ (by ring)
  have hit : collatzStep^[6] x = 18 * s + 2 := by rw [hs, it6, e1, e2, e3, e4, e5, e6]
  have hgt : x < collatzStep^[6] x := lt_iterate_of_exitCandidate h (by omega : 5 < H)
  rw [hit] at hgt
  omega

private theorem die11 {X H x s : ℕ} (hH : 8 ≤ H) (h : ExitCandidate X H x)
    (hs : x = 32 * s + 11) : False := by
  have e1 : collatzStep (32 * s + 11) = 96 * s + 34 := stepO _ (16 * s + 5) _ (by ring) (by ring)
  have e2 : collatzStep (96 * s + 34) = 48 * s + 17 := stepE _ _ (by ring)
  have e3 : collatzStep (48 * s + 17) = 144 * s + 52 := stepO _ (24 * s + 8) _ (by ring) (by ring)
  have e4 : collatzStep (144 * s + 52) = 72 * s + 26 := stepE _ _ (by ring)
  have e5 : collatzStep (72 * s + 26) = 36 * s + 13 := stepE _ _ (by ring)
  have e6 : collatzStep (36 * s + 13) = 108 * s + 40 := stepO _ (18 * s + 6) _ (by ring) (by ring)
  have e7 : collatzStep (108 * s + 40) = 54 * s + 20 := stepE _ _ (by ring)
  have e8 : collatzStep (54 * s + 20) = 27 * s + 10 := stepE _ _ (by ring)
  have hit : collatzStep^[8] x = 27 * s + 10 := by
    rw [hs, it8, e1, e2, e3, e4, e5, e6, e7, e8]
  have hgt : x < collatzStep^[8] x := lt_iterate_of_exitCandidate h (by omega : 7 < H)
  rw [hit] at hgt
  omega

private theorem die19 {X H x s : ℕ} (hH : 6 ≤ H) (h : ExitCandidate X H x)
    (hs : x = 32 * s + 19) : False := by
  have e1 : collatzStep (32 * s + 19) = 96 * s + 58 := stepO _ (16 * s + 9) _ (by ring) (by ring)
  have e2 : collatzStep (96 * s + 58) = 48 * s + 29 := stepE _ _ (by ring)
  have e3 : collatzStep (48 * s + 29) = 144 * s + 88 := stepO _ (24 * s + 14) _ (by ring) (by ring)
  have e4 : collatzStep (144 * s + 88) = 72 * s + 44 := stepE _ _ (by ring)
  have e5 : collatzStep (72 * s + 44) = 36 * s + 22 := stepE _ _ (by ring)
  have e6 : collatzStep (36 * s + 22) = 18 * s + 11 := stepE _ _ (by ring)
  have hit : collatzStep^[6] x = 18 * s + 11 := by rw [hs, it6, e1, e2, e3, e4, e5, e6]
  have hgt : x < collatzStep^[6] x := lt_iterate_of_exitCandidate h (by omega : 5 < H)
  rw [hit] at hgt
  omega

private theorem die23 {X H x s : ℕ} (hH : 8 ≤ H) (h : ExitCandidate X H x)
    (hs : x = 32 * s + 23) : False := by
  have e1 : collatzStep (32 * s + 23) = 96 * s + 70 := stepO _ (16 * s + 11) _ (by ring) (by ring)
  have e2 : collatzStep (96 * s + 70) = 48 * s + 35 := stepE _ _ (by ring)
  have e3 : collatzStep (48 * s + 35) = 144 * s + 106 := stepO _ (24 * s + 17) _ (by ring) (by ring)
  have e4 : collatzStep (144 * s + 106) = 72 * s + 53 := stepE _ _ (by ring)
  have e5 : collatzStep (72 * s + 53) = 216 * s + 160 := stepO _ (36 * s + 26) _ (by ring) (by ring)
  have e6 : collatzStep (216 * s + 160) = 108 * s + 80 := stepE _ _ (by ring)
  have e7 : collatzStep (108 * s + 80) = 54 * s + 40 := stepE _ _ (by ring)
  have e8 : collatzStep (54 * s + 40) = 27 * s + 20 := stepE _ _ (by ring)
  have hit : collatzStep^[8] x = 27 * s + 20 := by
    rw [hs, it8, e1, e2, e3, e4, e5, e6, e7, e8]
  have hgt : x < collatzStep^[8] x := lt_iterate_of_exitCandidate h (by omega : 7 < H)
  rw [hit] at hgt
  omega

/-! ### The sieve -/

/-- No exit candidate lies in the class `3 mod 16`, once the escape test runs six steps.
Both lifts `3` and `19 mod 32` return to or below their own value at the sixth step. At `H = 5`
such candidates do exist, so the step count is sharp. -/
theorem exitCandidate_mod16_ne_three {X H x : ℕ} (hH : 6 ≤ H) (h : ExitCandidate X H x) :
    x % 16 ≠ 3 := by
  intro h16
  have h32 : x % 32 = 3 ∨ x % 32 = 19 := by omega
  rcases h32 with h' | h'
  · exact die3 (s := x / 32) hH h (by omega)
  · exact die19 (s := x / 32) hH h (by omega)

/-- Once the escape test runs eight steps an exit candidate occupies only four of the thirty-two
residue classes modulo 32, where `x % 4 = 3` alone allows eight. The classes `3, 11, 19, 23`
return to or below their own value within eight steps. -/
theorem exitCandidate_mod32 {X H x : ℕ} (hH : 8 ≤ H) (h : ExitCandidate X H x) :
    x % 32 = 7 ∨ x % 32 = 15 ∨ x % 32 = 27 ∨ x % 32 = 31 := by
  have h4 : x % 4 = 3 := h.2.1
  have h32 : x % 32 = 3 ∨ x % 32 = 7 ∨ x % 32 = 11 ∨ x % 32 = 15 ∨ x % 32 = 19 ∨
      x % 32 = 23 ∨ x % 32 = 27 ∨ x % 32 = 31 := by omega
  rcases h32 with h' | h' | h' | h' | h' | h' | h' | h'
  · exact (die3 (s := x / 32) (by omega) h (by omega)).elim
  · exact Or.inl h'
  · exact (die11 (s := x / 32) hH h (by omega)).elim
  · exact Or.inr (Or.inl h')
  · exact (die19 (s := x / 32) (by omega) h (by omega)).elim
  · exact (die23 (s := x / 32) hH h (by omega)).elim
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr h'))

/-- The same sieve in closed form: the surviving classes `7, 15, 31 mod 32` are exactly the
class `7 mod 8`, and the one remaining class is `27 mod 32`. -/
theorem exitCandidate_mod8_or_mod32 {X H x : ℕ} (hH : 8 ≤ H) (h : ExitCandidate X H x) :
    x % 8 = 7 ∨ x % 32 = 27 := by
  rcases exitCandidate_mod32 hH h with h' | h' | h' | h'
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr h'
  · exact Or.inl (by omega)

/-- On the class `3 mod 8` the window of the cutoff shrinks from relative width `1/3` to `1/9`:
the fifth iterate is `(9 * x + 5) / 8` and it has to clear `X` too. -/
theorem exitCandidate_window_mod8 {X H x : ℕ} (hH : 5 ≤ H) (h : ExitCandidate X H x)
    (h8 : x % 8 = 3) : 8 * X < 9 * x + 5 := by
  obtain ⟨t, ht⟩ : ∃ t, x = 8 * t + 3 := ⟨x / 8, by omega⟩
  have e1 : collatzStep (8 * t + 3) = 24 * t + 10 := stepO _ (4 * t + 1) _ (by ring) (by ring)
  have e2 : collatzStep (24 * t + 10) = 12 * t + 5 := stepE _ _ (by ring)
  have e3 : collatzStep (12 * t + 5) = 36 * t + 16 := stepO _ (6 * t + 2) _ (by ring) (by ring)
  have e4 : collatzStep (36 * t + 16) = 18 * t + 8 := stepE _ _ (by ring)
  have e5 : collatzStep (18 * t + 8) = 9 * t + 4 := stepE _ _ (by ring)
  have hit : collatzStep^[5] x = 9 * t + 4 := by rw [ht, it5, e1, e2, e3, e4, e5]
  have hgt : X < collatzStep^[5] x := h.2.2.2 4 (by omega)
  rw [hit] at hgt
  omega

/-- **The sieve.** With an eight-step escape test, every exit candidate of the cutoff `X` lies
either in the class `7 mod 8`, or in the single class `27 mod 32` inside the top ninth of
`[0, X]`. The ledger's own test allows all of `x % 4 = 3` inside the top third. -/
theorem exitCandidate_sieve {X H x : ℕ} (hH : 8 ≤ H) (h : ExitCandidate X H x) :
    x % 8 = 7 ∨ (x % 32 = 27 ∧ 8 * X < 9 * x + 5) := by
  rcases exitCandidate_mod8_or_mod32 hH h with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', exitCandidate_window_mod8 (by omega) h (by omega)⟩

/-! ### Feeding the sieve to the landed return-certificate reduction

`noDivergentOrbit_iff_unbounded_exit_checks` (Collatz/Ledger/ExitCheck.lean) asks for a
`ReturnOrRepeat` witness at every exit candidate of cofinally many cutoffs. By the sieve the
witnesses only have to be produced on the surviving classes. -/

theorem exitCertificate_of_sieved {X H C : ℕ} (hH : 8 ≤ H)
    (h : ∀ x, x % 8 = 7 ∨ x % 32 = 27 → ExitCandidate X H x → ReturnOrRepeat X C x) :
    ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x :=
  fun x hx => h x (exitCandidate_mod8_or_mod32 hH hx) hx

/-- The split form, which also hands the narrow window to the `27 mod 32` branch. -/
theorem exitCertificate_of_sieved_split {X H C : ℕ} (hH : 8 ≤ H)
    (h7 : ∀ x, x % 8 = 7 → ExitCandidate X H x → ReturnOrRepeat X C x)
    (h27 : ∀ x, x % 32 = 27 → 8 * X < 9 * x + 5 → ExitCandidate X H x → ReturnOrRepeat X C x) :
    ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x := by
  intro x hx
  rcases exitCandidate_sieve hH hx with h' | ⟨h', hwin⟩
  · exact h7 x h' hx
  · exact h27 x h' hwin hx

end CollatzConjecture.ExitWindow

#print axioms CollatzConjecture.ExitWindow.lt_iterate_of_exitCandidate
#print axioms CollatzConjecture.ExitWindow.exitCandidate_mod16_ne_three
#print axioms CollatzConjecture.ExitWindow.exitCandidate_mod32
#print axioms CollatzConjecture.ExitWindow.exitCandidate_mod8_or_mod32
#print axioms CollatzConjecture.ExitWindow.exitCandidate_window_mod8
#print axioms CollatzConjecture.ExitWindow.exitCandidate_sieve
#print axioms CollatzConjecture.ExitWindow.exitCertificate_of_sieved
#print axioms CollatzConjecture.ExitWindow.exitCertificate_of_sieved_split
