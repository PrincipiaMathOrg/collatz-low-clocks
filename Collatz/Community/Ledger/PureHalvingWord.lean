import Collatz.Community.Ledger.PureHalvingIntercept
import Collatz.Community.Ledger.PureParityWordOrbit

namespace CollatzConjecture.PureHalvingWord
open Function PureParitySuffixBounds PureParityWordOrbit

theorem normalize (word : List Bool) (bias : ℚ) :
    2^word.length * word.foldl PureHalvingIntercept.step bias =
      3^oddCount word*bias + (intercept word : ℚ) := by
  induction word generalizing bias with
  | nil => simp [oddCount, intercept]
  | cons bit tail ih =>
    let next := PureHalvingIntercept.step bias bit
    calc
      _ = 2*((2:ℚ)^tail.length * tail.foldl PureHalvingIntercept.step next) := by
        change (2:ℚ)^(tail.length+1) * tail.foldl PureHalvingIntercept.step next = _
        rw [pow_succ]
        ring
      _ = 2*(3^oddCount tail*next + (intercept tail:ℚ)) := by rw [ih]
      _ = _ := by
        cases bit <;>
          simp [next, PureHalvingIntercept.step, oddCount, intercept, pow_succ] <;>
          ring

private theorem countZero (word : List Bool) (even : ∀ bit ∈ word, bit = false) :
    oddCount word = 0 := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    have bitEven : bit = false := even bit (by simp)
    subst bit
    exact ih (fun b hb => even b (List.mem_cons_of_mem _ hb))

theorem countAtMostOne (tail : List Bool)
    (small : intercept (false :: tail) < 2^(false :: tail).length) :
    oddCount (false :: tail) ≤ 1 := by
  cases tail with
  | nil => decide
  | cons second rest =>
    let word := false :: second :: rest
    have smallRat : (intercept word:ℚ) < 2^word.length := by
      exact_mod_cast (show intercept word < 2^word.length from small)
    have finish : word.foldl PureHalvingIntercept.step 0 < 1 := by
      by_contra h
      have nondecreasing : 1 ≤ word.foldl PureHalvingIntercept.step 0 := le_of_not_gt h
      have multiplied := mul_le_mul_of_nonneg_left nondecreasing
        (show 0 ≤ (2:ℚ)^word.length by positivity)
      rw [mul_one, normalize, mul_zero, zero_add] at multiplied
      exact (not_le_of_gt smallRat) multiplied
    have even := PureHalvingIntercept.afterFirstTwo second rest finish
    have zero := countZero rest even
    cases second <;> simp [oddCount, zero]

private theorem zeroWord (n : ℕ) : orbitWord n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have zeroStep : shortcutStep 0 = 0 := by decide
    simp [orbitWord, zeroStep, ih, List.replicate_succ, parity]

private theorem zeroWordData (n : ℕ) :
    oddCount (List.replicate n false) = 0 ∧ intercept (List.replicate n false)+1 = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨ih.1, ?_⟩
    calc
      _ = 2*(intercept (List.replicate n false)+1) := by
        rw [intercept, ih.1, pow_zero]
        ring
      _ = 2^(n+1) := by rw [ih.2, pow_succ]; ring

/-- Equal-clock contact with an initial halving run imposes an exponent gap of zero or one
between two exits of the form `3^e-1`. -/
theorem exponentGap (n ep ed : ℕ) (hp : n ≤ ep) (hd : n ≤ ed)
    (halves : 2^n ∣ (3^ep-1))
    (contact : shortcutStep^[n] (3^ep-1) = shortcutStep^[n] (3^ed-1)) :
    ep = ed ∨ ep = ed+1 := by
  let parent := orbitWord n (3^ep-1)
  let donor := orbitWord n (3^ed-1)
  have parentWord : parent = List.replicate n false := by
    change orbitWord n (3^ep-1) = _
    rw [←wordModPow, Nat.mod_eq_zero_of_dvd halves, zeroWord]
  have signedData := powerContact n ep ed hp hd contact
  change ep+oddCount parent = ed+oddCount donor ∧ intercept parent = intercept donor at signedData
  rw [parentWord] at signedData
  obtain ⟨noOdds, evenIntercept⟩ := zeroWordData n
  have donorFew : oddCount donor ≤ 1 := by
    cases n with
    | zero => change 0 ≤ 1; omega
    | succ n =>
      have oddPower : (3:ℕ)^ed % 2 = 1 := by
        have eq := (show Nat.ModEq 2 3 1 by decide).pow ed
        simpa [Nat.ModEq] using eq
      have evenBit : parity ((3:ℕ)^ed-1) = false := by
        have pos : (0:ℕ) < 3^ed := by positivity
        have rem : ((3:ℕ)^ed-1)%2 = 0 := by omega
        simp [parity, rem]
      have shape : donor = false :: orbitWord n (shortcutStep (3^ed-1)) := by
        change orbitWord (n+1) _ = _
        rw [orbitWord, evenBit]
      have small : intercept donor < 2^donor.length := by
        change intercept donor < 2^(orbitWord (n+1) (3^ed-1)).length
        rw [wordLength, ←signedData.2]
        omega
      rw [shape] at small ⊢
      exact countAtMostOne _ small
  rw [noOdds, add_zero] at signedData
  omega

#print axioms countAtMostOne
#print axioms exponentGap

end CollatzConjecture.PureHalvingWord
