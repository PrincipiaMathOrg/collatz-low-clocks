import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# Primitive cleared numerators of rational cycle words

This supplies the finite primitive-state claim G02 in the Gram/saturation
notes, strengthened to coprimality of consecutive cleared numerators.
Only positivity of the signed cycle denominator is required in the
word-specific results. No binary-alphabet, primitive-rotation, factorization,
or outside analytic assumption is used. The imported phase definitions and
edge formulas apply to arbitrary exponent words.

The general natural edge lemmas also show that neither finiteness nor
bijectivity of the successor map is needed to exclude a common divisor.
This file does not exclude nontrivial cycles.
-/

namespace CollatzConjecture.PrimitiveCycleStates

open BinaryAlphabet

/-- Reduced affine neighbors have coprime numerators. -/
theorem coprime_of_affine_edge {y z b t : ℕ}
    (hb : Nat.Coprime y b) (he : t * z = 3 * y + b) :
    Nat.Coprime y z := by
  have hy : Nat.gcd y z ∣ 3 * y :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left y z) 3
  have hz : Nat.gcd y z ∣ t * z :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right y z) t
  rw [he] at hz
  have hdb : Nat.gcd y z ∣ b := (Nat.dvd_add_iff_right hy).mpr hz
  have hdone : Nat.gcd y z ∣ 1 := by
    simpa only [hb.gcd_eq_one] using Nat.dvd_gcd (Nat.gcd_dvd_left y z) hdb
  exact Nat.dvd_one.mp hdone

/-- Each cleared numerator is coprime to the common reduced denominator. -/
theorem phaseHeight_coprime_den (w : List ℕ)
    (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    Nat.Coprime (phaseHeight w i) (cycleRoot w).den := by
  have hn : 0 ≤ (phaseRoot w i).num :=
    (Rat.num_pos.mpr (phaseRoot_pos w hd i)).le
  have habs : (phaseRoot w i).num.toNat = (phaseRoot w i).num.natAbs := by
    exact_mod_cast ((Int.natCast_toNat_eq_self.mpr hn).trans
      (Int.natAbs_of_nonneg hn).symm)
  have hr := (phaseRoot w i).reduced
  have hden : (phaseRoot w i).den = (cycleRoot w).den :=
    cycleRoot_den_list_rotate w i.val hd
  rw [hden] at hr
  simpa only [phaseHeight, habs] using hr

/-- Consecutive cleared numerators are coprime, without a binary assumption. -/
theorem phaseHeight_coprime_next (w : List ℕ)
    (hd : 0 < cycleDenominator w) (i : Fin w.length) :
    Nat.Coprime (phaseHeight w i)
      (phaseHeight w ((finRotate w.length) i)) := by
  exact coprime_of_affine_edge (phaseHeight_coprime_den w hd i)
    (phaseHeight_edge w hd i)


/-- Any common divisor of a nonempty reduced affine state family is one. -/
theorem common_dvd_eq_one_of_affine_edges {ι : Type*} [Nonempty ι]
    (next : ι → ι) (t y : ι → ℕ) (b d : ℕ)
    (hcop : ∀ i, Nat.Coprime (y i) b)
    (hedge : ∀ i, t i * y (next i) = 3 * y i + b)
    (hdiv : ∀ i, d ∣ y i) : d = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hpair := coprime_of_affine_edge (hcop i) (hedge i)
  have hdone : d ∣ 1 := by
    simpa only [hpair.gcd_eq_one] using Nat.dvd_gcd (hdiv i) (hdiv (next i))
  exact Nat.dvd_one.mp hdone

/-- A nonempty finite reduced affine state vector is primitive. -/
theorem gcd_eq_one_of_affine_edges {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : ι → ι) (t y : ι → ℕ) (b : ℕ)
    (hcop : ∀ i, Nat.Coprime (y i) b)
    (hedge : ∀ i, t i * y (next i) = 3 * y i + b) :
    Finset.univ.gcd y = 1 := by
  apply common_dvd_eq_one_of_affine_edges next t y b (Finset.univ.gcd y) hcop hedge
  intro i
  exact Finset.gcd_dvd (Finset.mem_univ i)

/-- Any common divisor of all rotated cleared numerators equals one. -/
theorem common_dvd_phaseHeight_eq_one (w : List ℕ)
    (hd : 0 < cycleDenominator w) (d : ℕ)
    (hdiv : ∀ i : Fin w.length, d ∣ phaseHeight w i) : d = 1 := by
  have hw : 0 < w.length := by
    by_contra! hzero
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, cycleDenominator] at hd
  let : Nonempty (Fin w.length) := ⟨⟨0, hw⟩⟩
  exact common_dvd_eq_one_of_affine_edges (finRotate w.length)
    (fun i => 2 ^ phaseExponent w i) (phaseHeight w) (cycleRoot w).den d
    (phaseHeight_coprime_den w hd) (phaseHeight_edge w hd) hdiv

/-- The actual cleared rational cycle-state vector has gcd one. -/
theorem gcd_phaseHeight_eq_one (w : List ℕ)
    (hd : 0 < cycleDenominator w) :
    Finset.univ.gcd (phaseHeight w) = 1 := by
  apply common_dvd_phaseHeight_eq_one w hd
  intro i
  exact Finset.gcd_dvd (Finset.mem_univ i)

#print axioms coprime_of_affine_edge
#print axioms phaseHeight_coprime_den
#print axioms phaseHeight_coprime_next
#print axioms common_dvd_eq_one_of_affine_edges
#print axioms gcd_eq_one_of_affine_edges
#print axioms common_dvd_phaseHeight_eq_one
#print axioms gcd_phaseHeight_eq_one

end CollatzConjecture.PrimitiveCycleStates
