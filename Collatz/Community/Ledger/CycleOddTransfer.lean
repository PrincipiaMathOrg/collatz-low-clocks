import Collatz.Ledger.CycleComparison
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Odd transfers between rotations of an odd-length cycle word

For an odd number of odd steps, the positive cycle denominator D is 5 mod 8
once the division count reaches three. Thus 2 has Jacobi symbol -1 modulo D,
so D cannot divide 2^t - 1 for any odd t. No primality assumption is needed.
This extends the adjacent unit transfer test in CycleComparison.
-/

namespace CollatzConjecture.CycleOddTransfer

theorem denominator_mod_eight {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hk : Odd w.length) (hs : 3 ≤ w.sum) : cycleDenominatorNat w % 8 = 5 := by
  have h3 : (3 : ℕ) ^ w.length % 8 = 3 := by
    obtain ⟨n, hn⟩ := hk
    rw [hn, pow_succ, pow_mul]
    have h9 : (3 ^ 2 : ℕ) ^ n ≡ 1 ^ n [MOD 8] :=
      (show (3 : ℕ) ^ 2 ≡ 1 [MOD 8] by decide).pow n
    rw [one_pow] at h9
    exact h9.mul_right 3
  have h2 : (2 : ℕ) ^ w.sum % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hs)
  rw [← cycleDenominatorNat_add w hd] at h2
  omega

theorem not_dvd_odd_mersenne {D t : ℕ} (hD : D % 8 = 5) (ht : Odd t) :
    ¬ D ∣ (2 : ℕ) ^ t - 1 := by
  intro h
  have ho : Odd D := by rw [Nat.odd_iff]; omega
  have hc : (D : ZMod 8) = 5 := by
    rw [← ZMod.natCast_mod D 8, hD]
    norm_num
  have hj : jacobiSym 2 D = -1 := by
    rw [jacobiSym.at_two ho, hc]
    decide
  have hle : 1 ≤ (2 : ℕ) ^ t := Nat.succ_le_of_lt (by positivity)
  have hm : (1 : ℕ) ≡ 2 ^ t [MOD D] := (Nat.modEq_iff_dvd' hle).mpr h
  have hi : (1 : ℤ) % (D : ℤ) = (2 : ℤ) ^ t % (D : ℤ) := by
    change (1 : ℕ) % D = 2 ^ t % D at hm
    exact_mod_cast hm
  have he := jacobiSym.mod_left' hi
  rw [jacobiSym.one_left, jacobiSym.pow_left, hj, ht.neg_one_pow] at he
  norm_num at he

/-- The two words need not be rotations of one another for this test. -/
theorem not_both_integral {p q : List ℕ} {a b t : ℕ}
    (hd : 0 < cycleDenominator (p ++ ((a + t) :: b :: q)))
    (hk : Odd (p ++ ((a + t) :: b :: q)).length)
    (hs : 3 ≤ (p ++ ((a + t) :: b :: q)).sum) (ht : Odd t)
    (hu : (cycleRoot (p ++ ((a + t) :: b :: q))).den = 1)
    (hv : (cycleRoot (p ++ (a :: (b + t) :: q))).den = 1) : False :=
  not_dvd_odd_mersenne (denominator_mod_eight hd hk hs) ht
    (cycleDenominatorNat_dvd_adjacent_transfer hd hu hv)

/-- An odd shift of divisions between adjacent entries of two rotations
excludes integrality, for any odd length and total division count at least three. -/
theorem not_integral_of_rotations {w p q : List ℕ} {a b t i j : ℕ}
    (hd : 0 < cycleDenominator w) (hk : Odd w.length) (hs : 3 ≤ w.sum)
    (ht : Odd t) (hl : w.rotate i = p ++ ((a + t) :: b :: q))
    (hr : w.rotate j = p ++ (a :: (b + t) :: q)) : (cycleRoot w).den ≠ 1 := by
  intro h
  have hd' : 0 < cycleDenominator (w.rotate i) := by
    rw [cycleDenominator_list_rotate]; exact hd
  have hk' : Odd (w.rotate i).length := by simpa using hk
  have hs' : 3 ≤ (w.rotate i).sum := by
    rw [(List.rotate_perm w i).sum_eq]
    exact hs
  have hu := (cycleRoot_den_list_rotate w i hd).trans h
  have hv := (cycleRoot_den_list_rotate w j hd).trans h
  rw [hl] at hd' hk' hs' hu
  rw [hr] at hv
  exact not_both_integral hd' hk' hs' ht hu hv

theorem cycleRoot_eq_one_of_integral_long_word_odd_transfer
    (w : List ℕ) (hlen : 5 ≤ w.length) (_hwpos : ∀ a ∈ w, 0 < a)
    (hslo : w.length < w.sum) (_hshi : w.sum < 2 * w.length)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {p q : List ℕ} {a b t i j : ℕ} (hk : Odd w.length) (ht : Odd t)
    (hl : w.rotate i = p ++ ((a + t) :: b :: q))
    (hr : w.rotate j = p ++ (a :: (b + t) :: q)) : cycleRoot w = 1 :=
  (not_integral_of_rotations hd hk (le_trans (by decide : 3 ≤ 5) (le_trans hlen hslo.le)) ht hl hr hden).elim

#print axioms denominator_mod_eight
#print axioms not_dvd_odd_mersenne
#print axioms not_both_integral
#print axioms not_integral_of_rotations
#print axioms cycleRoot_eq_one_of_integral_long_word_odd_transfer

end CollatzConjecture.CycleOddTransfer
