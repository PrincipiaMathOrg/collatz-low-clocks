import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.Ray29PowerResidues

private abbrev Ring := ZMod (3^25)
private abbrev period : ℕ := 2 * 3^24
private abbrev first : ℕ := 193162587111

/-- Modular repeated squaring with a bounded binary expansion. -/
private def binaryPower : ℕ → Ring → ℕ → Ring
  | 0, _, _ => 1
  | d+1, a, n =>
    (if n % 2 = 0 then 1 else a) * binaryPower d (a*a) (n/2)

private theorem binaryPower_correct (d : ℕ) (a : Ring) (n : ℕ) (hn : n < 2^d) :
    binaryPower d a n = a^n := by
  induction d generalizing a n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, binaryPower]
  | succ d ih =>
    have hh : n/2 < 2^d := by rw [pow_succ] at hn; omega
    rw [binaryPower, ih (a*a) (n/2) hh, ← pow_two, ← pow_mul]
    split
    next he => rw [one_mul]; congr 1; omega
    next ho =>
      rw [← pow_succ']
      congr 1
      omega

private theorem certified (n : ℕ) (v : Ring) (hn : n < 2^40)
    (hv : binaryPower 40 2 n = v) : (2 : Ring)^n = v :=
  (binaryPower_correct 40 2 n hn).symm.trans hv

private theorem closed : (2 : Ring)^period = 1 := certified _ _ (by decide) (by decide +kernel)

private theorem first_value : (2 : Ring)^first = 1426592066453 :=
  certified _ _ (by decide) (by decide +kernel)

private theorem exact_order : orderOf (2 : Ring) = period := by
  apply orderOf_eq_of_pow_and_pow_div_prime closed
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · have heq := (Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    subst p
    have hval : (2 : Ring)^(period / 2) = 847288609442 :=
      certified _ _ (by decide) (by decide +kernel)
    rw [hval]
    decide
  · have hp3 := hp.dvd_of_dvd_pow h
    have heq := (Nat.prime_three.eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one
    subst p
    have hval : (2 : Ring)^(period / 3) = 282429536482 :=
      certified _ _ (by decide) (by decide +kernel)
    rw [hval]
    decide

private theorem residue_one_of_pow_eq_one (j : ℕ) (hj : (2 : Ring)^j = 1) :
    (2^j : ℕ) % 847288609443 = 1 := by
  have h : ((2^j : ℕ) : Ring) = ((1 : ℕ) : Ring) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hj
  have hmod := (ZMod.natCast_eq_natCast_iff (2^j) 1 (3^25)).mp h
  unfold Nat.ModEq at hmod
  rw [show (3^25 : ℕ) = 847288609443 by decide] at hmod
  exact hmod.trans (by decide)

theorem period_mod : (2^(2*3^24) : ℕ) % 847288609443 = 1 :=
  residue_one_of_pow_eq_one (2*3^24) closed

theorem exponent_iff (j : ℕ) :
    (2^j : ℕ) % 3^25 = 1426592066453 % 3^25 ↔
      ∃ l : ℕ, j = 193162587111 + (2*3^24)*l := by
  change (2^j ≡ 1426592066453 [MOD 3^25]) ↔ ∃ l : ℕ, j = first + period*l
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← first_value]
  have hfinite : IsOfFinOrder (2 : Ring) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨period, by decide, closed⟩
  rw [hfinite.pow_inj_mod, exact_order]
  have lt : first < period := by decide
  rw [Nat.mod_eq_of_lt lt]
  constructor
  · intro h
    exact ⟨j / period, by rw [← h]; exact (Nat.mod_add_div j period).symm⟩
  · rintro ⟨l, rfl⟩
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

end CollatzConjecture.Ray29PowerResidues
