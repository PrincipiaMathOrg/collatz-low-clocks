import Collatz.Community.Ledger.Row314BatchRationalAllCallers
import Mathlib.FieldTheory.Finite.Basic

namespace CollatzConjecture.Row314RationalCyclePeriods

open Row314BatchRationalDiscount (cap)
open private amplification from Collatz.Community.Ledger.Row314BatchRationalAllCallers

/-- The return can absorb the full height-one fee ratio and preserve the
    rational numerator's residue at any denominator coprime to six. -/
theorem period {d p o : ℕ} (hd : 0<d) (primeToSix : Nat.Coprime d 6)
    (contraction : (3:ℕ)^o < 2^p) :
    ∃ n : ℕ, 0<n ∧ cap*3^(o*n)<2^(p*n) ∧
      (d:ℤ) ∣ (2:ℤ)^(p*n)-3^(o*n) := by
  let h := Nat.totient d
  have hp : 0<h := Nat.totient_pos.mpr hd
  have ratio : ((3:ℕ)^o)^h < (2^p)^h := Nat.pow_lt_pow_left contraction hp.ne'
  obtain ⟨m,hm,gain⟩ := amplification (by positivity : 0<((3:ℕ)^o)^h) ratio
  have mod_two : (2:ℕ)^h ≡ 1 [MOD d] :=
    Nat.ModEq.pow_totient (primeToSix.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have mod_three : (3:ℕ)^h ≡ 1 [MOD d] :=
    Nat.ModEq.pow_totient (primeToSix.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have lift {x : ℕ} (a : ℕ) (z : x^h ≡ 1 [MOD d]) : x^(a*(h*m)) ≡ 1 [MOD d] := by
    rw [show a*(h*m)=h*(a*m) by ac_rfl,pow_mul]
    simpa only [one_pow] using z.pow (a*m)
  refine ⟨h*m,Nat.mul_pos hp hm,?_,?_⟩
  · simpa only [← pow_mul,Nat.mul_assoc] using gain
  · exact_mod_cast (Nat.modEq_iff_dvd.mp ((lift o mod_three).trans (lift p mod_two).symm))

#print axioms period
end CollatzConjecture.Row314RationalCyclePeriods
