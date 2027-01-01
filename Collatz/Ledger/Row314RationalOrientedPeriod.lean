import Collatz.Ledger.Row314RationalCyclePeriods
import Collatz.Ledger.Row314RationalPositiveCycles

namespace CollatzConjecture.Row314RationalOrientedPeriod

open Row314BatchRationalDiscount (cap)
open private amplification from Collatz.Ledger.Row314BatchRationalAllCallers
open private three_odd from Collatz.Ledger.Row314RationalPositiveCycles

private theorem separate {x y h : ℕ} (hx : 0<x) (hy : 0<y) (hh : 0<h) (ne : x≠y) :
    ∃ m : ℕ, 0 < m ∧ cap*min ((x^h)^m) ((y^h)^m) < max ((x^h)^m) ((y^h)^m) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have gap := Nat.pow_lt_pow_left lt hh.ne'
    obtain ⟨m,hm,room⟩ := amplification (Nat.pow_pos hx) gap
    have order := (Nat.pow_lt_pow_left gap hm.ne').le
    exact ⟨m,hm,by simpa only [min_eq_left order,max_eq_right order] using room⟩
  · have gap := Nat.pow_lt_pow_left gt hh.ne'
    obtain ⟨m,hm,room⟩ := amplification (Nat.pow_pos hy) gap
    have order := (Nat.pow_lt_pow_left gap hm.ne').le
    exact ⟨m,hm,by simpa only [min_eq_right order,max_eq_left order] using room⟩

/-- Either orientation of any nonempty turn can absorb the full price cap
    while each of its two multipliers acts trivially modulo the denominator. -/
theorem period {d p o : ℕ} (hd : 0<d) (six : Nat.Coprime d 6) (hp : 0<p) :
    ∃ n : ℕ, 0<n ∧
      cap*min ((2:ℕ)^(p*n)) (3^(o*n)) < max ((2:ℕ)^(p*n)) (3^(o*n)) ∧
      ((2:ℕ)^(p*n) ≡ 1 [MOD d]) ∧ ((3:ℕ)^(o*n) ≡ 1 [MOD d]) := by
  let h := Nat.totient d
  have hh : 0<h := Nat.totient_pos.mpr hd
  have even : (2:ℕ)^p%2=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ]; omega
  have odd := three_odd o
  have ne : (2:ℕ)^p≠3^o := by omega
  obtain ⟨m,hm,room⟩ := separate (by positivity) (by positivity) hh ne
  have two : (2:ℕ)^h ≡ 1 [MOD d] :=
    Nat.ModEq.pow_totient (six.coprime_dvd_right (by decide : 2∣6)).symm
  have three : (3:ℕ)^h ≡ 1 [MOD d] :=
    Nat.ModEq.pow_totient (six.coprime_dvd_right (by decide : 3∣6)).symm
  have lift {x : ℕ} (a : ℕ) (z : x^h ≡ 1 [MOD d]) : x^(a*(h*m)) ≡ 1 [MOD d] := by
    rw [show a*(h*m)=h*(a*m) by ac_rfl,pow_mul]
    simpa only [one_pow] using z.pow (a*m)
  exact ⟨h*m,Nat.mul_pos hh hm,by simpa only [← pow_mul,Nat.mul_assoc] using room,
    lift p two,lift o three⟩

#print axioms period
end CollatzConjecture.Row314RationalOrientedPeriod

