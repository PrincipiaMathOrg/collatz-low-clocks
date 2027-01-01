import Collatz.Community.Ledger.PureCanonicalHalvingExclusion

namespace CollatzConjecture.PureCanonicalHalvingCylinder
open Function

private theorem phase (s : ℕ) : ∃ first < (2:ℕ)^s, 2^s ∣ 404+33*first := by
  induction s with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ s ih =>
    obtain ⟨t, ht, q, hq⟩ := ih
    have hr : (2:ℕ)^(s+1)=2*2^s := by rw [pow_succ]; ring
    by_cases even : q%2=0
    · refine ⟨t, by rw [hr]; omega, q/2, ?_⟩
      rw [hr,hq]
      have eq : q=2*(q/2) := by omega
      calc
        _ = 2^s*(2*(q/2)) := congrArg ((2:ℕ)^s * ·) eq
        _ = _ := by ring
    · refine ⟨t+2^s, by rw [hr]; omega, (q+33)/2, ?_⟩
      rw [hr]
      calc
        _ = (404+33*t)+2^s*33 := by ring
        _ = 2^s*(q+33) := by rw [hq]; ring
        _ = 2^s*(2*((q+33)/2)) := by congr 1; omega
        _ = _ := by ring

private theorem ninePeriod (s : ℕ) :
    ∃ q : ℕ, (9:ℕ)^(2^s)=1+2^(s+3)*q := by
  induction s with
  | zero => exact ⟨1, by decide⟩
  | succ s ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+2^(s+2)*q^2, ?_⟩
    have h : (2:ℕ)^(s+3)=2*2^(s+2) := by
      rw [show s+3=(s+2)+1 by omega,pow_succ]
      ring
    calc
      _ = ((9:ℕ)^(2^s))^2 := by rw [pow_succ (2:ℕ) s, pow_mul]
      _ = _ := by rw [hq,show s.succ+3=(s+3)+1 by omega,pow_succ,h]; ring

theorem lowerHalves (s : ℕ) : ∃ first < (2:ℕ)^s, ∀ v : ℕ,
    2^(s+3) ∣ ((3:ℕ)^(808+66*(first+2^s*v))-1) := by
  obtain ⟨first, hfirst, q, hq⟩ := phase s
  obtain ⟨d, hd⟩ := ninePeriod s
  have unit : Nat.ModEq (2^(s+3)) ((9:ℕ)^(2^s)) 1 := by
    change (9:ℕ)^(2^s)%2^(s+3)=1%2^(s+3)
    rw [hd,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),Nat.add_zero,Nat.mod_mod]
  refine ⟨first,hfirst,fun v => ?_⟩
  have exponent : 808+66*(first+2^s*v)=2*(2^s*(q+33*v)) := by
    calc
      _ = 2*((404+33*first)+2^s*(33*v)) := by ring
      _ = _ := by rw [hq]; ring
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (3:ℕ)^(808+66*(first+2^s*v)) from
    Nat.succ_le_of_lt (by positivity))).mp
  rw [exponent,pow_mul (3:ℕ) 2,pow_mul]
  simpa only [one_pow,show (3:ℕ)^2=9 by decide] using (unit.pow (q+33*v)).symm

/-- Every fixed clock cap misses an entire grade progression for synchronized
below-quarter lower contacts, in both orientations. -/
theorem noContacts (s : ℕ) : ∃ first < (2:ℕ)^s, ∀ v C r : ℕ,
    let t := first+2^s*v
    let a := 812+66*t
    let B := 2^a-12
    let A := C.log2+1
    0 < C → 4*C < B → C%576 = 244 → r ≤ (s + 3) →
      shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] C) ∧
      shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] (9*C-1)) := by
  obtain ⟨first,hfirst,h⟩ := lowerHalves s
  refine ⟨first,hfirst,fun v C r positive quarter row clock => ?_⟩
  exact PureCanonicalHalvingExclusion.noContact _ C r positive quarter row
    ((Nat.pow_dvd_pow 2 clock).trans (h v))

#print axioms lowerHalves
#print axioms noContacts
end CollatzConjecture.PureCanonicalHalvingCylinder
