import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.OddRunUnits
import Mathlib.NumberTheory.Multiplicity

/-! # Terminal odd runs constrain the even arm of a shortcut fork -/

namespace CollatzConjecture

open Function

/-- If a positive power of two is one modulo a positive power of three,
its exponent is divisible by the full order of two at that modulus. -/
theorem two_mul_three_pow_pred_dvd_of_three_pow_dvd_two_pow_sub_one {r e : ℕ}
    (hr : 0 < r) (he : 0 < e) (hdiv : 3^r ∣ 2^e-1) : 2 * 3^(r-1) ∣ e := by
  have h3 : 3 ∣ 3^r := by
    cases r with
    | zero => omega
    | succ r => exact ⟨3^r, by rw [pow_succ]; ring⟩
  have hpos : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) he.ne'
  have hmod : Nat.ModEq 3 1 (2^e) :=
    (Nat.modEq_iff_dvd' hpos.le).2 (h3.trans hdiv)
  let k := e / 2
  have heven : e = 2*k := by
    by_contra h
    have hodd : e = 2*k+1 := by dsimp only [k] at *; omega
    rw [hodd, pow_succ, pow_mul, show (2 : ℕ)^2 = 4 by decide] at hmod
    have h4 : Nat.ModEq 3 4 1 := by decide
    have h2 : Nat.ModEq 3 (4^k*2) 2 := by simpa using (h4.pow k).mul_right 2
    exact (by decide : ¬Nat.ModEq 3 1 2) (hmod.trans h2)
  have hk : 0 < k := by omega
  have hp : 1 < (4 : ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have hpEq : (2 : ℕ)^e = 4^k := by rw [heven, pow_mul]; rfl
  have hd : 3^r ∣ 4^k-1 := by simpa only [hpEq] using hdiv
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval := (multiplicity_dvd_iff_le (p := 3) (Nat.sub_ne_zero_of_lt hp)).1 hd
  have hlte := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide : Odd 3) (by decide : 1 < 4) (by decide : 3 ∣ 4-1)
    (by decide : ¬3 ∣ 4) hk.ne'
  have h3val : multiplicity (3 : ℕ) 3 = 1 :=
    (Nat.prime_iff.mp Nat.prime_three).irreducible.multiplicity_self
  simp only [one_pow, show (4 : ℕ)-1 = 3 by decide, h3val] at hlte
  have hkd : 3^(r-1) ∣ k :=
    (multiplicity_dvd_iff_le (p := 3) hk.ne').2 (by rw [hlte] at hval; omega)
  obtain ⟨d, hd⟩ := hkd
  exact ⟨d, by rw [heven, hd]; ring⟩

/-- Every odd run adds one to an endpoint divisible by its full odd power of three. -/
theorem three_pow_dvd_shortcutIterate_add_one_of_allOdd {r u : ℕ}
    (h : AllOddShortcutPrefix r u) : 3^r ∣ shortcutStep^[r] u + 1 := by
  have hc : Nat.Coprime (3^r) (2^r) :=
    ((show Nat.Coprime 3 2 by decide).pow_left r).pow_right r
  apply hc.dvd_of_dvd_mul_left
  rw [shortcutIterate_add_one_of_allOdd h]
  exact dvd_mul_right _ _

/-- For two incoming odd runs, one ending at the contact and the other
ending before a positive trailing even run, the trailing clock is a
multiple of the exact ternary order. The even arm visits the resulting
large height before the contact. -/
theorem shortcutFork_terminalOddRuns_force_peak {a b z r₁ r₂ r e : ℕ}
    (ha : AllOddShortcutPrefix r₁ a) (hb : AllOddShortcutPrefix r₂ b)
    (haz : shortcutStep^[r₁] a = z)
    (hcoast : ∀ j < e, Even (shortcutStep^[j] (shortcutStep^[r₂] b)))
    (hbz : shortcutStep^[e] (shortcutStep^[r₂] b) = z)
    (hr : 0 < r) (hr₁ : r ≤ r₁) (hr₂ : r ≤ r₂) (he : 0 < e) :
    2*3^(r-1) ∣ e ∧ 2^(2*3^(r-1))*z ≤ shortcutStep^[r₂] b := by
  have hbHeight : 2^e*z = shortcutStep^[r₂] b := by
    have h := shortcutIterate_mul_of_allEven hcoast
    rwa [hbz] at h
  have hpow {s : ℕ} (hs : r ≤ s) : 3^r ∣ 3^s :=
    ⟨3^(s-r), by rw [← pow_add, Nat.add_sub_of_le hs]⟩
  have hdA : 3^r ∣ z+1 :=
    (hpow hr₁).trans (by simpa only [haz] using three_pow_dvd_shortcutIterate_add_one_of_allOdd ha)
  have hdB : 3^r ∣ 2^e*z+1 :=
    (hpow hr₂).trans (by simpa only [← hbHeight] using three_pow_dvd_shortcutIterate_add_one_of_allOdd hb)
  have hdAB := Nat.dvd_sub (dvd_mul_of_dvd_right hdA (2^e)) hdB
  rw [Nat.mul_add, Nat.mul_one, show 2^e*z+2^e-(2^e*z+1) = 2^e-1 by omega] at hdAB
  have heOrder := two_mul_three_pow_pred_dvd_of_three_pow_dvd_two_pow_sub_one hr he hdAB
  refine ⟨heOrder, ?_⟩
  rw [← hbHeight]
  exact Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd he heOrder))

end CollatzConjecture
