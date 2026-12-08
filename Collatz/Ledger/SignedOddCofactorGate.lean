import Collatz.Ledger.SignedFiveTransfer
import Collatz.Ledger.ShortcutForkFirstContact

/-! Removing the terminal dyadic denominator gives a smaller visitor to
an odd-cofactor lift of the signed cycle through \(-5\). -/

namespace CollatzConjecture

open Function

private theorem signedFiveOddCofactor_periods (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[3 * n] (2 ^ (3 * n) * m - 5) = 3 ^ (2 * n) * m - 5 := by
  cases n with
  | zero => simp
  | succ n =>
    have hclock : 3 * (n + 1) = 3 * n + 3 := by omega
    have hodd : 2 * (n + 1) = 2 * n + 2 := by omega
    have hprod : 2 ^ (3 * (n + 1)) * m = 8 * (2 ^ (3 * n) * m) := by
      rw [hclock, pow_add]
      ring
    have hround (v : ℕ) (hv : 0 < v) :
        shortcutStep^[3] (8 * v - 5) = 9 * v - 5 := by
      have he : 8 * v - 5 = 3 + 2 ^ 3 * (v - 1) := by norm_num; omega
      rw [he, shortcutIterate_add_pow, show shortcutStep^[3] 3 = 4 by decide,
        show shortcutSlope 3 3 = 9 by decide]
      omega
    rw [hprod, hclock, iterate_add_apply,
      hround _ (by positivity : 0 < 2 ^ (3 * n) * m)]
    rw [show 9 * (2 ^ (3 * n) * m) = 2 ^ (3 * n) * (9 * m) by ring,
      shortcut_signedFive_periods n (9 * m) (by omega), hodd, pow_add]
    ring_nf

private theorem signedFiveOddCofactor_allOdd (t m : ℕ) (hm : 0 < m) :
    shortcutStep^[t] (2 ^ t * m - 1) = 3 ^ t * m - 1 := by
  have hpos : 0 < 2 ^ t * m := by positivity
  have hn : 2 ^ t * m - 1 + 1 = 2 ^ t * m := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix t (2 ^ t * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ t * (2 ^ t * m) = 2 ^ t * (3 ^ t * m) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ t) h
  omega

/-- The terminal word with odd inputs at clocks two and five. -/
theorem signedFiveOddCofactor_gate (k : ℕ) :
    shortcutStep^[6] (52 + 64 * k) = 8 + 9 * k := by
  rw [show 52 + 64 * k = 52 + 2 ^ 6 * k by ring,
    shortcutIterate_add_pow, show shortcutStep^[6] 52 = 8 by decide,
    show shortcutSlope 6 52 = 9 by decide]

/-- The retained odd-cofactor class supplies a smaller unit visitor. -/
theorem signedFiveOddCofactor_smallerVisitor {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (hgate : 3 ^ (2 * n) * m % 64 = 57) :
    let a := 2 ^ (3 * n) * m - 5
    let x := 2 ^ (2 * n + 1) * (3 * m) - 1
    0 < x ∧ Odd x ∧ ¬3 ∣ x ∧ x < a ∧
      shortcutStep^[6 + 3 * n] a = shortcutStep^[6 + (2 * n + 1)] x := by
  let v := 3 ^ (2 * n) * m
  let k := v / 64
  let a := 2 ^ (3 * n) * m - 5
  let x := 2 ^ (2 * n + 1) * (3 * m) - 1
  change 0 < x ∧ Odd x ∧ ¬3 ∣ x ∧ x < a ∧ _
  have hV : v = 57 + 64 * k := by dsimp only [k]; change v % 64 = 57 at hgate; omega
  have hb : v - 5 = 52 + 64 * k := by omega
  have hxform : x = 6 * (2 ^ (2 * n) * m) - 1 := by
    dsimp only [x]
    rw [pow_succ]
    ring_nf
  have h4 : 4 ≤ (2 : ℕ) ^ (2 * n) := by
    change (2 : ℕ) ^ 2 ≤ 2 ^ (2 * n)
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have ht : 4 ≤ 2 ^ (2 * n) * m := h4.trans (by
    simpa using Nat.mul_le_mul_left (2 ^ (2 * n)) (by omega : 1 ≤ m))
  have hA : 2 ^ (3 * n) * m = 2 ^ n * (2 ^ (2 * n) * m) := by
    rw [show 3 * n = n + 2 * n by omega, pow_add]
    ring
  have h8 : 8 ≤ (2 : ℕ) ^ n := by
    change (2 : ℕ) ^ 3 ≤ 2 ^ n
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have hB : 8 * (2 ^ (2 * n) * m) ≤ 2 ^ (3 * n) * m := by
    rw [hA]
    exact Nat.mul_le_mul_right _ h8
  have haHit : shortcutStep^[3 * n] a = v - 5 :=
    signedFiveOddCofactor_periods n m hm
  have h3m : 0 < 3 * m := by omega
  have hxHit : shortcutStep^[2 * n + 1] x = 2 ^ 6 * (8 + 9 * k) := by
    dsimp only [x]
    rw [signedFiveOddCofactor_allOdd (2 * n + 1) (3 * m) h3m,
      pow_succ, show 3 ^ (2 * n) * 3 * (3 * m) = 9 * v by dsimp only [v]; ring,
      hV]
    omega
  refine ⟨by rw [hxform]; omega, ?_, ?_, ?_, ?_⟩
  · rw [hxform, Nat.odd_iff]
    omega
  · rw [hxform]
    rintro ⟨q, hq⟩
    omega
  · dsimp only [a]
    rw [hxform]
    omega
  · rw [iterate_add_apply, iterate_add_apply, haHit, hxHit, hb,
      signedFiveOddCofactor_gate, shortcutFork_halvings]

/-- A least unbounded unit does not lie in the odd-cofactor gate. -/
theorem signedFiveOddCofactor_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hn : 3 ≤ n) (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * n) * m - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * n) * m - 5 → ¬3 ∣ x → HasBoundedOrbit x) :
    3 ^ (2 * n) * m % 64 ≠ 57 := by
  intro hgate
  obtain ⟨hx, _, hunit, hlt, hcontact⟩ := signedFiveOddCofactor_smallerVisitor hn hm hgate
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin _ hx hlt hunit))

#print axioms signedFiveOddCofactor_gate
#print axioms signedFiveOddCofactor_smallerVisitor
#print axioms signedFiveOddCofactor_excluded_of_leastUnboundedUnit

end CollatzConjecture
