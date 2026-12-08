import Collatz.Ledger.SignedFiveTransfer
import Collatz.Ledger.ShortcutForkFirstContact

/-! Exhausting the initial dyadic lift before testing a fixed translated pair. -/

namespace CollatzConjecture

open Function

private theorem signedFive_adaptive_odd_run (r m : ℕ) (hm : 0 < m) :
    shortcutStep^[r] (2 ^ r * m - 1) = 3 ^ r * m - 1 := by
  have hp : 0 < 2 ^ r * m := by positivity
  have hn : 2 ^ r * m - 1 + 1 = 2 ^ r * m := Nat.sub_add_cancel (by omega)
  have hodd : AllOddShortcutPrefix r (2 ^ r * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hodd
  rw [hn, show 3 ^ r * (2 ^ r * m) = 2 ^ r * (3 ^ r * m) by ring] at h
  have hè := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ r) h
  omega

/-- For at least one complete signed minus-five period, a positive lift
requires only a positive multiplier. -/
theorem shortcut_signedFive_periods_of_positive {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    shortcutStep^[3 * n] (2 ^ (3 * n) * m - 5) = 3 ^ (2 * n) * m - 5 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow : 2 ^ (3 * (r + 1)) * m = 8 * (2 ^ (3 * r) * m) := by
    rw [show 3 * (r + 1) = 3 * r + 3 by omega, pow_add]
    ring
  have hRound (u : ℕ) (hu : 0 < u) : shortcutStep^[3] (8 * u - 5) = 9 * u - 5 := by
    rw [show 8 * u - 5 = 3 + 2 ^ 3 * (u - 1) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 3 = 4 by decide,
      show shortcutSlope 3 3 = 9 by decide]
    omega
  rw [hpow, show 3 * (r + 1) = 3 * r + 3 by omega, iterate_add_apply, hRound _ (by positivity)]
  rw [show 9 * (2 ^ (3 * r) * m) = 2 ^ (3 * r) * (9 * m) by ring,
    shortcut_signedFive_periods r (9 * m) (by omega),
    show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
  ring_nf

/-- Match the number of halvings of the signed cycle to the depth of the
translation. After the shared clock the two actual states differ by four. -/
theorem signedFive_pair_aligned_at_full_clock {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    shortcutStep^[3 * n] (2 ^ (3 * n) * m - 5) = 3 ^ (2 * n) * m - 5 ∧
      shortcutStep^[3 * n] (2 ^ (3 * n) * m - 2 ^ n) = 3 ^ (2 * n) * m - 1 := by
  refine ⟨shortcut_signedFive_periods_of_positive hn hm, ?_⟩
  have hprod : 2 ^ (3 * n) * m = 2 ^ n * (2 ^ (2 * n) * m) := by
    rw [show 3 * n = n + 2 * n by omega, pow_add, mul_assoc]
  have hfactor : 2 ^ (3 * n) * m - 2 ^ n = 2 ^ n * (2 ^ (2 * n) * m - 1) := by
    rw [hprod, Nat.mul_sub_left_distrib, mul_one]
  rw [hfactor, show 3 * n = 2 * n + n by omega,
    iterate_add_apply, shortcutFork_halvings, signedFive_adaptive_odd_run _ _ hm]

/-- A least unbounded unit after two or more complete signed minus-five
periods cannot share an eventual endpoint with the shift by four at their
exit. This applies also when the remaining lift multiplier is odd. -/
theorem signedFive_plusFour_excluded_of_leastUnboundedUnit {n m : ℕ} (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * (n + 2)) * m - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (n + 2)) * m - 5 →
      ¬ 3 ∣ x → HasBoundedOrbit x) (i j : ℕ) :
    shortcutStep^[i] (3 ^ (2 * (n + 2)) * m - 5) ≠
      shortcutStep^[j] (3 ^ (2 * (n + 2)) * m - 1) := by
  intro he
  let x := 2 ^ (2 * n + 3) * (3 * m) - 1
  have hxform : x = 3 * (2 ^ (2 * n + 3) * m) - 1 := by dsimp only [x]; ring_nf
  have hxpos : 0 < 2 ^ (2 * n + 3) * m := by positivity
  have haform : 2 ^ (3 * (n + 2)) * m = 8 * (2 ^ (3 * n + 3) * m) := by
    rw [show 3 * (n + 2) = (3 * n + 3) + 3 by omega, pow_add]
    ring
  have hmono : 2 ^ (2 * n + 3) * m ≤ 2 ^ (3 * n + 3) * m :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hsmall : x < 2 ^ (3 * (n + 2)) * m - 5 := by rw [hxform, haform]; omega
  have hunit : ¬ 3 ∣ x := by rintro ⟨w, hw⟩; omega
  have hxHit : shortcutStep^[2 * n + 3] x = 3 ^ (2 * (n + 2)) * m - 1 := by
    dsimp only [x]
    rw [signedFive_adaptive_odd_run _ _ (by positivity),
      show 2 * (n + 2) = (2 * n + 3) + 1 by omega, pow_add]
    ring_nf
  have haHit := shortcut_signedFive_periods_of_positive (n := n + 2) (by omega) hm
  have hcommon : shortcutStep^[i + 3 * (n + 2)] (2 ^ (3 * (n + 2)) * m - 5) =
      shortcutStep^[j + (2 * n + 3)] x := by rwa [iterate_add_apply, iterate_add_apply, haHit, hxHit]
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcommon).2 (hmin x (by omega) hsmall hunit))

/-- A balanced terminal merger for the fixed shift by four. -/
theorem signedFive_plusFour_gate (k : ℕ) :
    shortcutStep^[7] (20 + 128 * k) = shortcutStep^[7] (24 + 128 * k) := by
  rw [show 20 + 128 * k = 20 + 2 ^ 7 * k by norm_num,
    show 24 + 128 * k = 24 + 2 ^ 7 * k by norm_num,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 20 = 2 by decide, show shortcutStep^[7] 24 = 2 by decide,
    show shortcutSlope 7 20 = 9 by decide, show shortcutSlope 7 24 = 9 by decide]

theorem signedFive_plusFour_gate_excluded_of_leastUnboundedUnit {n m : ℕ} (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * (n + 2)) * m - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (n + 2)) * m - 5 →
      ¬ 3 ∣ x → HasBoundedOrbit x) : 3 ^ (2 * (n + 2)) * m % 128 ≠ 25 := by
  intro hgate
  let v : ℕ := 3 ^ (2 * (n + 2)) * m
  let k := v / 128
  change v % 128 = 25 at hgate
  have hrep : v = 25 + 128 * k := by dsimp only [k]; omega
  have hb : v - 5 = 20 + 128 * k := by omega
  have hy : v - 1 = 24 + 128 * k := by omega
  apply signedFive_plusFour_excluded_of_leastUnboundedUnit hm hun hmin 7 7
  change shortcutStep^[7] (v - 5) = shortcutStep^[7] (v - 1)
  rw [hb, hy]
  exact signedFive_plusFour_gate k

/-- With lift multiplier nine the residue gate excludes every period count
congruent to ten modulo sixteen, assuming the least-start hypotheses. -/
theorem signedFive_multiplierNine_tenModSixteen {k : ℕ}
    (hun : HasUnboundedOrbit (2 ^ (3 * (16 * k + 10)) * 9 - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (16 * k + 10)) * 9 - 5 →
      ¬ 3 ∣ x → HasBoundedOrbit x) : False := by
  have he := signedFive_plusFour_gate_excluded_of_leastUnboundedUnit
    (n := 16 * k + 8) (m := 9) (by decide)
  rw [show 16 * k + 8 + 2 = 16 * k + 10 by omega] at he
  apply he hun hmin
  have hmul : (3 : ℕ) ^ (2 * (16 * k + 10)) * 9 = 9 ^ (16 * k + 11) := by
    calc
      _ = (9 : ℕ) ^ (16 * k + 10) * 9 := by
        rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
      _ = _ := (pow_succ (9 : ℕ) (16 * k + 10)).symm
  have hstep : (9 : ℕ) ^ 16 ≡ 1 [MOD 128] := by decide
  have hbase : (9 : ℕ) ^ 11 ≡ 25 [MOD 128] := by decide
  rw [hmul, pow_add, pow_mul]
  have hproduct : ((9 : ℕ) ^ 16) ^ k * 9 ^ 11 ≡ 25 [MOD 128] := by
    simpa only [one_pow, one_mul] using (hstep.pow k).mul hbase
  change ((9 : ℕ) ^ 16) ^ k * 9 ^ 11 % 128 = 25 % 128 at hproduct
  exact hproduct

#print axioms shortcut_signedFive_periods_of_positive
#print axioms signedFive_pair_aligned_at_full_clock
#print axioms signedFive_plusFour_excluded_of_leastUnboundedUnit
#print axioms signedFive_plusFour_gate
#print axioms signedFive_plusFour_gate_excluded_of_leastUnboundedUnit
#print axioms signedFive_multiplierNine_tenModSixteen

end CollatzConjecture
