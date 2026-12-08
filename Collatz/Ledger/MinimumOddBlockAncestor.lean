import Collatz.Ledger.AllOddExitSwitch

namespace CollatzConjecture

open Function

private theorem shortcut_oddBlock_halvings (a h : ℕ) : shortcutStep^[h] (2 ^ h * a) = a := by
  induction h with
  | zero => simp
  | succ h ih =>
      have hshape : (2 : ℕ) ^ (h + 1) * a = 2 * (2 ^ h * a) := by rw [pow_succ]; ring
      have hstep : shortcutStep ((2 : ℕ) ^ (h + 1) * a) = 2 ^ h * a := by
        rw [hshape, shortcutStep, ite_eq_left (even_two_mul _)]
        omega
      rw [iterate_succ_apply, hstep, ih]

/-- A consecutive odd block followed by halvings gives a smaller positive
unit ancestor if the target has enough ternary divisibility and the block expands. -/
theorem shortcut_smallerUnit_of_oddBlock {a j h : ℕ} (hj : 0 < j)
    (hexp : 2 ^ (j + h) < 3 ^ j) (htarget : 3 ^ (j + 1) ∣ 2 ^ h * a + 1) :
    ∃ b, 0 < b ∧ b < a ∧ Odd b ∧ ¬ 3 ∣ b ∧ shortcutStep^[j + h] b = a := by
  obtain ⟨t, ht⟩ := htarget
  let p := 2 ^ j
  let q := 3 ^ j
  let m := 3 * t
  let b := p * m - 1
  have ht' : 2 ^ h * a + 1 = q * m := by
    rw [ht, pow_succ]
    dsimp only [q, m]
    ring
  have hm : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at ht'
    omega
  have hp : 2 ≤ p := by
    simpa only [p, pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hprod : 2 ≤ p * m := by
    exact hp.trans (by simpa using Nat.mul_le_mul_left p hm)
  have hbval : b + 1 = p * m := by dsimp only [b]; omega
  have hbpos : 0 < b := by omega
  have hbodd : Odd b := by
    have he : 2 ∣ b + 1 := by
      rw [hbval]
      exact dvd_mul_of_dvd_left (by simpa only [p, pow_one] using pow_dvd_pow (2 : ℕ) hj) m
    obtain ⟨k, hk⟩ := he
    exact Nat.odd_iff.mpr (by omega)
  have hbunit : ¬ 3 ∣ b := by
    rintro ⟨k, hk⟩
    rw [show p * m = 3 * (p * t) by dsimp only [m]; ring] at hbval
    omega
  have hmul : 2 ^ h * (b + 1) < 2 ^ h * a + 1 := calc
    _ = 2 ^ (j + h) * m := by rw [hbval, pow_add]; dsimp only [p]; ring
    _ < q * m := Nat.mul_lt_mul_of_pos_right hexp hm
    _ = _ := ht'.symm
  have hblt : b < a := by
    by_contra! hba
    have hle := Nat.mul_le_mul_left (2 ^ h) hba
    have h2h : 0 < (2 : ℕ) ^ h := by positivity
    rw [mul_add, mul_one] at hmul
    omega
  have hprefix : AllOddShortcutPrefix j b := by
    apply allOddShortcutPrefix_of_dvd_add_one
    rw [hbval]
    exact dvd_mul_right _ _
  have hpformula := shortcutIterate_add_one_of_allOdd hprefix
  rw [hbval] at hpformula
  have heq : p * (shortcutStep^[j] b + 1) = p * (q * m) := by
    simpa only [p, q, mul_left_comm, mul_assoc] using hpformula
  have hclock := Nat.eq_of_mul_eq_mul_left (by dsimp only [p]; positivity) heq
  have hclock' : shortcutStep^[j] b = 2 ^ h * a := by omega
  refine ⟨b, hbpos, hblt, hbodd, hbunit, ?_⟩
  rw [Nat.add_comm j h, iterate_add_apply, hclock', shortcut_oddBlock_halvings]

/-- This entire ternary class has a smaller odd unit ancestor, reached by six
odd shortcuts followed by three halvings. -/
theorem shortcut_smallerUnit_of_dvd_eight_add_one {a : ℕ} (hd : 3 ^ 7 ∣ 8 * a + 1) :
    ∃ b, 0 < b ∧ b < a ∧ Odd b ∧ ¬ 3 ∣ b ∧ shortcutStep^[9] b = a :=
  shortcut_smallerUnit_of_oddBlock (j := 6) (h := 3) (by decide) (by decide) hd

theorem minimumOddUnit_not_dvd_eight_add_one {a : ℕ}
    (hun : HasUnboundedOrbit a)
    (hmin : ∀ b : ℕ, 0 < b → b < a → ¬ 3 ∣ b → HasBoundedOrbit b) :
    ¬ 3 ^ 7 ∣ 8 * a + 1 := by
  intro hd
  obtain ⟨b, hb, hlt, _, hunit, hmeet⟩ := shortcut_smallerUnit_of_dvd_eight_add_one hd
  have he := hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
    (by simpa only [iterate_zero, id_eq] using hmeet)
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun (he.1 (hmin b hb hlt hunit))

#print axioms shortcut_smallerUnit_of_oddBlock
#print axioms shortcut_smallerUnit_of_dvd_eight_add_one
#print axioms minimumOddUnit_not_dvd_eight_add_one

end CollatzConjecture
