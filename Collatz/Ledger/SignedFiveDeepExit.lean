import Collatz.Ledger.SignedFiveAdaptive

/-! Shortening the signed minus-five replay covers every exit with five
or more initial halvings, by one common five-step merger. -/

namespace CollatzConjecture

open Function

/-- The shortened replay uses two odd inputs where the original trajectory
uses only halvings. The two five-step endpoints agree for every lift. -/
theorem signedFive_deepEvenExit_replay (k : ℕ) :
    shortcutStep^[5] (32 * (8 + 9 * k)) = 8 + 9 * k ∧
      shortcutStep^[5] (24 + 32 * k) = 8 + 9 * k := by
  constructor
  · simpa only [show (2 : ℕ) ^ 5 = 32 by decide] using shortcutFork_halvings 5 (8 + 9 * k)
  · rw [show 24 + 32 * k = 24 + 2 ^ 5 * k by norm_num,
      shortcutIterate_add_pow, show shortcutStep^[5] 24 = 8 by decide,
      show shortcutSlope 5 24 = 9 by decide]

/-- The original signed replay has a strictly smaller, positive odd-unit
visitor whenever the exit is divisible by thirty-two. -/
theorem signedFive_deepEvenExit_smallerVisitor {n m : ℕ} (hm : 0 < m)
    (hgate : 3 ^ (2 * (n + 2)) * m % 32 = 5) :
    let a := 2 ^ (3 * (n + 2)) * m - 5
    ∃ x, 0 < x ∧ Odd x ∧ ¬ 3 ∣ x ∧ x < a ∧
      shortcutStep^[5 + 3 * (n + 2)] a = shortcutStep^[5 + (3 * n + 2)] x := by
  let a := 2 ^ (3 * (n + 2)) * m - 5
  let a' := 2 ^ (3 * (n + 1)) * m - 5
  let v := 2 ^ (3 * n + 2) * m
  let x := 3 * v - 7
  let s := 3 ^ (2 * (n + 1)) * m
  let k := s / 32
  have hN : 3 ^ (2 * (n + 2)) * m = 9 * s := by
    dsimp only [s]
    rw [show 2 * (n + 2) = 2 * (n + 1) + 2 by omega, pow_add]
    ring
  rw [hN] at hgate
  have hs : s = 29 + 32 * k := by dsimp only [k]; omega
  have hb : 9 * s - 5 = 32 * (8 + 9 * k) := by omega
  have hu : s - 5 = 24 + 32 * k := by omega
  have hpow : 4 ≤ (2 : ℕ) ^ (3 * n + 2) := by
    change (2 : ℕ) ^ 2 ≤ _
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hpos : 4 ≤ v := hpow.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ (3 * n + 2)) hm)
  have ha : a = 16 * v - 5 := by
    dsimp only [a, v]
    rw [show 3 * (n + 2) = (3 * n + 2) + 4 by omega, pow_add]
    ring_nf
  have ha' : a' = 2 * v - 5 := by
    dsimp only [a', v]
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, pow_succ]
    ring_nf
  have hodd' : Odd a' := by rw [ha', Nat.odd_iff]; omega
  have hx : shortcutStep a' = x := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd'), ha']
    dsimp only [x]
    omega
  have hEven : Even v := by
    refine ⟨2 ^ (3 * n + 1) * m, ?_⟩
    dsimp only [v]
    rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega, pow_succ]
    ring
  have hOld : shortcutStep^[3 * (n + 2)] a = 9 * s - 5 := by
    rw [← hN]
    exact shortcut_signedFive_periods_of_positive (n := n + 2) (by omega) hm
  have hSide : shortcutStep^[3 * n + 2] x = s - 5 := by
    rw [← hx, ← iterate_succ_apply, show (3 * n + 2).succ = 3 * (n + 1) by omega]
    exact shortcut_signedFive_periods_of_positive (n := n + 1) (by omega) hm
  obtain ⟨hl, hr⟩ := signedFive_deepEvenExit_replay k
  refine ⟨x, by dsimp only [x]; omega, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hEven
    rw [Nat.odd_iff]
    dsimp only [x]
    omega
  · rintro ⟨q, hq⟩
    dsimp only [x] at hq
    omega
  · change x < a
    rw [ha]
    dsimp only [x]
    omega
  · rw [iterate_add_apply, iterate_add_apply, hOld, hSide, hb, hu]
    exact hl.trans hr.symm

/-- The entire half-infinite range of deep even exits is ruled out at a
least unbounded unit after at least two signed minus-five periods. -/
theorem signedFive_deepEvenExit_excluded_of_leastUnboundedUnit {n m : ℕ} (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * (n + 2)) * m - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (n + 2)) * m - 5 →
      ¬ 3 ∣ x → HasBoundedOrbit x) : 3 ^ (2 * (n + 2)) * m % 32 ≠ 5 := by
  intro hgate
  obtain ⟨x, hx, _, hunit, hlt, hcontact⟩ := signedFive_deepEvenExit_smallerVisitor hm hgate
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin x hx hlt hunit))

#print axioms signedFive_deepEvenExit_replay
#print axioms signedFive_deepEvenExit_smallerVisitor
#print axioms signedFive_deepEvenExit_excluded_of_leastUnboundedUnit

end CollatzConjecture
