import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.SignedFiveAdaptive

/-! Exact comparison points for the two shallow even exits of the
minus-seventeen replay. The comparison points can still have different tails. -/

namespace CollatzConjecture

open Function

/-- One ternary division in the exit coefficient gives a smaller positive
unit whose minus-five replay reaches the displayed comparison point. -/
theorem signedSeventeen_smallerFiveCheckpoint {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ x t, 0 < x ∧ ¬ 3 ∣ x ∧ x < 2 ^ (11 * n) * m - 17 ∧
      shortcutStep^[t] x = 3 ^ (7 * n - 1) * m - 5 := by
  let j := (7 * n - 2) / 2
  let r := 7 * n - 1 - 2 * j
  let p := 2 ^ (3 * j) * m
  let B := 3 ^ r
  let x := 2 ^ (3 * j) * (B * m) - 5
  have hj : 0 < j := by dsimp only [j]; omega
  have hr : 1 ≤ r ∧ r ≤ 2 := by dsimp only [r, j]; omega
  have hgrade : 2 * j + r = 7 * n - 1 := by dsimp only [r, j]; omega
  have hclock : 3 * j + 4 ≤ 11 * n := by dsimp only [j]; omega
  have hB₁ : 3 ≤ B := by
    change (3 : ℕ) ^ 1 ≤ 3 ^ r
    exact Nat.pow_le_pow_right (by decide) hr.1
  have hB₂ : B ≤ 9 := by
    change (3 : ℕ) ^ r ≤ 3 ^ 2
    exact Nat.pow_le_pow_right (by decide) hr.2
  have hp : 8 ≤ p := by
    have hpow : (2 : ℕ) ^ 3 ≤ 2 ^ (3 * j) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_left 8 hm).trans (Nat.mul_le_mul_right m hpow)
  have hxform : x = B * p - 5 := by
    dsimp only [x, p]
    ring_nf
  have hxlo : 3 * p ≤ B * p := Nat.mul_le_mul_right p hB₁
  have hxhi : B * p ≤ 9 * p := Nat.mul_le_mul_right p hB₂
  have holdSize : 16 * p ≤ 2 ^ (11 * n) * m := calc
    _ = 2 ^ (3 * j + 4) * m := by dsimp only [p]; rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) hclock)
  have hdvd : 3 ∣ B * p := by
    have hpow : (3 : ℕ) ^ 1 ∣ 3 ^ r := Nat.pow_dvd_pow 3 hr.1
    exact (by simpa only [pow_one, B] using hpow : 3 ∣ B).trans (dvd_mul_right B p)
  refine ⟨x, 3 * j, by rw [hxform]; omega, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hdvd
    rintro ⟨z, hz⟩
    omega
  · rw [hxform]
    have hsmall : B * p - 5 < 16 * p - 17 := by omega
    exact hsmall.trans_le (Nat.sub_le_sub_right holdSize 17)
  · have hs : 3 ^ (2 * j) * (B * m) = 3 ^ (7 * n - 1) * m := by
      dsimp only [B]
      rw [← mul_assoc, ← pow_add, hgrade]
    dsimp only [x]
    rw [shortcut_signedFive_periods_of_positive hj (by positivity : 0 < B * m), hs]

private theorem signedSeventeen_shallowReplay {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let s := 3 ^ (7 * n - 1) * m
    3 ^ (7 * n) * m = 3 * s ∧ 9 ≤ s ∧
      shortcutStep^[11 * n] (2 ^ (11 * n) * m - 17) = 3 * s - 17 := by
  let s := 3 ^ (7 * n - 1) * m
  have hN : 3 ^ (7 * n) * m = 3 * s := by
    calc
      _ = 3 ^ ((7 * n - 1) + 1) * m := congrArg
        (fun e : ℕ => (3 : ℕ) ^ e * m) (by omega)
      _ = 3 * s := by dsimp only [s]; rw [pow_succ (3 : ℕ) (7 * n - 1)]; ring
  have hp : (3 : ℕ) ^ 2 ≤ 3 ^ (7 * n - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hs : 9 ≤ s := (Nat.mul_le_mul_left 9 hm).trans (Nat.mul_le_mul_right m hp)
  refine ⟨hN, hs, ?_⟩
  rw [← hN, pow_mul, pow_mul, show (2 : ℕ) ^ 11 = 2048 by decide,
    show (3 : ℕ) ^ 7 = 2187 by decide]
  exact shortcutIterate_minusSeventeenBlocks n m hm

/-- When the minus-seventeen exit begins with one halving, the comparison
has the form k and 9k minus one. The smaller ancestor supplies the bounded
member under the least-escape hypothesis. -/
theorem signedSeventeen_oneHalving_contrast {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgate : (3 ^ (7 * n) * m) % 4 = 3)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    ∃ k > 0, 3 ^ (7 * n) * m = 15 + 12 * k ∧
      HasBoundedOrbit k ∧ HasUnboundedOrbit (9 * k - 1) := by
  let s := 3 ^ (7 * n - 1) * m
  obtain ⟨hN, hs, hold⟩ := signedSeventeen_shallowReplay hn hm
  change 3 ^ (7 * n) * m = 3 * s at hN
  change 9 ≤ s at hs
  change shortcutStep^[11 * n] (2 ^ (11 * n) * m - 17) = 3 * s - 17 at hold
  have hmod : s % 4 = 1 := by rw [hN] at hgate; omega
  let k := (s - 5) / 4
  have hform : s = 5 + 4 * k := by dsimp only [k]; omega
  have hk : 0 < k := by omega
  have hExit : shortcutStep^[2] (3 * s - 17) = 9 * k - 1 := by
    have hb : 3 * s - 17 = 2 * (6 * k - 1) := by omega
    have hodd : Odd (6 * k - 1) := by rw [Nat.odd_iff]; omega
    rw [hb, show 2 = 1 + 1 by decide, iterate_add_apply,
      show shortcutStep^[1] (2 * (6 * k - 1)) = 6 * k - 1 by
        simpa only [pow_one] using shortcutFork_halvings 1 (6 * k - 1),
      iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    omega
  have hside : shortcutStep^[2] (s - 5) = k := by
    rw [show s - 5 = 2 ^ 2 * k by norm_num; omega]
    exact shortcutFork_halvings 2 k
  have hVisitOld : shortcutStep^[2 + 11 * n] (2 ^ (11 * n) * m - 17) = 9 * k - 1 := by
    rw [iterate_add_apply, hold, hExit]
  obtain ⟨x, t, hx, hunit, hlt, hVisit⟩ := signedSeventeen_smallerFiveCheckpoint hn hm
  have hVisitSide : shortcutStep^[2 + t] x = k := by
    rw [iterate_add_apply, hVisit]
    exact hside
  refine ⟨k, hk, by omega, ?_, ?_⟩
  · exact (hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
      (by simpa using hVisitSide)).1 (hmin x hx hlt hunit)
  · apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2
    intro h
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
        (by simpa using hVisitOld)).2 h)

/-- When the minus-seventeen exit begins with two halvings, the comparison
is an adjacent odd start and its successor. The even member is bounded
under the least-escape hypothesis. -/
theorem signedSeventeen_twoHalvings_contrast {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgate : (3 ^ (7 * n) * m) % 8 = 5)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    ∃ p, Odd p ∧ 3 ^ (7 * n) * m = 17 + 4 * p ∧
      HasBoundedOrbit (p + 1) ∧ HasUnboundedOrbit p := by
  let s := 3 ^ (7 * n - 1) * m
  obtain ⟨hN, hs, hold⟩ := signedSeventeen_shallowReplay hn hm
  change 3 ^ (7 * n) * m = 3 * s at hN
  change 9 ≤ s at hs
  change shortcutStep^[11 * n] (2 ^ (11 * n) * m - 17) = 3 * s - 17 at hold
  have hmod : s % 8 = 7 := by rw [hN] at hgate; omega
  let k := s / 8
  let p := 1 + 6 * k
  have hform : s = 7 + 8 * k := by dsimp only [k]; omega
  have hExit : shortcutStep^[2] (3 * s - 17) = p := by
    rw [show 3 * s - 17 = 2 ^ 2 * p by dsimp only [p]; norm_num; omega]
    exact shortcutFork_halvings 2 p
  have hside : shortcutStep^[2] (s - 5) = p + 1 := by
    rw [show s - 5 = 2 + 2 ^ 2 * (2 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide]
    dsimp only [p]
    omega
  have hVisitOld : shortcutStep^[2 + 11 * n] (2 ^ (11 * n) * m - 17) = p := by
    rw [iterate_add_apply, hold, hExit]
  obtain ⟨x, t, hx, hunit, hlt, hVisit⟩ := signedSeventeen_smallerFiveCheckpoint hn hm
  have hVisitSide : shortcutStep^[2 + t] x = p + 1 := by
    rw [iterate_add_apply, hVisit]
    exact hside
  refine ⟨p, Nat.odd_iff.mpr (by dsimp only [p]; omega), by dsimp only [p]; omega, ?_, ?_⟩
  · exact (hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
      (by simpa using hVisitSide)).1 (hmin x hx hlt hunit)
  · apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2
    intro h
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
        (by simpa using hVisitOld)).2 h)

/-- The first shallow comparison merges at one residue modulo sixty-four. -/
theorem signedSeventeen_oneHalving_affineHit (k : ℕ) :
    shortcutStep^[6] (25 + 64 * k) = shortcutStep^[6] (224 + 576 * k) := by
  rw [show 25 + 64 * k = 25 + 2 ^ 6 * k by norm_num,
    show 224 + 576 * k = 224 + 2 ^ 6 * (9 * k) by ring,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[6] 25 = 11 by decide, show shortcutStep^[6] 224 = 11 by decide,
    show shortcutSlope 6 25 = 27 by decide, show shortcutSlope 6 224 = 3 by decide]
  ring

/-- The adjacent comparison merges at one residue modulo thirty-two. -/
theorem signedSeventeen_twoHalvings_affineHit (k : ℕ) :
    shortcutStep^[5] (5 + 32 * k) = shortcutStep^[5] (6 + 32 * k) := by
  rw [show 5 + 32 * k = 5 + 2 ^ 5 * k by norm_num,
    show 6 + 32 * k = 6 + 2 ^ 5 * k by norm_num,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[5] 5 = 2 by decide, show shortcutStep^[5] 6 = 2 by decide,
    show shortcutSlope 5 5 = 9 by decide, show shortcutSlope 5 6 = 9 by decide]

theorem signedSeventeen_oneHalving_gate_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    (3 ^ (7 * n) * m) % 256 ≠ 59 := by
  intro hgate
  obtain ⟨r, _, hN, hb, hu⟩ := signedSeventeen_oneHalving_contrast hn hm
    (by omega) hun hmin
  let k := r / 64
  have hre : r = 25 + 64 * k := by dsimp only [k]; omega
  have hside : 9 * r - 1 = 224 + 576 * k := by omega
  have he : shortcutStep^[6] r = shortcutStep^[6] (9 * r - 1) := by
    rw [hside, hre]
    exact signedSeventeen_oneHalving_affineHit k
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hu
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint he).1 hb)

theorem signedSeventeen_twoHalvings_gate_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    (3 ^ (7 * n) * m) % 128 ≠ 37 := by
  intro hgate
  obtain ⟨p, _, hN, hb, hu⟩ := signedSeventeen_twoHalvings_contrast hn hm
    (by omega) hun hmin
  let k := p / 32
  have hpe : p = 5 + 32 * k := by dsimp only [k]; omega
  have hside : p + 1 = 6 + 32 * k := by omega
  have he : shortcutStep^[5] p = shortcutStep^[5] (p + 1) := by
    rw [hside, hpe]
    exact signedSeventeen_twoHalvings_affineHit k
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hu
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint he).2 hb)

#print axioms signedSeventeen_smallerFiveCheckpoint
#print axioms signedSeventeen_oneHalving_contrast
#print axioms signedSeventeen_twoHalvings_contrast
#print axioms signedSeventeen_oneHalving_affineHit
#print axioms signedSeventeen_twoHalvings_affineHit
#print axioms signedSeventeen_oneHalving_gate_excluded_of_leastUnboundedUnit
#print axioms signedSeventeen_twoHalvings_gate_excluded_of_leastUnboundedUnit

end CollatzConjecture
