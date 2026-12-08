import Collatz.Ledger.SignedFiveNumerical
import Collatz.Ledger.GapTwoOddShallow

/-! Smaller ordinary visitors and paired returns at exits of a complete signed minus-five replay. -/

namespace CollatzConjecture

open Function

private theorem threeHalving_adjacent {v : ℕ} (hv : v % 4 = 3) :
    shortcutStep^[2] (v - 1) = shortcutStep^[2] (3 * v - 1) := by
  let q := v / 4
  have h : v = 4 * q + 3 := by dsimp only [q]; omega
  rw [h, show 4 * q + 3 - 1 = 2 + 2 ^ 2 * q by norm_num; omega,
    show 3 * (4 * q + 3) - 1 = 8 + 2 ^ 2 * (3 * q) by norm_num; omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow]
  norm_num [show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide,
    show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide]

/-- The two donor checkpoints cover the two parities at the next odd-run exit. -/
theorem signedFive_threeHalving_checkpoints {N : ℕ} (hN : N % 16 = 13)
    (hdiv : 3 ∣ N) : ∃ s,
    shortcutStep^[s] (N - 5) = shortcutStep^[s] (N - 1) ∨
    shortcutStep^[s] (N - 5) = shortcutStep^[s] (N / 3 - 5) := by
  let w := (N + 3) / 16
  have hw : N + 3 = 16 * w := by dsimp only [w]; omega
  have hwpos : 0 < w := by omega
  obtain ⟨h, v, hv, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hwpos.ne'
  have hvpos : 0 < v := by have := hv.pos; omega
  have hform : N + 3 = 2 ^ (h + 4) * v := by
    rw [hw, hfac, pow_add]
    norm_num
    ring
  have hv3 : 3 ∣ v := by
    have hd : 3 ∣ 2 ^ (h + 4) * v := by rw [← hform]; omega
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_left fun hd2 =>
      (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd2)
  obtain ⟨b, hb⟩ := hv3
  have hbpos : 0 < b := by omega
  have h0 : N - 5 = 8 * (2 ^ (h + 1) * v - 1) := by
    rw [show (2 : ℕ) ^ (h + 4) * v = 8 * (2 ^ (h + 1) * v) by
      rw [show h + 4 = h + 1 + 3 by omega, pow_add]; ring] at hform
    omega
  have h1 : N - 1 = 4 * (2 ^ (h + 2) * v - 1) := by
    rw [show (2 : ℕ) ^ (h + 4) * v = 4 * (2 ^ (h + 2) * v) by
      rw [show h + 4 = h + 2 + 2 by omega, pow_add]; ring] at hform
    omega
  have h2 : N / 3 - 5 = 2 ^ (h + 4) * b - 6 := by
    rw [hb, show (2 : ℕ) ^ (h + 4) * (3 * b) = 3 * (2 ^ (h + 4) * b) by ring]
      at hform
    omega
  have hx : shortcutStep^[h + 4] (N - 5) = 3 ^ (h + 1) * v - 1 := by
    rw [h0, show h + 4 = (h + 1) + 3 by omega, iterate_add_apply,
      show (8 : ℕ) = 2 ^ 3 by decide, shortcutFork_halvings, adaptive_odd_shift _ _ hvpos]
  have hleft : shortcutStep^[h + 4] (N - 1) = 3 ^ (h + 2) * v - 1 := by
    rw [h1, show h + 4 = (h + 2) + 2 by omega, iterate_add_apply,
      show (4 : ℕ) = 2 ^ 2 by decide, shortcutFork_halvings, adaptive_odd_shift _ _ hvpos]
  have hblock : shortcutStep^[4] (N / 3 - 5) = 2 ^ h * v - 1 := by
    rw [h2, show 2 ^ (h + 4) * b - 6 = 10 + 2 ^ 4 * (2 ^ h * b - 1) by
      have hp : 0 < 2 ^ h * b := by positivity
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
      rw [show 2 ^ h * 16 * b = 16 * (2 ^ h * b) by ring]
      omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 10 = 2 by decide,
      show shortcutSlope 4 10 = 3 by decide, hb]
    have hp : 0 < 2 ^ h * b := by positivity
    rw [show 2 ^ h * (3 * b) = 3 * (2 ^ h * b) by ring]
    omega
  have hright : shortcutStep^[h + 4] (N / 3 - 5) = 3 ^ h * v - 1 := by
    rw [iterate_add_apply, hblock, adaptive_odd_shift _ _ hvpos]
  let z := 3 ^ h * v
  have hzodd : Odd z := (by decide : Odd (3 : ℕ)).pow.mul hv
  have hMid : 3 ^ (h + 1) * v = 3 * z := by dsimp only [z]; rw [pow_succ]; ring
  have hHigh : 3 ^ (h + 2) * v = 3 * (3 * z) := by
    rw [pow_succ, show 3 ^ (h + 1) * 3 * v = 3 * (3 ^ (h + 1) * v) by ring, hMid]
  refine ⟨2 + (h + 4), ?_⟩
  simp only [iterate_add_apply, hx, hleft, hright, hMid, hHigh]
  by_cases hz : z % 4 = 3
  · exact Or.inr (threeHalving_adjacent hz).symm
  · have h3z : (3 * z) % 4 = 3 := by
      rw [Nat.odd_iff] at hzodd
      omega
    exact Or.inl (threeHalving_adjacent h3z)

/-- A complete minus-five replay whose exit has exactly three halvings has a
smaller ordinary origin, also below an odd parent of the replay start. -/
theorem signedFive_threeHalving_smallerVisitor {i m : ℕ} (hi : 0 < i)
    (hgate : (3 ^ (2 * i) * m) % 16 = 13) :
    ∃ y s t, 0 < y ∧ 3 * y + 1 < 2 * (2 ^ (3 * i) * m - 5) ∧
      shortcutStep^[s] (2 ^ (3 * i) * m - 5) = shortcutStep^[t] y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let N := 3 ^ (2 * (j + 1)) * m
  let x := 2 ^ (3 * (j + 1)) * m - 5
  let A := 2 ^ (2 * j) * m
  let B := 2 ^ (3 * j) * m
  have hp8 (k : ℕ) : (3 : ℕ) ^ (2 * k) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    simp
  have hm8 : N % 8 = 5 := by change N % 16 = 13 at hgate; omega
  have hm5 : 5 ≤ m := by
    dsimp only [N] at hm8
    rw [Nat.mul_mod, hp8, one_mul, Nat.mod_mod] at hm8
    omega
  have hm : 0 < m := by omega
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hAB : A ≤ B := Nat.mul_le_mul_right m
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hB5 : 5 ≤ B := by
    dsimp only [B]
    calc
      5 ≤ m := hm5
      _ ≤ 2 ^ (3 * j) * m := by
        have hp : 0 < (2 : ℕ) ^ (3 * j) := by positivity
        exact by simpa using Nat.mul_le_mul_right m hp
  have hxf : x = 8 * B - 5 := by
    dsimp only [x, B]
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, pow_add]
    ring_nf
  have hNd : N = 3 * (3 ^ (2 * j + 1) * m) := by
    dsimp only [N]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, pow_succ]
    ring
  have hdiv : 3 ∣ N := ⟨_, hNd⟩
  have hx : shortcutStep^[3 * (j + 1)] x = N - 5 :=
    shortcut_signedFive_periods_of_positive (by omega) hm
  obtain ⟨s, h | h⟩ := signedFive_threeHalving_checkpoints hgate hdiv
  · let y := 4 * A - 1
    have hy : shortcutStep^[2 * (j + 1)] y = N - 1 := by
      have hf : y = 2 ^ (2 * (j + 1)) * m - 1 := by
        dsimp only [y, A]
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
        ring_nf
      rw [hf, adaptive_odd_shift _ _ hm]
    refine ⟨y, s + 3 * (j + 1), s + 2 * (j + 1), by dsimp only [y]; omega, ?_, ?_⟩
    · change 3 * y + 1 < 2 * x
      rw [hxf]
      dsimp only [y]
      omega
    · rw [iterate_add_apply, iterate_add_apply, hx, hy]
      exact h
  · let y := 4 * B - 7
    have hpair : shortcutStep^[2] y = 3 * B - 5 := by
      rw [show y = 1 + 2 ^ 2 * (B - 2) by dsimp only [y]; norm_num; omega,
        shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
        show shortcutSlope 2 1 = 3 by decide]
      omega
    have hy : shortcutStep^[3 * j + 2] y = N / 3 - 5 := by
      rw [iterate_add_apply, hpair,
        show 3 * B - 5 = 2 ^ (3 * j) * (3 * m) - 5 by dsimp only [B]; ring,
        shortcut_signedFive_periods j (3 * m) (by omega),
        show 3 ^ (2 * j) * (3 * m) = 3 ^ (2 * j + 1) * m by rw [pow_succ]; ring,
        hNd]
      omega
    refine ⟨y, s + 3 * (j + 1), s + (3 * j + 2), by dsimp only [y]; omega, ?_, ?_⟩
    · change 3 * y + 1 < 2 * x
      rw [hxf]
      dsimp only [y]
      omega
    · rw [iterate_add_apply, iterate_add_apply, hx, hy]
      exact h

private theorem shortExit_neighbor_merger {b : ℕ} (hb : 0 < b) :
    ∃ s, shortcutStep^[s] (3 * b - 1) = shortcutStep^[s] (b - 1) ∨
      shortcutStep^[s] (3 * b - 1) = shortcutStep^[s] (9 * b - 1) := by
  obtain ⟨h, v, hv, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  let w := 3 ^ h * v
  have hw : Odd w := ((by decide : Odd (3 : ℕ)).pow).mul hv
  have hlo : shortcutStep^[h] (b - 1) = w - 1 := by
    rw [hfac, adaptive_odd_shift _ _ hv.pos]
  have hmid : shortcutStep^[h] (3 * b - 1) = 3 * w - 1 := by
    rw [hfac, show 3 * (2 ^ h * v) = 2 ^ h * (3 * v) by ring,
      adaptive_odd_shift _ _ (by have := hv.pos; positivity)]
    dsimp only [w]
    rw [show 3 ^ h * (3 * v) = 3 * (3 ^ h * v) by ring]
  have hhi : shortcutStep^[h] (9 * b - 1) = 9 * w - 1 := by
    rw [hfac, show 9 * (2 ^ h * v) = 2 ^ h * (9 * v) by ring,
      adaptive_odd_shift _ _ (by have := hv.pos; positivity)]
    dsimp only [w]
    rw [show 3 ^ h * (9 * v) = 9 * (3 ^ h * v) by ring]
  refine ⟨2 + h, ?_⟩
  simp only [iterate_add_apply, hlo, hmid, hhi]
  by_cases h4 : w % 4 = 3
  · exact Or.inl (threeHalving_adjacent h4).symm
  · have h3 : (3 * w) % 4 = 3 := by
      rw [Nat.odd_iff] at hw
      omega
    exact Or.inr (by simpa only [← Nat.mul_assoc, show 3 * 3 = 9 by decide]
      using threeHalving_adjacent h3)

/-- After one halving and one odd shortcut, both followed by the nonmerging
gap-two phase, two or more upper halvings allow a smaller ordinary visitor. -/
theorem signedFive_oneOddResidual_upperAtLeastTwo_checkpoints {N : ℕ}
    (hN : N % 64 = 39) (hdiv : 3 ∣ N) :
    ∃ s, shortcutStep^[s] (N - 5) = shortcutStep^[s] (N - 1) ∨
      shortcutStep^[s] (N - 5) = shortcutStep^[s] (N / 3 - 7) := by
  have h3 := Nat.mod_eq_zero_of_dvd hdiv
  by_cases h₂ : N % 128 = 39
  · let k := N / 384
    have hf : N = 39 + 384 * k := by dsimp only [k]; omega
    have hlo : shortcutStep^[7] (N - 5) = 8 + 81 * k := by
      rw [hf, show 39 + 384 * k - 5 = 34 + 2 ^ 7 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[7] 34 = 8 by decide,
        show shortcutSlope 7 34 = 27 by decide]
      ring
    have hhigh : shortcutStep^[7] (N - 1) = 26 + 243 * k := by
      rw [hf, show 39 + 384 * k - 1 = 38 + 2 ^ 7 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[7] 38 = 26 by decide,
        show shortcutSlope 7 38 = 81 by decide]
      ring
    have hlow : shortcutStep^[7] (N / 3 - 7) = 2 + 27 * k := by
      rw [hf, show (39 + 384 * k) / 3 - 7 = 6 + 2 ^ 7 * k by omega,
        shortcutIterate_add_pow, show shortcutStep^[7] 6 = 2 by decide,
        show shortcutSlope 7 6 = 27 by decide]
    obtain ⟨s, hs⟩ := shortExit_neighbor_merger (b := 3 + 27 * k) (by omega)
    rw [show 3 * (3 + 27 * k) - 1 = 8 + 81 * k by omega,
      show 3 + 27 * k - 1 = 2 + 27 * k by omega,
      show 9 * (3 + 27 * k) - 1 = 26 + 243 * k by omega] at hs
    refine ⟨s + 7, ?_⟩
    simp only [iterate_add_apply, hlo, hhigh, hlow]
    exact hs.elim Or.inr Or.inl
  by_cases h₃ : N % 256 = 103
  · let k := N / 768
    have hf : N = 615 + 768 * k := by dsimp only [k]; omega
    have hlo : shortcutStep^[8] (N - 5) = 65 + 81 * k := by
      rw [hf, show 615 + 768 * k - 5 = 610 + 2 ^ 8 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[8] 610 = 65 by decide,
        show shortcutSlope 8 610 = 27 by decide]
      ring
    have hhi : shortcutStep^[8] (N - 1) = 65 + 81 * k := by
      rw [hf, show 615 + 768 * k - 1 = 614 + 2 ^ 8 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[8] 614 = 65 by decide,
        show shortcutSlope 8 614 = 27 by decide]
      ring
    exact ⟨8, Or.inl (hlo.trans hhi.symm)⟩
  have h₄ : N % 256 = 231 := by omega
  let k := N / 768
  have hf : N = 231 + 768 * k := by dsimp only [k]; omega
  have hlo : shortcutStep^[8] (N - 5) = 8 + 27 * k := by
    rw [hf, show 231 + 768 * k - 5 = 226 + 2 ^ 8 * (3 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 226 = 8 by decide,
      show shortcutSlope 8 226 = 9 by decide]
    ring
  have hhi : shortcutStep^[8] (N / 3 - 7) = 8 + 27 * k := by
    rw [hf, show (231 + 768 * k) / 3 - 7 = 70 + 2 ^ 8 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 70 = 8 by decide,
      show shortcutSlope 8 70 = 27 by decide]
  exact ⟨8, Or.inr (hlo.trans hhi.symm)⟩

/-- For every replay depth, this exit family has an ordinary visitor below
the replay start and below any odd parent of that start. -/
theorem signedFive_oneOddResidual_upperAtLeastTwo_smallerVisitor {q t : ℕ} (hq : 0 < q)
    (hgate : (3 ^ (2 * q) * t) % 64 = 39) :
    ∃ y s u, 0 < y ∧ 3 * y + 1 < 2 * (2 ^ (3 * q) * t - 5) ∧
      shortcutStep^[s] (2 ^ (3 * q) * t - 5) = shortcutStep^[u] y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let N := 3 ^ (2 * (j + 1)) * t
  let x := 2 ^ (3 * (j + 1)) * t - 5
  let A := 2 ^ (2 * j) * t
  let B := 2 ^ (3 * j) * t
  have hpow (a : ℕ) : (3 : ℕ) ^ (2 * a) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    simp
  have ht8 : N % 8 = 7 := by change N % 64 = 39 at hgate; omega
  have ht7 : 7 ≤ t := by
    dsimp only [N] at ht8
    rw [Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at ht8
    omega
  have ht : 0 < t := by omega
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 7 ≤ B := by
    dsimp only [B]
    have hpos : 0 < (2 : ℕ) ^ (3 * j) := by positivity
    exact ht7.trans (by simpa using Nat.mul_le_mul_right t hpos)
  have hAB : A ≤ B := Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hxf : x = 8 * B - 5 := by
    dsimp only [x, B]
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, pow_add]
    ring_nf
  have hNd : N = 3 * (3 ^ (2 * j + 1) * t) := by
    dsimp only [N]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, pow_succ]
    ring
  have hx : shortcutStep^[3 * (j + 1)] x = N - 5 :=
    shortcut_signedFive_periods_of_positive (by omega) ht
  obtain ⟨s, hs | hs⟩ :=
    signedFive_oneOddResidual_upperAtLeastTwo_checkpoints hgate (show 3 ∣ N from ⟨_, hNd⟩)
  · let y := 4 * A - 1
    have hy : shortcutStep^[2 * (j + 1)] y = N - 1 := by
      have hf : y = 2 ^ (2 * (j + 1)) * t - 1 := by
        dsimp only [y, A]
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
        ring_nf
      rw [hf, adaptive_odd_shift _ _ ht]
    refine ⟨y, s + 3 * (j + 1), s + 2 * (j + 1), by dsimp only [y]; omega, ?_, ?_⟩
    · change 3 * y + 1 < 2 * x
      rw [hxf]
      dsimp only [y]
      omega
    · rw [iterate_add_apply, iterate_add_apply, hx, hy]
      exact hs
  · let y := 2 * B - 5
    let v := 3 ^ (2 * j) * t
    have hv : 3 ≤ v := by
      dsimp only [v]
      have hpos : 0 < (3 : ℕ) ^ (2 * j) := by positivity
      have hlower : t ≤ 3 ^ (2 * j) * t := by simpa using Nat.mul_le_mul_right t hpos
      omega
    have hpre : shortcutStep^[3 * j] y = 2 * v - 5 := by
      rw [show y = 2 ^ (3 * j) * (2 * t) - 5 by dsimp only [y, B]; ring_nf,
        shortcut_signedFive_periods j (2 * t) (by omega)]
      dsimp only [v]
      ring_nf
    have hy : shortcutStep^[1 + 3 * j] y = N / 3 - 7 := by
      rw [iterate_add_apply, hpre, show 2 * v - 5 = 1 + 2 ^ 1 * (v - 3) by omega,
        shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide, hNd,
        show 3 ^ (2 * j + 1) * t = 3 * v by dsimp only [v]; rw [pow_succ]; ring]
      omega
    refine ⟨y, s + 3 * (j + 1), s + (1 + 3 * j), by dsimp only [y]; omega, ?_, ?_⟩
    · change 3 * y + 1 < 2 * x
      rw [hxf]
      dsimp only [y]
      omega
    · rw [iterate_add_apply, iterate_add_apply, hx, hy]
      exact hs

private theorem shortExit_twoOddFromTwelve {v : ℕ} (hv : 0 < v) :
    shortcutStep^[2] (12 * v - 5) = 27 * v - 10 := by
  rw [show 12 * v - 5 = 7 + 2 ^ 2 * (3 * v - 3) by omega,
    shortcutIterate_add_pow, show shortcutStep^[2] 7 = 17 by decide,
    show shortcutSlope 2 7 = 9 by decide]
  omega

private theorem shortExit_twelve_bound {B : ℕ} (hB : 0 < B) :
    3 * (12 * B - 5) + 1 < 2 * (64 * B - 5) := by omega

private theorem shortExit_half_bound {A B : ℕ} (hA : 2 ≤ A) (hB : 17 ≤ B)
    (hle : 2 * A ≤ B) : 3 * (A - 1) + 1 < 2 * (B - 5) := by omega

private theorem shortExit_twoOdd_checkpoints {N : ℕ} (hdiv : 3 ∣ N)
    (hgate : N % 1024 = 305 ∨ N % 256 = 177) :
    ∃ s, shortcutStep^[s] (N - 5) = shortcutStep^[s] (N / 3 - 10) ∨
      shortcutStep^[s] (N - 5) = shortcutStep^[s] (81 * N - 1) := by
  have hN3 := Nat.mod_eq_zero_of_dvd hdiv
  rcases hgate with hm | hm
  · let k := N / 3072
    have hf : N = 1329 + 3072 * k := by dsimp only [k]; omega
    have hL : shortcutStep^[10] (N - 5) = 35 + 81 * k := by
      rw [hf, show 1329 + 3072 * k - 5 = 1324 + 2 ^ 10 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[10] 1324 = 35 by decide,
        show shortcutSlope 10 1324 = 27 by decide]
      ring
    have hR : shortcutStep^[10] (N / 3 - 10) = 35 + 81 * k := by
      rw [hf, show (1329 + 3072 * k) / 3 - 10 = 433 + 2 ^ 10 * k by omega,
        shortcutIterate_add_pow, show shortcutStep^[10] 433 = 35 by decide,
        show shortcutSlope 10 433 = 81 by decide]
    exact ⟨10, Or.inl (hL.trans hR.symm)⟩
  · let k := N / 768
    have hf : N = 177 + 768 * k := by dsimp only [k]; omega
    have hL : shortcutStep^[8] (N - 5) = 56 + 243 * k := by
      rw [hf, show 177 + 768 * k - 5 = 172 + 2 ^ 8 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[8] 172 = 56 by decide,
        show shortcutSlope 8 172 = 81 by decide]
      ring
    have hR : shortcutStep^[8] (81 * N - 1) = 56 + 243 * k := by
      rw [hf, show 81 * (177 + 768 * k) - 1 = 2 ^ 8 * (56 + 243 * k) by omega,
        shortcutFork_halvings]
    exact ⟨8, Or.inr (hL.trans hR.symm)⟩

set_option maxHeartbeats 600000 in
private theorem shortExit_twoOdd_liftVisitors {q t s : ℕ} (hq : 5 ≤ q) (ht : 0 < t)
    (hs : let N := 3 ^ (2 * q) * t
      shortcutStep^[s] (N - 5) = shortcutStep^[s] (N / 3 - 10) ∨
      shortcutStep^[s] (N - 5) = shortcutStep^[s] (81 * N - 1)) :
    ∃ y s u, 0 < y ∧ 3 * y + 1 < 2 * (2 ^ (3 * q) * t - 5) ∧
      shortcutStep^[s] (2 ^ (3 * q) * t - 5) = shortcutStep^[u] y := by
  let N := 3 ^ (2 * q) * t
  let x := 2 ^ (3 * q) * t - 5
  have hx : shortcutStep^[3 * q] x = N - 5 :=
    shortcut_signedFive_periods_of_positive (by omega) ht
  change shortcutStep^[s] (N - 5) = shortcutStep^[s] (N / 3 - 10) ∨
    shortcutStep^[s] (N - 5) = shortcutStep^[s] (81 * N - 1) at hs
  rcases hs with hs | hs
  · let j := q - 2
    have hj : q = j + 2 := by dsimp only [j]; omega
    let B := 2 ^ (3 * j) * t
    let v := 3 ^ (2 * j) * t
    let y := 12 * B - 5
    have hB : 0 < B := by dsimp only [B]; positivity
    have hv : 0 < v := by dsimp only [v]; positivity
    have hxf : x = 64 * B - 5 := by
      dsimp only [x, B]
      rw [hj, show 3 * (j + 2) = 3 * j + 6 by omega, pow_add]
      ring_nf
    have hvN : N = 81 * v := by
      dsimp only [N, v]
      rw [hj, show 2 * (j + 2) = 2 * j + 4 by omega, pow_add]
      ring
    have hpre : shortcutStep^[3 * j] y = 12 * v - 5 := by
      rw [show y = 2 ^ (3 * j) * (12 * t) - 5 by dsimp only [y, B]; ring_nf,
        shortcut_signedFive_periods j (12 * t) (by omega)]
      dsimp only [v]
      ring_nf
    have hdivside : N / 3 - 10 = 27 * v - 10 := by
      rw [hvN, show 81 * v = 3 * (27 * v) by ring, Nat.mul_div_cancel_left _ (by decide)]
    have hy : shortcutStep^[2 + 3 * j] y = N / 3 - 10 := by
      calc
        shortcutStep^[2 + 3 * j] y = shortcutStep^[2] (12 * v - 5) := by
          rw [iterate_add_apply, hpre]
        _ = 27 * v - 10 := shortExit_twoOddFromTwelve hv
        _ = N / 3 - 10 := hdivside.symm
    refine ⟨y, s + 3 * q, s + (2 + 3 * j), by dsimp only [y]; omega, ?_, ?_⟩
    · change 3 * y + 1 < 2 * x
      rw [hxf]
      exact shortExit_twelve_bound hB
    · rw [iterate_add_apply, iterate_add_apply, hx, hy]
      exact hs
  · let A := 2 ^ (2 * q + 4) * t
    let y := A - 1
    have hA : 2 ≤ A := by
      dsimp only [A]
      have hpos : (2 : ℕ) ≤ 2 ^ (2 * q + 4) := by
        simpa using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide)
          (show 1 ≤ 2 * q + 4 by omega)
      have hmul : 2 * 1 ≤ 2 ^ (2 * q + 4) * t := Nat.mul_le_mul hpos ht
      simpa using hmul
    have hcomp : 2 * A ≤ 2 ^ (3 * q) * t := by
      dsimp only [A]
      rw [show 2 * (2 ^ (2 * q + 4) * t) = 2 ^ (2 * q + 5) * t by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) (by omega))
    have hxbound : 17 ≤ 2 ^ (3 * q) * t := by
      have hpow : (2 : ℕ) ^ 5 ≤ 2 ^ (3 * q) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul hpow (show 1 ≤ t by omega)
      exact (by decide : 17 ≤ 2 ^ 5 * 1).trans hmul
    have hy₀ : shortcutStep^[2 * q + 4] y = 81 * N - 1 := by
      dsimp only [y, A]
      rw [adaptive_odd_shift _ _ ht]
      dsimp only [N]
      rw [pow_add]
      ring_nf
    refine ⟨y, s + 3 * q, s + (2 * q + 4), by dsimp only [y]; omega, ?_, ?_⟩
    · exact shortExit_half_bound hA hxbound hcomp
    · rw [iterate_add_apply, iterate_add_apply, hx, hy₀]
      exact hs

private theorem shortExit_three_dvd {q t : ℕ} (hq : 0 < q) : 3 ∣ 3 ^ (2 * q) * t := by
  rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ', mul_assoc]
  exact dvd_mul_right 3 _

/-- In the two-halving, two-odd residual, an upper run of length one or at
least four has an ordinary visitor below the replay start at all deep replays. -/
theorem signedFive_twoOddResidual_upperHalving_smallerVisitor {q t : ℕ} (hq : 5 ≤ q)
    (hgate : (3 ^ (2 * q) * t) % 1024 = 305 ∨ (3 ^ (2 * q) * t) % 256 = 177) :
    ∃ y s u, 0 < y ∧ 3 * y + 1 < 2 * (2 ^ (3 * q) * t - 5) ∧
      shortcutStep^[s] (2 ^ (3 * q) * t - 5) = shortcutStep^[u] y := by
  have ht : 0 < t := by
    by_contra! h
    have hzero : t = 0 := by omega
    simp [hzero] at hgate
  obtain ⟨s, hs⟩ := shortExit_twoOdd_checkpoints (shortExit_three_dvd (by omega)) hgate
  exact shortExit_twoOdd_liftVisitors hq ht hs

private theorem shortExit_followingOddRun_neighbor {j v : ℕ} (hv : 0 < v)
    (hphase : (3 ^ j * v) % 4 = 3) :
    shortcutStep^[2 + j] (2 ^ j * v - 1) =
      shortcutStep^[2 + j] (3 * (2 ^ j * v) - 1) := by
  rw [iterate_add_apply, iterate_add_apply, adaptive_odd_shift _ _ hv,
    show 3 * (2 ^ j * v) = 2 ^ j * (3 * v) by ring,
    adaptive_odd_shift _ _ (by omega : 0 < 3 * v),
    show 3 ^ j * (3 * v) = 3 * (3 ^ j * v) by ring]
  exact threeHalving_adjacent hphase

private theorem shortExit_twoOdd_followingRun_upper {N j v : ℕ} (hdiv : 3 ∣ N)
    (hv : 0 < v) (hphase : (3 ^ j * v) % 4 = 3) (hN : N % 128 = 113)
    (hfac : 81 * N + 63 = 128 * (2 ^ j * v)) :
    shortcutStep^[2 + j + 7] (N - 5) = shortcutStep^[2 + j + 7] (81 * N - 1) := by
  let k := N / 384
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hf : N = 369 + 384 * k := by dsimp only [k]; omega
  have hB : 2 ^ j * v = 234 + 243 * k := by omega
  have hL : shortcutStep^[7] (N - 5) = 2 ^ j * v - 1 := by
    rw [hf, hB, show 369 + 384 * k - 5 = 364 + 2 ^ 7 * (3 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 364 = 233 by decide,
      show shortcutSlope 7 364 = 81 by decide]
    omega
  have hR : shortcutStep^[7] (81 * N - 1) = 3 * (2 ^ j * v) - 1 := by
    rw [hf, hB, show 81 * (369 + 384 * k) - 1 = 29888 + 2 ^ 7 * (243 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 29888 = 701 by decide,
      show shortcutSlope 7 29888 = 3 by decide]
    omega
  simpa only [iterate_add_apply, hL, hR] using shortExit_followingOddRun_neighbor hv hphase

private theorem shortExit_twoOdd_followingRun_lower {N j v : ℕ} (hdiv : 3 ∣ N)
    (hv : 0 < v) (hphase : (3 ^ j * v) % 4 = 3) (hN : N % 512 = 49)
    (hfac : 81 * N + 639 = 1536 * (2 ^ j * v)) :
    shortcutStep^[2 + j + 9] (N - 5) = shortcutStep^[2 + j + 9] (N / 3 - 10) := by
  let k := N / 1536
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hf : N = 561 + 1536 * k := by dsimp only [k]; omega
  have hB : 2 ^ j * v = 30 + 81 * k := by omega
  have hL : shortcutStep^[9] (N - 5) = 3 * (2 ^ j * v) - 1 := by
    rw [hf, hB, show 561 + 1536 * k - 5 = 556 + 2 ^ 9 * (3 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[9] 556 = 89 by decide,
      show shortcutSlope 9 556 = 81 by decide]
    omega
  have hR : shortcutStep^[9] (N / 3 - 10) = 2 ^ j * v - 1 := by
    rw [hf, hB, show (561 + 1536 * k) / 3 - 10 = 177 + 2 ^ 9 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[9] 177 = 29 by decide,
      show shortcutSlope 9 177 = 81 by decide]
    omega
  simpa only [iterate_add_apply, hL, hR] using (shortExit_followingOddRun_neighbor hv hphase).symm

private theorem shortExit_twoOdd_followingRun_nextLower {N j v : ℕ} (hdiv : 3 ∣ N)
    (hv : 0 < v) (hphase : (3 ^ j * v) % 4 = 3) (hN : N % 2048 = 817)
    (hfac : 81 * N + 1407 = 2048 * (2 ^ j * v)) :
    shortcutStep^[2 + j + 11] (N - 5) = shortcutStep^[2 + j + 11] (N / 3 - 5) := by
  let k := N / 6144
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hf : N = 2865 + 6144 * k := by dsimp only [k]; omega
  have hB : 2 ^ j * v = 114 + 243 * k := by omega
  have hL : shortcutStep^[11] (N - 5) = 3 * (2 ^ j * v) - 1 := by
    rw [hf, hB, show 2865 + 6144 * k - 5 = 2860 + 2 ^ 11 * (3 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[11] 2860 = 341 by decide,
      show shortcutSlope 11 2860 = 243 by decide]
    omega
  have hR : shortcutStep^[11] (N / 3 - 5) = 2 ^ j * v - 1 := by
    rw [hf, hB, show (2865 + 6144 * k) / 3 - 5 = 950 + 2 ^ 11 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[11] 950 = 113 by decide,
      show shortcutSlope 11 950 = 243 by decide]
    omega
  simpa only [iterate_add_apply, hL, hR] using (shortExit_followingOddRun_neighbor hv hphase).symm

/-- At the two-odd exit, the phase of the next odd run selects additional
smaller ordinary visitors when the upper arm takes zero, two, or three halvings. -/
theorem signedFive_twoOddResidual_followingRun_smallerVisitor {q t j v : ℕ} (hq : 5 ≤ q)
    (ht : 0 < t) (hphase : (3 ^ j * v) % 4 = 3)
    (hgate : let N := 3 ^ (2 * q) * t
      (N % 128 = 113 ∧ 81 * N + 63 = 128 * (2 ^ j * v)) ∨
      (N % 512 = 49 ∧ 81 * N + 639 = 1536 * (2 ^ j * v)) ∨
      (N % 2048 = 817 ∧ 81 * N + 1407 = 2048 * (2 ^ j * v))) :
    ∃ y s u, 0 < y ∧ 3 * y + 1 < 2 * (2 ^ (3 * q) * t - 5) ∧
      shortcutStep^[s] (2 ^ (3 * q) * t - 5) = shortcutStep^[u] y := by
  let N := 3 ^ (2 * q) * t
  have hdiv : 3 ∣ N := shortExit_three_dvd (by omega)
  have hv : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at hphase
  change (N % 128 = 113 ∧ 81 * N + 63 = 128 * (2 ^ j * v)) ∨
    (N % 512 = 49 ∧ 81 * N + 639 = 1536 * (2 ^ j * v)) ∨
    (N % 2048 = 817 ∧ 81 * N + 1407 = 2048 * (2 ^ j * v)) at hgate
  rcases hgate with ⟨hn, hf⟩ | ⟨hn, hf⟩ | ⟨hn, hf⟩
  · exact shortExit_twoOdd_liftVisitors hq ht
      (Or.inr (shortExit_twoOdd_followingRun_upper hdiv hv hphase hn hf))
  · exact shortExit_twoOdd_liftVisitors hq ht
      (Or.inl (shortExit_twoOdd_followingRun_lower hdiv hv hphase hn hf))
  · let i := q - 1
    have hi : q = i + 1 := by dsimp only [i]; omega
    let B := 2 ^ (3 * i) * t
    let y := 3 * B - 5
    have hB : 2 ≤ B := by
      have hp : (2 : ℕ) ^ 1 ≤ 2 ^ (3 * i) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [B] using Nat.mul_le_mul hp (show 1 ≤ t by omega)
    have hsize : 2 ^ (3 * q) * t = 8 * B := by
      dsimp only [B]
      rw [hi, show 3 * (i + 1) = 3 * i + 3 by omega, pow_add]
      ring
    have hN : N / 3 = 3 ^ (2 * i) * (3 * t) := by
      dsimp only [N]
      rw [hi, show 2 * (i + 1) = 2 * i + 2 by omega, pow_add,
        show 3 ^ (2 * i) * 3 ^ 2 * t = 3 * (3 ^ (2 * i) * (3 * t)) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hy : shortcutStep^[3 * i] y = N / 3 - 5 := by
      rw [show y = 2 ^ (3 * i) * (3 * t) - 5 by dsimp only [y, B]; ring_nf,
        shortcut_signedFive_periods_of_positive (by omega) (by omega), hN]
    have hx : shortcutStep^[3 * q] (2 ^ (3 * q) * t - 5) = N - 5 :=
      shortcut_signedFive_periods_of_positive (by omega) ht
    refine ⟨y, (2 + j + 11) + 3 * q, (2 + j + 11) + 3 * i,
      by dsimp only [y]; omega, ?_, ?_⟩
    · rw [hsize]
      dsimp only [y]
      omega
    · simpa only [iterate_add_apply, hx, hy] using
        shortExit_twoOdd_followingRun_nextLower hdiv hv hphase hn hf

private theorem shortExit_twoOdd_doubledLift {N : ℕ} (hN : N % 64 = 49) :
    shortcutStep^[6] (N - 5) = shortcutStep^[6] (3 * N - 7) := by
  let k := N / 64
  have hf : N = 49 + 64 * k := by dsimp only [k]; omega
  have hL : shortcutStep^[6] (N - 5) = 20 + 27 * k := by
    rw [hf, show 49 + 64 * k - 5 = 44 + 2 ^ 6 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[6] 44 = 20 by decide,
      show shortcutSlope 6 44 = 27 by decide]
  have hR : shortcutStep^[6] (3 * N - 7) = 20 + 27 * k := by
    rw [hf, show 3 * (49 + 64 * k) - 7 = 140 + 2 ^ 6 * (3 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[6] 140 = 20 by decide,
      show shortcutSlope 6 140 = 9 by decide]
    ring
  exact hL.trans hR.symm

private theorem shortExit_doubledLift_visitor {m : ℕ} (hm : m % 729 = 43) :
    ∃ y, 0 < y ∧ y < m ∧ shortcutStep^[8] y = 2 * m + 5 := by
  let k := m / 729
  have hf : m = 43 + 729 * k := by dsimp only [k]; omega
  refine ⟨31 + 512 * k, by omega, by omega, ?_⟩
  rw [hf, show 31 + 512 * k = 31 + 2 ^ 8 * (2 * k) by omega,
    shortcutIterate_add_pow, show shortcutStep^[8] 31 = 91 by decide,
    show shortcutSlope 8 31 = 729 by decide]
  ring

/-- A ternary condition at the original start supplies a smaller visitor for
the entire nonmerging two-halving, two-odd phase, before the upper halving run. -/
theorem signedFive_twoOddResidual_ternary_smallerVisitor {q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hgate : (3 ^ (2 * q) * t) % 64 = 49) (hm : (2 ^ (3 * q) * t - 5) % 729 = 43) :
    ∃ y s u, 0 < y ∧ y < 2 ^ (3 * q) * t - 5 ∧
      shortcutStep^[s] (2 ^ (3 * q) * t - 5) = shortcutStep^[u] y := by
  let B := 2 ^ (3 * q) * t
  let m := B - 5
  let N := 3 ^ (2 * q) * t
  have hp : 8 ≤ 2 ^ (3 * q) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ 3 * q)
  have hB : 8 ≤ B := by simpa [B] using Nat.mul_le_mul hp (show 1 ≤ t by omega)
  obtain ⟨y, hy, hylt, hyvisit⟩ := shortExit_doubledLift_visitor hm
  have hx : shortcutStep^[3 * q] m = N - 5 :=
    shortcut_signedFive_periods_of_positive hq ht
  have hside : 2 * m + 5 = 2 ^ (3 * q) * (2 * t) - 5 := by
    rw [show 2 ^ (3 * q) * (2 * t) = 2 * B by dsimp only [B]; ring]
    dsimp only [m]
    omega
  have hstep : shortcutStep (2 * N - 5) = 3 * N - 7 := by
    have hn : N % 64 = 49 := hgate
    have hodd : ¬ Even (2 * N - 5) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    split
    · contradiction
    · omega
  have hsideHit : shortcutStep^[1 + 3 * q] (2 * m + 5) = 3 * N - 7 := by
    rw [hside, iterate_add_apply, shortcut_signedFive_periods_of_positive hq (by omega)]
    rw [show 3 ^ (2 * q) * (2 * t) = 2 * N by dsimp only [N]; ring]
    simpa only [iterate_one] using hstep
  have hyHit : shortcutStep^[(1 + 3 * q) + 8] y = 3 * N - 7 := by
    rw [iterate_add_apply, hyvisit]
    exact hsideHit
  refine ⟨y, 6 + 3 * q, 6 + ((1 + 3 * q) + 8), hy, hylt, ?_⟩
  change shortcutStep^[6 + 3 * q] m = shortcutStep^[6 + ((1 + 3 * q) + 8)] y
  calc
    shortcutStep^[6 + 3 * q] m = shortcutStep^[6] (N - 5) := by rw [iterate_add_apply, hx]
    _ = shortcutStep^[6] (3 * N - 7) := shortExit_twoOdd_doubledLift hgate
    _ = shortcutStep^[6 + ((1 + 3 * q) + 8)] y := by rw [iterate_add_apply, hyHit]

private theorem shortExit_minusSeven_round {b : ℕ} (hb : 0 < b) :
    shortcutStep^[3] (8 * b - 7) = 9 * b - 7 := by
  rw [show 8 * b - 7 = 1 + 2 ^ 3 * (b - 1) by omega,
    shortcutIterate_add_pow, show shortcutStep^[3] 1 = 2 by decide,
    show shortcutSlope 3 1 = 9 by decide]
  omega

private theorem shortExit_minusSeven_periods (p b : ℕ) (hb : 0 < b) :
    shortcutStep^[3 * p] (2 ^ (3 * p) * b - 7) = 3 ^ (2 * p) * b - 7 := by
  induction p generalizing b with
  | zero => simp
  | succ p ih =>
    rw [show 3 * (p + 1) = 3 * p + 3 by omega,
      show 2 ^ (3 * p + 3) * b = 8 * (2 ^ (3 * p) * b) by rw [pow_add]; ring,
      iterate_add_apply, shortExit_minusSeven_round (by positivity),
      show 9 * (2 ^ (3 * p) * b) = 2 ^ (3 * p) * (9 * b) by ring,
      ih (9 * b) (by positivity), show 2 * (p + 1) = 2 * p + 2 by omega, pow_add]
    ring

private theorem shortExit_minusFive_paired_prefix {b : ℕ} (hb : 0 < b) :
    shortcutStep^[13] (8192 * b - 28) = 2187 * b - 5 ∧
      shortcutStep^[13] (9 * (8192 * b - 28) + 2) = 2187 * b - 7 := by
  constructor
  · rw [show 8192 * b - 28 = 8164 + 2 ^ 13 * (b - 1) by omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 8164 = 2182 by decide,
      show shortcutSlope 13 8164 = 2187 by decide]
    omega
  · rw [show 9 * (8192 * b - 28) + 2 = 73478 + 2 ^ 13 * (9 * (b - 1)) by omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 73478 = 2180 by decide,
      show shortcutSlope 13 73478 = 243 by decide]
    omega

private theorem shortExit_minusFive_pairedSource (p s : ℕ) (hs : 0 < s) :
    let N := 3 ^ (8 + 2 * p) * s
    let w := 2 ^ (13 + 3 * p) * (3 * s) - 28
    0 < w ∧ w % 3 = 2 ∧
      shortcutStep^[3 * p + 13] w = N - 5 ∧
      shortcutStep^[3 * p + 13] (9 * w + 2) = N - 7 := by
  let b := 2 ^ (3 * p) * (3 * s)
  have hb : 0 < b := by dsimp only [b]; positivity
  have h3 : b % 3 = 0 := by dsimp only [b]; rw [Nat.mul_mod]; simp
  have hw : 2 ^ (13 + 3 * p) * (3 * s) = 8192 * b := by
    dsimp only [b]
    rw [pow_add]
    ring
  dsimp only
  rw [hw]
  have hN : 3 ^ (8 + 2 * p) * s = 3 ^ (2 * p) * (6561 * s) := by
    rw [pow_add]
    ring
  have hshift : 2187 * b = 2 ^ (3 * p) * (6561 * s) := by dsimp only [b]; ring
  obtain ⟨hL, hR⟩ := shortExit_minusFive_paired_prefix hb
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [iterate_add_apply, hL, hshift, hN, shortcut_signedFive_periods _ _ (by omega)]
  · rw [iterate_add_apply, hR, hshift, hN, shortExit_minusSeven_periods _ _ (by omega)]

private theorem shortExit_shortDeparture_checkpoints {N j v : ℕ} (hv : 0 < v)
    (hN : N = 3 + 2 ^ (j + 2) * v ∨ 1 ≤ j ∧ N = 1 + 2 ^ (j + 3) * v) :
    ∃ l, shortcutStep^[l] (N - 5) = 3 * (3 ^ j * v) - 1 ∧
      shortcutStep^[l] (N - 7) = 3 ^ j * v - 1 := by
  rcases hN with hn | ⟨hj, hn⟩
  · let u := 2 ^ j * v
    have hu : 0 < u := by dsimp only [u]; positivity
    have hf : N = 3 + 4 * u := by rw [hn, pow_add]; dsimp only [u]; ring
    have hL : shortcutStep^[2] (N - 5) = 3 * u - 1 := by
      change shortcutStep^[1 + 1] (N - 5) = 3 * u - 1
      rw [iterate_add_apply, show N - 5 = 2 ^ 1 * (2 ^ 1 * u - 1) by omega,
        shortcutFork_halvings]
      exact adaptive_odd_shift 1 u hu
    have hR : shortcutStep^[2] (N - 7) = u - 1 := by
      rw [show N - 7 = 2 ^ 2 * (u - 1) by omega, shortcutFork_halvings]
    refine ⟨j + 2, ?_, ?_⟩
    · rw [iterate_add_apply, hL, show 3 * u = 2 ^ j * (3 * v) by dsimp only [u]; ring,
        adaptive_odd_shift _ _ (by omega : 0 < 3 * v),
        show 3 ^ j * (3 * v) = 3 * (3 ^ j * v) by ring]
    · rw [iterate_add_apply, hR]
      exact adaptive_odd_shift j v hv
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    let u := 2 ^ i * v
    have hu : 0 < u := by dsimp only [u]; positivity
    have hNu : N = 1 + 16 * u := by
      rw [hn, show i.succ + 3 = i + 4 by omega, pow_add]
      dsimp only [u]
      ring
    have hL : shortcutStep^[2] (N - 5) = 2 ^ (i + 2) * v - 1 := by
      have hU : 2 ^ (i + 2) * v = 4 * u := by rw [pow_add]; dsimp only [u]; ring
      rw [hU, show N - 5 = 2 ^ 2 * (4 * u - 1) by omega, shortcutFork_halvings]
    have hR : shortcutStep^[4] (N - 7) = 3 * u - 1 := by
      rw [show N - 7 = 10 + 2 ^ 4 * (u - 1) by omega,
        shortcutIterate_add_pow, show shortcutStep^[4] 10 = 2 by decide,
        show shortcutSlope 4 10 = 3 by decide]
      omega
    refine ⟨i + 4, ?_, ?_⟩
    · rw [show i + 4 = (i + 2) + 2 by omega, iterate_add_apply, hL,
        adaptive_odd_shift _ _ hv,
        show 3 ^ (i + 2) * v = 3 * (3 ^ i.succ * v) by
          change (3 : ℕ) ^ ((i + 1) + 1) * v = 3 * (3 ^ (i + 1) * v)
          rw [pow_succ', mul_assoc]]
    · rw [iterate_add_apply, hR, show 3 * u = 2 ^ i * (3 * v) by dsimp only [u]; ring,
        adaptive_odd_shift _ _ (by omega : 0 < 3 * v),
        show 3 ^ i * (3 * v) = 3 ^ i.succ * v by rw [pow_succ]; ring]

private theorem shortExit_shortDeparture_gapTwo {B z : ℕ} (hB : B = 4 * z + 1) :
    shortcutStep^[2] (3 * B - 1) = 9 * z + 2 ∧
      shortcutStep^[2] (B - 1) = z := by
  constructor
  · change shortcutStep^[1 + 1] (3 * B - 1) = 9 * z + 2
    rw [iterate_add_apply, show 3 * B - 1 = 2 ^ 1 * (6 * z + 1) by omega,
      shortcutFork_halvings, iterate_one]
    have hodd : ¬ Even (6 * z + 1) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    split
    · contradiction
    · omega
  · rw [show B - 1 = 2 ^ 2 * z by omega, shortcutFork_halvings]

private theorem shortExit_shortDeparture_size {N j v z : ℕ} (hB : 3 ^ j * v = 4 * z + 1)
    (hN : N = 3 + 2 ^ (j + 2) * v ∨ 1 ≤ j ∧ N = 1 + 2 ^ (j + 3) * v) :
    3 * N ≤ 64 * z + 28 := by
  rcases hN with hn | ⟨hj, hn⟩
  · have hmul := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
    have hf : N = 3 + 4 * (2 ^ j * v) := by rw [hn, pow_add]; ring
    omega
  · have hpow : 3 * 2 ^ j ≤ 2 * 3 ^ j := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [pow_succ', pow_succ',
        show 3 * (2 * 2 ^ i) = 6 * 2 ^ i by ring, show 2 * (3 * 3 ^ i) = 6 * 3 ^ i by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    have hmul : 3 * (2 ^ j * v) ≤ 2 * (3 ^ j * v) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right v hpow
    have hf : N = 1 + 8 * (2 ^ j * v) := by rw [hn, pow_add]; ring
    omega

private theorem shortExit_shortDeparture_long_size {N j v z : ℕ} (hj : 12 ≤ j)
    (hB : 3 ^ j * v = 4 * z + 1)
    (hN : N = 3 + 2 ^ (j + 2) * v ∨ 1 ≤ j ∧ N = 1 + 2 ^ (j + 3) * v) :
    16 * N ≤ 4 * z + 49 := by
  have hpow : 128 * 2 ^ j ≤ 3 ^ j := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    rw [hd, pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hmul : 128 * (2 ^ j * v) ≤ 3 ^ j * v := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right v hpow
  rcases hN with hn | ⟨_, hn⟩
  · have hf : N = 3 + 4 * (2 ^ j * v) := by rw [hn, pow_add]; ring
    omega
  · have hf : N = 1 + 8 * (2 ^ j * v) := by rw [hn, pow_add]; ring
    omega

set_option maxHeartbeats 600000 in
/-- On the nonmerging one- or two-halving minus-five exit, a sufficiently deep
replay or a long first odd run supplies one strictly smaller comparison. -/
theorem shortcut_gapTwo_minusFive_shortExit_smallerComparison {N j v : ℕ}
    (hphase : (3 ^ j * v) % 4 = 1)
    (hN : N = 3 + 2 ^ (j + 2) * v ∨ 1 ≤ j ∧ N = 1 + 2 ^ (j + 3) * v)
    (hbudget : (3 : ℕ) ^ 84 ∣ N ∨ (3 : ℕ) ^ 8 ∣ N ∧ 12 ≤ j) :
    let z := (3 ^ j * v - 1) / 4
    ∃ w l, 0 < w ∧ w < z ∧ w % 3 = 2 ∧
      shortcutStep^[l] w = 9 * z + 2 ∧ shortcutStep^[l] (9 * w + 2) = z := by
  let z := (3 ^ j * v - 1) / 4
  have hB : 3 ^ j * v = 4 * z + 1 := by dsimp only [z]; omega
  have hv : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at hphase
  have hpos : 0 < N := by rcases hN with h | ⟨_, h⟩ <;> rw [h] <;> positivity
  have hchoice : ∃ p s, 0 < s ∧ N = 3 ^ (8 + 2 * p) * s ∧
      2 ^ (13 + 3 * p) * (3 * s) < z + 28 := by
    rcases hbudget with ⟨s, hs⟩ | ⟨⟨s, hs⟩, hj⟩
    · have hsp : 0 < s := by
        by_contra! h
        have hzero : s = 0 := by omega
        simp [hzero] at hs
        omega
      refine ⟨38, s, hsp, hs, ?_⟩
      have hx : 64 * (2 ^ 127 * (3 * s)) ≤ 3 * N := by
        rw [hs, ← mul_assoc (3 : ℕ) (3 ^ 84) s]
        simpa only [mul_assoc] using Nat.mul_le_mul_right s
          (by decide : 64 * (2 ^ 127 * 3) ≤ 3 * 3 ^ 84)
      have hy := shortExit_shortDeparture_size hB hN
      change 2 ^ 127 * (3 * s) < z + 28
      omega
    · have hsp : 0 < s := by
        by_contra! h
        have hzero : s = 0 := by omega
        simp [hzero] at hs
        omega
      refine ⟨0, s, hsp, hs, ?_⟩
      have hx : 8192 * (3 * s) ≤ 4 * N := by
        rw [hs, ← mul_assoc (4 : ℕ) (3 ^ 8) s]
        simpa only [mul_assoc] using Nat.mul_le_mul_right s
          (by decide : 8192 * 3 ≤ 4 * 3 ^ 8)
      have hy := shortExit_shortDeparture_long_size hj hB hN
      change 8192 * (3 * s) < z + 28
      omega
  obtain ⟨p, s, hs, hNs, hsmall⟩ := hchoice
  let w := 2 ^ (13 + 3 * p) * (3 * s) - 28
  obtain ⟨hw, hw3, hsrcL, hsrcR⟩ := shortExit_minusFive_pairedSource p s hs
  obtain ⟨l, hL, hR⟩ := shortExit_shortDeparture_checkpoints hv hN
  obtain ⟨hfL, hfR⟩ := shortExit_shortDeparture_gapTwo hB
  change ∃ w l, 0 < w ∧ w < z ∧ w % 3 = 2 ∧
    shortcutStep^[l] w = 9 * z + 2 ∧ shortcutStep^[l] (9 * w + 2) = z
  have hlt : w < z := by
    change 0 < w at hw
    dsimp only [w] at hw ⊢
    omega
  refine ⟨w, (2 + l) + (3 * p + 13), hw, hlt, hw3, ?_, ?_⟩
  · rw [iterate_add_apply, hsrcL, ← hNs, iterate_add_apply, hL, hfL]
  · rw [iterate_add_apply, hsrcR, ← hNs, iterate_add_apply, hR, hfR]

/-- The bases obtained at either short minus-five departure with enough
ternary precision to use the paired source in the weighted order. -/
def MinusFiveShortExitComparison (z : ℕ) : Prop :=
  ∃ N j v : ℕ, (3 : ℕ) ^ 11 ∣ N ∧ 3 ^ j * v = 4 * z + 1 ∧
    (N = 3 + 2 ^ (j + 2) * v ∨ 1 ≤ j ∧ N = 1 + 2 ^ (j + 3) * v)

/-- Three families whose comparisons descend in the same order. -/
def MinusFiveGapTwoCovered (z : ℕ) : Prop :=
  128 ∣ z + 10 ∨ 81 ∣ z + 1 ∨ MinusFiveShortExitComparison z

noncomputable def minusFiveGapTwoWeight (z : ℕ) : ℕ := by
  classical
  exact if MinusFiveGapTwoCovered z then 96 * z else z

private theorem shortExit_residue_nonzero {w A C : ℕ}
    (h81 : w % 81 = 53 ∨ w % 81 = 5)
    (h53 : (A * 53 + C) % 81 ≠ 0) (h5 : (A * 5 + C) % 81 ≠ 0) :
    (A * w + C) % 81 ≠ 0 := by
  have hm : (A * w + C) % 81 = (A * (w % 81) + C) % 81 := by
    calc
      _ = ((A * w) % 81 + C % 81) % 81 := Nat.add_mod _ _ _
      _ = ((A * (w % 81)) % 81 + C % 81) % 81 := by
        rw [Nat.mul_mod A w, Nat.mul_mod A (w % 81), Nat.mod_mod]
      _ = _ := (Nat.add_mod _ _ _).symm
  rw [hm]
  rcases h81 with h | h <;> rwa [h]

private theorem shortExit_reserved_shapes {w N A C : ℕ}
    (h81 : w % 81 = 53 ∨ w % 81 = 5)
    (hdiv : 81 ∣ N) (heq : N = A * w + C)
    (h53 : (A * 53 + C) % 81 ≠ 0) (h5 : (A * 5 + C) % 81 ≠ 0) : False :=
  shortExit_residue_nonzero h81 h53 h5 (heq ▸ Nat.mod_eq_zero_of_dvd hdiv)

private theorem shortExit_pairedSource_outside {w : ℕ}
    (h128 : w % 128 = 100 ∨ w % 128 = 52) (h81 : w % 81 = 53 ∨ w % 81 = 5) :
    ¬ MinusFiveGapTwoCovered w := by
  rintro (h | h | ⟨N, j, v, hdiv, hB, hN⟩)
  · have hm := Nat.mod_eq_zero_of_dvd h
    omega
  · have hm := Nat.mod_eq_zero_of_dvd h
    omega
  · have hnine : ¬ (9 : ℕ) ∣ 4 * w + 1 := by
      intro h
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    have hdiv3 := dvd_trans (by decide : (3 : ℕ) ∣ 3 ^ 11) hdiv
    have hdiv81 := dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 11) hdiv
    rcases hN with hn | ⟨hj, hn⟩
    · have hdvd : 3 ∣ 2 ^ (j + 2) * v := by
        obtain ⟨k, hk⟩ := hdiv3
        refine ⟨k - 1, ?_⟩
        omega
      have hv3 : 3 ∣ v := ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left hdvd
      have hj0 : j = 0 := by
        by_contra hne
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hp : 3 ∣ (3 : ℕ) ^ i.succ := by rw [pow_succ']; exact dvd_mul_right _ _
        exact hnine (hB ▸ Nat.mul_dvd_mul hp hv3)
      subst j
      norm_num at hn hB
      have heq : N = 16 * w + 7 := by rw [hn, hB]; ring
      exact shortExit_reserved_shapes h81 hdiv81 heq (by decide) (by decide)
    · have hj1 : j = 1 := by
        by_contra hne
        have hf : j = 2 + (j - 2) := by omega
        have hpow : (9 : ℕ) ∣ 3 ^ j := by
          rw [hf, pow_add]
          exact dvd_mul_right _ _
        exact hnine (hB ▸ dvd_mul_of_dvd_left hpow v)
      subst j
      norm_num at hn hB
      have heq : 3 * N = 64 * w + 19 := by
        calc
          _ = 3 + 16 * (3 * v) := by rw [hn]; ring
          _ = _ := by rw [hB]; ring
      exact shortExit_reserved_shapes h81 (dvd_mul_of_dvd_right hdiv81 3) heq (by decide) (by decide)

private theorem shortExit_weightedSource {z : ℕ} (hcovered : MinusFiveShortExitComparison z) :
    ∃ w l, w < 96 * z ∧ w % 3 = 2 ∧ w % 128 = 100 ∧ w % 81 = 53 ∧
      shortcutStep^[l] w = 9 * z + 2 ∧ shortcutStep^[l] (9 * w + 2) = z := by
  obtain ⟨N, j, v, ⟨s, hNs⟩, hB, hN⟩ := hcovered
  have hv : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at hB
  have hs : 0 < s := by
    by_contra! h
    have hz : s = 0 := by omega
    rw [hz, mul_zero] at hNs
    rcases hN with h | ⟨_, h⟩ <;> omega
  let w := 8192 * (81 * s) - 28
  obtain ⟨_, hw3, hsrcL, hsrcR⟩ := shortExit_minusFive_pairedSource 0 (27 * s) (by omega)
  have hwform : 2 ^ (13 + 3 * 0) * (3 * (27 * s)) - 28 = w := by
    dsimp only [w]
    rw [show 2 ^ (13 + 3 * 0) * (3 * (27 * s)) = 8192 * (81 * s) by ring]
  rw [hwform] at hw3 hsrcL hsrcR
  change shortcutStep^[13] w = 6561 * (27 * s) - 5 at hsrcL
  change shortcutStep^[13] (9 * w + 2) = 6561 * (27 * s) - 7 at hsrcR
  have hN' : N = 6561 * (27 * s) := by rw [hNs]; ring
  rw [← hN'] at hsrcL hsrcR
  have hsize : w < 96 * z := by
    have hgeom := shortExit_shortDeparture_size hB hN
    rw [hNs] at hgeom
    change 3 * (177147 * s) ≤ 64 * z + 28 at hgeom
    dsimp only [w]
    omega
  have h128 : w % 128 = 100 := by dsimp only [w]; omega
  have h81 : w % 81 = 53 := by dsimp only [w]; omega
  obtain ⟨l, hL, hR⟩ := shortExit_shortDeparture_checkpoints hv hN
  obtain ⟨hfL, hfR⟩ := shortExit_shortDeparture_gapTwo hB
  refine ⟨w, (2 + l) + 13, hsize, hw3, h128, h81, ?_, ?_⟩
  · rw [iterate_add_apply, hsrcL, iterate_add_apply, hL, hfL]
  · rw [iterate_add_apply, hsrcR, iterate_add_apply, hR, hfR]

private theorem shortExit_weight_le (z : ℕ) : minusFiveGapTwoWeight z ≤ 96 * z := by
  classical
  unfold minusFiveGapTwoWeight
  split <;> omega

private theorem shortExit_label_endpoint {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a b l : ℕ} (h : shortcutStep^[l] a = b) : P a ↔ P b := by
  subst b
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shortExit_coveredStep {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {z : ℕ} (hz : z % 3 = 2) (hc : MinusFiveGapTwoCovered z)
    (hsmall : ∀ w < z, w % 3 = 2 → (P w ↔ P (9 * w + 2)))
    (hpaired : ∀ w, w < 96 * z → w % 3 = 2 → w % 128 = 100 → w % 81 = 53 →
      (P w ↔ P (9 * w + 2))) : P z ↔ P (9 * z + 2) := by
  rcases hc with hd | hd | hgate
  · exact shortcutInvariant_gapTwo_minusTen_of_smaller hp hz hd hsmall
  · have hm := Nat.mod_eq_zero_of_dvd hd
    have hf : z = 80 + 81 * (z / 81) := by omega
    obtain ⟨ha, ham, hb, hbm, hc, hcm, haz, hbc, hba, hcz⟩ :=
      shortcut_gapTwo_ternaryCenter (z / 81)
    rw [← hf] at ha hb hc haz hcz
    calc
      P z ↔ _ := (shortExit_label_endpoint hp haz).symm
      _ ↔ _ := hsmall _ ha ham
      _ ↔ _ := (shortExit_label_endpoint hp hba).symm
      _ ↔ _ := (hsmall _ hb hbm).symm
      _ ↔ _ := shortExit_label_endpoint hp hbc
      _ ↔ _ := hsmall _ hc hcm
      _ ↔ P (9 * z + 2) := shortExit_label_endpoint hp hcz
  · obtain ⟨w, l, hw, hw3, h128, h81, hL, hR⟩ := shortExit_weightedSource hgate
    exact (shortExit_label_endpoint hp hR).symm.trans
      ((hpaired w hw hw3 h128 h81).symm.trans (shortExit_label_endpoint hp hL))

private theorem shortExit_weightedStep {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {z : ℕ} (hz : z % 3 = 2) (hc : MinusFiveGapTwoCovered z)
    (hbelow : ∀ w, minusFiveGapTwoWeight w < minusFiveGapTwoWeight z → w % 3 = 2 →
      (P w ↔ P (9 * w + 2))) : P z ↔ P (9 * z + 2) := by
  classical
  have hW : minusFiveGapTwoWeight z = 96 * z := by simp [minusFiveGapTwoWeight, hc]
  apply shortExit_coveredStep hp hz hc
  · intro w hw hw3
    apply hbelow _ _ hw3
    rw [hW]
    exact (shortExit_weight_le w).trans_lt (Nat.mul_lt_mul_of_pos_left hw (by decide))
  · intro w hw hw3 h128 h81
    have hout := shortExit_pairedSource_outside (Or.inl h128) (Or.inl h81)
    have hwW : minusFiveGapTwoWeight w = w := by simp [minusFiveGapTwoWeight, hout]
    have hlt : minusFiveGapTwoWeight w < minusFiveGapTwoWeight z := by rwa [hW, hwW]
    exact hbelow w hlt hw3

/-- The two previously covered comparison classes and the short minus-five
departures are all discharged in one comparison order. -/
theorem shortcutInvariant_gapTwo_of_minusFive_weightedComplement {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hrest : ∀ z, z % 3 = 2 → ¬ MinusFiveGapTwoCovered z →
      (∀ w, minusFiveGapTwoWeight w < minusFiveGapTwoWeight z → w % 3 = 2 →
        (P w ↔ P (9 * w + 2))) → (P z ↔ P (9 * z + 2))) :
    ∀ z, z % 3 = 2 → (P z ↔ P (9 * z + 2)) := by
  have all : ∀ k z, minusFiveGapTwoWeight z = k → z % 3 = 2 → (P z ↔ P (9 * z + 2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hw hz
      have hbelow (w : ℕ) (hlt : minusFiveGapTwoWeight w < minusFiveGapTwoWeight z)
          (hw3 : w % 3 = 2) : P w ↔ P (9 * w + 2) :=
        ih _ (hw ▸ hlt) w rfl hw3
      by_cases hc : MinusFiveGapTwoCovered z
      · exact shortExit_weightedStep hp hz hc hbelow
      · exact hrest z hz hc hbelow
  intro z hz
  exact all _ z rfl hz

/-- A descent on the complement of the three covered families suffices for Collatz. -/
theorem collatz_of_gapTwo_minusFive_weightedComplement
    (hrest : ∀ z, z % 3 = 2 → ¬ MinusFiveGapTwoCovered z →
      (∀ w, minusFiveGapTwoWeight w < minusFiveGapTwoWeight z → w % 3 = 2 →
        (ReachesOne w ↔ ReachesOne (9 * w + 2))) → (ReachesOne z ↔ ReachesOne (9 * z + 2)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  have hall := shortcutInvariant_gapTwo_of_minusFive_weightedComplement hp hrest
  exact collatz_of_shallowDyadicGapTwo (fun z hz _ => hall z hz) n hn

private theorem shortExit_label_between_neighbors {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : 0 < b)
    (hl : P (b - 1)) (hr : P (9 * b - 1)) : P (3 * b - 1) := by
  obtain ⟨l, h | h⟩ := shortExit_neighbor_merger hb
  · exact (shortExit_label_endpoint hp h).2
      ((shortExit_label_endpoint hp (rfl : shortcutStep^[l] (b - 1) = _)).1 hl)
  · exact (shortExit_label_endpoint hp h).2
      ((shortExit_label_endpoint hp (rfl : shortcutStep^[l] (9 * b - 1) = _)).1 hr)

private theorem shortExit_label_meeting {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a b e l : ℕ}
    (ha : shortcutStep^[l] a = e) (hb : shortcutStep^[l] b = e) (h : P b) : P a :=
  (shortExit_label_endpoint hp ha).2 ((shortExit_label_endpoint hp hb).1 h)

set_option maxHeartbeats 650000 in
private theorem shortExit_singleOdd_seventyThree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {N : ℕ} (h73 : N % 128 = 73) (hdiv : 9 ∣ N)
    (h₁ : P (N - 1)) (h₅' : P (N / 9 - 5)) (h₇' : P (N / 9 - 7)) : P (N - 5) := by
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  by_cases hUodd : N % 256 = 73
  · let k := N / 2304
    let b := 21 + 81 * k
    have hf : N = 585 + 2304 * k := by dsimp only [k]; omega
    have hl : shortcutStep^[8] (N - 5) = 3 * b - 1 := by
      rw [show N - 5 = 580 + 2 ^ 8 * (9 * k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[8] 580 = 62 by decide, show shortcutSlope 8 580 = 27 by decide]
      dsimp only [b]
      omega
    have hr : shortcutStep^[8] (N - 1) = 9 * b - 1 := by
      rw [show N - 1 = 584 + 2 ^ 8 * (9 * k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[8] 584 = 188 by decide, show shortcutSlope 8 584 = 81 by decide]
      dsimp only [b]
      omega
    have hlo : shortcutStep^[8] (N / 9 - 5) = b - 1 := by
      rw [show N / 9 - 5 = 60 + 2 ^ 8 * k by omega, shortcutIterate_add_pow,
        show shortcutStep^[8] 60 = 20 by decide, show shortcutSlope 8 60 = 81 by decide]
      dsimp only [b]
      omega
    exact (shortExit_label_endpoint hp hl).2
      (shortExit_label_between_neighbors hp (b := b) (by dsimp only [b]; omega)
        ((shortExit_label_endpoint hp hlo).1 h₅') ((shortExit_label_endpoint hp hr).1 h₁))
  · by_cases hUe2 : N % 512 = 201
    · let k := N / 512
      let b := 15 + 36 * k
      have hf : N = 201 + 512 * k := by dsimp only [k]; omega
      have hl : shortcutStep^[7] (N - 5) = b - 1 := by
        rw [show N - 5 = 196 + 2 ^ 7 * (4 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 196 = 14 by decide, show shortcutSlope 7 196 = 9 by decide]
        dsimp only [b]
        omega
      have hr : shortcutStep^[7] (N - 1) = 3 * b - 1 := by
        rw [show N - 1 = 200 + 2 ^ 7 * (4 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 200 = 44 by decide, show shortcutSlope 7 200 = 27 by decide]
        dsimp only [b]
        omega
      exact (shortExit_label_endpoint hp hl).2
        ((adaptive_free_phase hp (x := b) (by dsimp only [b]; omega)).2
          ((shortExit_label_endpoint hp hr).1 h₁))
    · let k := N / 4608
      have h457 : N % 512 = 457 := by omega
      have hf : N = 4041 + 4608 * k := by dsimp only [k]; omega
      have hl : shortcutStep^[9] (N - 5) = 71 + 81 * k := by
        rw [show N - 5 = 4036 + 2 ^ 9 * (9 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[9] 4036 = 71 by decide, show shortcutSlope 9 4036 = 9 by decide]
        ring
      have hr : shortcutStep^[9] (N / 9 - 7) = 71 + 81 * k := by
        rw [show N / 9 - 7 = 442 + 2 ^ 9 * k by omega, shortcutIterate_add_pow,
          show shortcutStep^[9] 442 = 71 by decide, show shortcutSlope 9 442 = 81 by decide]
      exact shortExit_label_meeting hp hl hr h₇'

set_option maxHeartbeats 650000 in
private theorem shortExit_singleOdd_nine {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {N : ℕ} (h9 : N % 32 = 9) (hdiv : 9 ∣ N)
    (h₁ : P (N - 1)) (h₃ : P (3 * N - 1)) (h₇ : P (N - 7))
    (h₅' : P (N / 9 - 5)) (h₇' : P (N / 9 - 7)) : P (N - 5) := by
  by_cases hVodd : N % 64 = 41
  · let k := N / 64
    let b := 6 + 9 * k
    have hf : N = 41 + 64 * k := by dsimp only [k]; omega
    have hl : shortcutStep^[6] (N - 5) = 3 * b - 1 := by
      rw [show N - 5 = 36 + 2 ^ 6 * k by omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 36 = 17 by decide, show shortcutSlope 6 36 = 27 by decide]
      dsimp only [b]
      omega
    have hr : shortcutStep^[6] (3 * N - 1) = 9 * b - 1 := by
      rw [show 3 * N - 1 = 122 + 2 ^ 6 * (3 * k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 122 = 53 by decide, show shortcutSlope 6 122 = 27 by decide]
      dsimp only [b]
      omega
    have hlo : shortcutStep^[6] (N - 7) = b - 1 := by
      rw [show N - 7 = 34 + 2 ^ 6 * k by omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 34 = 5 by decide, show shortcutSlope 6 34 = 9 by decide]
      dsimp only [b]
      omega
    exact (shortExit_label_endpoint hp hl).2
      (shortExit_label_between_neighbors hp (b := b) (by dsimp only [b]; omega)
        ((shortExit_label_endpoint hp hlo).1 h₇) ((shortExit_label_endpoint hp hr).1 h₃))
  · by_cases hVe2 : N % 128 = 9
    · let k := N / 128
      let b := 3 + 36 * k
      have hf : N = 9 + 128 * k := by dsimp only [k]; omega
      have hl : shortcutStep^[5] (N - 5) = b - 1 := by
        rw [show N - 5 = 4 + 2 ^ 5 * (4 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[5] 4 = 2 by decide, show shortcutSlope 5 4 = 9 by decide]
        dsimp only [b]
        omega
      have hr : shortcutStep^[5] (3 * N - 1) = 3 * b - 1 := by
        rw [show 3 * N - 1 = 26 + 2 ^ 5 * (12 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[5] 26 = 8 by decide, show shortcutSlope 5 26 = 9 by decide]
        dsimp only [b]
        omega
      exact (shortExit_label_endpoint hp hl).2
        ((adaptive_free_phase hp (x := b) (by dsimp only [b]; omega)).2
          ((shortExit_label_endpoint hp hr).1 h₃))
    · exact shortExit_singleOdd_seventyThree hp (by omega) hdiv h₁ h₅' h₇'

set_option maxHeartbeats 650000 in
private theorem shortExit_singleOdd_twentyFive {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {N : ℕ} (h25 : N % 32 = 25) (hdiv : 9 ∣ N)
    (h₁ : P (N - 1)) (h₉ : P (9 * N - 1)) (h₅' : P (N / 9 - 5)) : P (N - 5) := by
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  by_cases hXodd : N % 64 = 57
  · let k := N / 64
    have hf : N = 57 + 64 * k := by dsimp only [k]; omega
    have hl : shortcutStep^[6] (N - 5) = 8 + 9 * k := by
      rw [show N - 5 = 52 + 2 ^ 6 * k by omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 52 = 8 by decide, show shortcutSlope 6 52 = 9 by decide]
    have hr : shortcutStep^[6] (9 * N - 1) = 8 + 9 * k := by
      rw [show 9 * N - 1 = 512 + 2 ^ 6 * (9 * k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 512 = 8 by decide, show shortcutSlope 6 512 = 1 by decide, one_mul]
    exact shortExit_label_meeting hp hl hr h₉
  · by_cases hXe2 : N % 128 = 25
    · let k := N / 128
      have hf : N = 25 + 128 * k := by dsimp only [k]; omega
      have hl : shortcutStep^[7] (N - 5) = 2 + 9 * k := by
        rw [show N - 5 = 20 + 2 ^ 7 * k by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 20 = 2 by decide, show shortcutSlope 7 20 = 9 by decide]
      have hr : shortcutStep^[7] (N - 1) = 2 + 9 * k := by
        rw [show N - 1 = 24 + 2 ^ 7 * k by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 24 = 2 by decide, show shortcutSlope 7 24 = 9 by decide]
      exact shortExit_label_meeting hp hl hr h₁
    · let k := N / 1152
      have h89 : N % 128 = 89 := by omega
      have hf : N = 729 + 1152 * k := by dsimp only [k]; omega
      have hl : shortcutStep^[7] (N - 5) = 17 + 27 * k := by
        rw [show N - 5 = 724 + 2 ^ 7 * (9 * k) by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 724 = 17 by decide, show shortcutSlope 7 724 = 3 by decide]
        ring
      have hr : shortcutStep^[7] (N / 9 - 5) = 17 + 27 * k := by
        rw [show N / 9 - 5 = 76 + 2 ^ 7 * k by omega, shortcutIterate_add_pow,
          show shortcutStep^[7] 76 = 17 by decide, show shortcutSlope 7 76 = 27 by decide]
      exact shortExit_label_meeting hp hl hr h₅'

private theorem shortExit_singleOdd_afterTwoHalvings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {N : ℕ} (hN : N % 16 = 9) (hdiv : 9 ∣ N)
    (h₁ : P (N - 1)) (h₃ : P (3 * N - 1)) (h₉ : P (9 * N - 1))
    (h₇ : P (N - 7)) (h₅' : P (N / 9 - 5)) (h₇' : P (N / 9 - 7)) : P (N - 5) := by
  by_cases h9 : N % 32 = 9
  · exact shortExit_singleOdd_nine hp h9 hdiv h₁ h₃ h₇ h₅' h₇'
  · exact shortExit_singleOdd_twentyFive hp (by omega) hdiv h₁ h₉ h₅'

set_option maxHeartbeats 800000 in
private theorem shortExit_twoHalvingSingleOdd_deep {q t : ℕ} (hq : 3 ≤ q) (ht : 0 < t)
    (hN : (3 ^ (2 * q) * t) % 16 = 9) :
    ∃ y l r : ℕ, 0 < y ∧ y < 2 ^ (3 * q) * t - 5 ∧
      shortcutStep^[l] (2 ^ (3 * q) * t - 5) = shortcutStep^[r] y := by
  let M := 2 ^ (3 * q) * t
  let N := 3 ^ (2 * q) * t
  let P (x : ℕ) : Prop := ∃ y l r : ℕ, 0 < y ∧ y < M - 5 ∧
    shortcutStep^[l] x = shortcutStep^[r] y
  have hp (x : ℕ) : P x ↔ P (shortcutStep x) := by
    constructor
    · rintro ⟨y, l, r, hy, hlt, h⟩
      cases l with
      | zero =>
        have hx : x = shortcutStep^[r] y := by simpa using h
        exact ⟨y, 0, r + 1, hy, hlt, by simp only [iterate_zero, id_eq, iterate_succ_apply', hx]⟩
      | succ l => exact ⟨y, l, r, hy, hlt, by simpa only [iterate_succ_apply] using h⟩
    · rintro ⟨y, l, r, hy, hlt, h⟩
      exact ⟨y, l + 1, r, hy, hlt, by simpa only [iterate_succ_apply] using h⟩
  have visitor {y a l : ℕ} (hy : 0 < y) (hlt : y < M - 5)
      (h : shortcutStep^[l] y = a) : P a :=
    ⟨y, 0, l, hy, hlt, by simpa using h.symm⟩
  let p := q - 1
  have hq' : q = p + 1 := by dsimp only [p]; omega
  let U := 2 ^ (3 * p) * t
  have hU : 8 ≤ U := by
    have hp' : (2 : ℕ) ^ 3 ≤ 2 ^ (3 * p) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul hp' (show 1 ≤ t by omega) : 8 * 1 ≤ 2 ^ (3 * p) * t)
  have hM : M = 8 * U := by
    dsimp only [M, U]
    rw [hq', show 3 * (p + 1) = 3 * p + 3 by omega, pow_add]
    ring
  have hN9 : N = 9 * (3 ^ (2 * p) * t) := by
    dsimp only [N]
    rw [hq', show 2 * (p + 1) = 2 * p + 2 by omega, pow_add]
    ring
  have hdiv : 9 ∣ N := by rw [hN9]; exact dvd_mul_right 9 _
  have hquot : N / 9 = 3 ^ (2 * p) * t := by
    rw [hN9, Nat.mul_div_cancel_left _ (by decide)]
  have pure (d : ℕ) (hd : d ≤ 2) : P (3 ^ d * N - 1) := by
    let A := 2 ^ (2 * q + d) * t
    have hA : 2 ≤ A := by
      have hp' : (2 : ℕ) ^ 1 ≤ 2 ^ (2 * q + d) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mul_le_mul hp' (show 1 ≤ t by omega) : 2 * 1 ≤ 2 ^ (2 * q + d) * t)
    have hlt : 2 * A ≤ M := by
      dsimp only [A, M]
      rw [show 2 * (2 ^ (2 * q + d) * t) = 2 ^ (2 * q + d + 1) * t by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    apply visitor (y := A - 1) (by omega) (by omega)
    dsimp only [A, N]
    rw [adaptive_odd_shift _ _ ht, pow_add]
    ring_nf
  have h₇ : P (N - 7) := by
    apply visitor (y := M - 7) (by omega) (by omega)
    exact shortExit_minusSeven_periods q t ht
  have h₅' : P (N / 9 - 5) := by
    apply visitor (y := U - 5) (by omega) (by omega)
    rw [hquot]
    exact shortcut_signedFive_periods_of_positive (by omega) ht
  have h₇' : P (N / 9 - 7) := by
    apply visitor (y := U - 7) (by omega) (by omega)
    rw [hquot]
    exact shortExit_minusSeven_periods p t ht
  have hgood : P (N - 5) := shortExit_singleOdd_afterTwoHalvings hp hN hdiv
    (by simpa using pure 0 (by decide)) (by simpa using pure 1 (by decide))
    (by simpa using pure 2 (by decide)) h₇ h₅' h₇'
  exact (shortExit_label_endpoint hp (shortcut_signedFive_periods_of_positive (by omega) ht)).2 hgood

/-- Two halvings and one odd shortcut at the actual minus-five break give
a common future with a smaller positive start at every positive replay depth. -/
theorem signedFive_twoHalvingSingleOdd_smallerVisitor {q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hN : (3 ^ (2 * q) * t) % 16 = 9) :
    ∃ y l r : ℕ, 0 < y ∧ y < 2 ^ (3 * q) * t - 5 ∧
      shortcutStep^[l] (2 ^ (3 * q) * t - 5) = shortcutStep^[r] y := by
  by_cases hdeep : 3 ≤ q
  · exact shortExit_twoHalvingSingleOdd_deep hdeep ht hN
  · let N := 3 ^ (2 * q) * t
    let M := 2 ^ (3 * q) * t
    let k := N / 16
    have hf : N = 9 + 16 * k := by change N % 16 = 9 at hN; dsimp only [k]; omega
    have hratio : 3 * 3 ^ (2 * q) + 29 < 8 * 2 ^ (3 * q) := by
      interval_cases q <;> decide
    have hbound : 3 * N + 29 < 8 * M := by
      dsimp only [N, M]
      calc
        3 * (3 ^ (2 * q) * t) + 29 ≤ (3 * 3 ^ (2 * q) + 29) * t := by
          rw [add_mul, mul_assoc]
          have haux := Nat.mul_le_mul_left 29 (show 1 ≤ t by omega)
          simpa only [mul_one] using Nat.add_le_add_left haux (3 * (3 ^ (2 * q) * t))
        _ < (8 * 2 ^ (3 * q)) * t := Nat.mul_lt_mul_of_pos_right hratio ht
        _ = 8 * (2 ^ (3 * q) * t) := by ring
    have hL : shortcutStep^[3] (N - 5) = 2 + 6 * k := by
      rw [show N - 5 = 4 + 2 ^ 3 * (2 * k) by omega, shortcutIterate_add_pow,
        show shortcutStep^[3] 4 = 2 by decide, show shortcutSlope 3 4 = 3 by decide]
      ring
    refine ⟨2 + 6 * k, 3 + 3 * q, 0, by omega, ?_, ?_⟩
    · change 2 + 6 * k < M - 5
      omega
    · rw [iterate_add_apply, shortcut_signedFive_periods_of_positive hq ht]
      exact hL

/-- Residual comparisons reached through the incomplete minus-five periods. -/
inductive MinusFivePartialExitComparison (z : ℕ) : Prop
  | sevenOneHalving (N j v : ℕ) (reserve : (3 : ℕ) ^ 19 ∣ N)
      (input : N = 5 + 2 ^ (j + 3) * v)
      (exit : 3 ^ j * v = 4 * z + 1 ∨ 3 * (3 ^ j * v) = 4 * z + 1)
  | sevenTwoHalvings (N j v : ℕ) (reserve : (3 : ℕ) ^ 19 ∣ N)
      (input : N = 3 + 3 * (2 ^ (j + 2) * v)) (exit : 3 ^ j * v = 4 * z + 1)
  | sevenThreeHalvings (N : ℕ) (reserve : (3 : ℕ) ^ 19 ∣ N) (input : N = 48 * z + 15)
  | tenNoHalving (N j v : ℕ) (reserve : (3 : ℕ) ^ 13 ∣ N)
      (input : N = 9 + 18 * (2 ^ j * v))
      (exit : 3 * (3 ^ j * v) = 4 * z + 1 ∨ 9 * (3 ^ j * v) = 4 * z + 1)
  | tenOneHalving (N : ℕ) (reserve : (3 : ℕ) ^ 13 ∣ N) (input : N = 8 * z + 11)
  | tenAtLeastTwoHalvings (N : ℕ) (reserve : (3 : ℕ) ^ 13 ∣ N) (input : N = 24 * z + 15)

/-- Paired sources for the short departure from the phase at minus seven. -/
def MinusFiveShortSevenSource (w : ℕ) : Prop :=
  ∃ s : ℕ, s % 8 = 3 ∧ w + 76 = 2 ^ 26 * (81 * s)

/-- A smaller comparison joins the lower arm to the adjacent state throughout
the quarter-centered class of precision four. -/
theorem shortcutInvariant_adjacent_of_quarterPrecisionFour {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hz : 3 ^ 4 ∣ 4 * z + 1)
    (hsmall : ∀ c < z, c % 3 = 2 → (P c ↔ P (9 * c + 2))) : P z ↔ P (z - 1) := by
  obtain ⟨k, hk⟩ := hz
  norm_num at hk
  let j := k / 4
  have hlinear : z = 20 + 81 * j := by dsimp [j]; omega
  let d := 11 + 48 * j
  have hdL : shortcutStep^[4] d = z := by
    rw [hlinear, show d = 11 + 2 ^ 4 * (3 * j) by dsimp [d]; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 11 = 20 by decide,
      show shortcutSlope 4 11 = 27 by decide]
    omega
  have hdR : shortcutStep^[4] (9 * d + 2) = z - 1 := by
    rw [hlinear, show 9 * d + 2 = 101 + 2 ^ 4 * (27 * j) by dsimp [d]; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 101 = 19 by decide,
      show shortcutSlope 4 101 = 3 by decide]
    omega
  exact (shortExit_label_endpoint hp hdL).symm.trans
    ((hsmall d (by dsimp [d]; omega) (by dsimp [d]; omega)).trans
      (shortExit_label_endpoint hp hdR))

/-- Two smaller comparisons connect their upper arms by two periods at
minus seven throughout the quarter-centered class of precision seven. -/
theorem shortcutInvariant_gapTwo_of_quarterCycleReturn {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hz : 3 ^ 7 ∣ 4 * z + 1)
    (hsmall : ∀ c < z, c % 3 = 2 → (P c ↔ P (9 * c + 2))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨k, hk⟩ := hz
  norm_num at hk
  let j := k / 4
  have hlinear : z = 1640 + 2187 * j := by dsimp [j]; omega
  let c := 1151 + 1536 * j
  let d := 1457 + 1944 * j
  have hcL : shortcutStep^[9] c = 9 * z + 2 := by
    rw [hlinear, show c = 1151 + 2 ^ 9 * (3 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[9] 1151 = 14762 by decide,
      show shortcutSlope 9 1151 = 6561 by decide]
    omega
  have hdL : shortcutStep^[3] d = z := by
    rw [hlinear, show d = 1457 + 2 ^ 3 * (243 * j) by dsimp [d]; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 1457 = 1640 by decide,
      show shortcutSlope 3 1457 = 9 by decide]
    omega
  have hR : shortcutStep^[6] (9 * c + 2) = 9 * d + 2 := by
    rw [show 9 * c + 2 = 10361 + 2 ^ 6 * (216 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[6] 10361 = 13115 by decide,
      show shortcutSlope 6 10361 = 81 by decide]
    dsimp [d]
    omega
  have hc := hsmall c (by dsimp [c]; omega) (by dsimp [c]; omega)
  have hd := hsmall d (by dsimp [d]; omega) (by dsimp [d]; omega)
  calc
    P z ↔ P d := (shortExit_label_endpoint hp hdL).symm
    _ ↔ P (9 * d + 2) := hd
    _ ↔ P (9 * c + 2) := (shortExit_label_endpoint hp hR).symm
    _ ↔ P c := hc.symm
    _ ↔ P (9 * z + 2) := shortExit_label_endpoint hp hcL

/-- The earlier comparison families, partial-period returns and deep lifts of
the phases of both nontrivial negative cycles, and the quarter-centered return. -/
def MinusFiveExtendedCovered (z : ℕ) : Prop :=
  MinusFiveGapTwoCovered z ∨ MinusFivePartialExitComparison z ∨ MinusFiveShortSevenSource z ∨
    SignedCycleGapTwoCovered z ∨ 3 ^ 7 ∣ 4 * z + 1

noncomputable def minusFiveExtendedWeight (z : ℕ) : ℕ := by
  classical
  exact if MinusFiveExtendedCovered z then 240 * z else z

private theorem partialFive_weight_le (z : ℕ) : minusFiveExtendedWeight z ≤ 240 * z := by
  classical
  unfold minusFiveExtendedWeight
  split <;> omega

private theorem partialFive_not_shortSeven_of_residue {w : ℕ} (h : w % 128 = 100) :
    ¬ MinusFiveShortSevenSource w := by
  rintro ⟨s, _, hs⟩
  omega

private theorem partialFive_not_shortSeven_of_input {N s w : ℕ}
    (hN : N = 3 ^ 19 * s) (hmod : N % 8 ≠ 1) (hw : w + 76 = 2 ^ 26 * (81 * s)) :
    ¬ MinusFiveShortSevenSource w := by
  rintro ⟨r, hr, he⟩
  have hsr : s = r := by omega
  rw [hN, hsr, Nat.mul_mod, hr] at hmod
  exact hmod (by decide)

private theorem partialFive_skip_to_gapTwo {B z : ℕ}
    (hB : B = 4 * z + 1 ∨ 3 * B = 4 * z + 1) :
    shortcutStep^[2] (9 * B - 1) = 9 * z + 2 ∧ shortcutStep^[2] (B - 1) = z := by
  rcases hB with h | h
  · constructor
    · rw [show 9 * B - 1 = 2 ^ 2 * (9 * z + 2) by omega, shortcutFork_halvings]
    · rw [show B - 1 = 2 ^ 2 * z by omega, shortcutFork_halvings]
  · obtain ⟨hL, hR⟩ := shortExit_shortDeparture_gapTwo h
    rw [show 3 * (3 * B) = 9 * B by ring] at hL
    exact ⟨hL, (threeHalving_adjacent (by omega : B % 4 = 3)).trans hR⟩

private theorem partialFive_finish_pair {a b j v l d z : ℕ} (hv : 0 < v)
    (hL : shortcutStep^[l] a = 2 ^ j * (d * v) - 1)
    (hR : shortcutStep^[l] b = 2 ^ j * v - 1)
    (hd : 0 < d) (hfinish : shortcutStep^[2] (d * (3 ^ j * v) - 1) = 9 * z + 2 ∧
      shortcutStep^[2] (3 ^ j * v - 1) = z) :
    shortcutStep^[(2 + j) + l] a = 9 * z + 2 ∧ shortcutStep^[(2 + j) + l] b = z := by
  constructor
  · rw [iterate_add_apply, hL, iterate_add_apply, adaptive_odd_shift _ _ (by positivity),
      show 3 ^ j * (d * v) = d * (3 ^ j * v) by ring]
    exact hfinish.1
  · rw [iterate_add_apply, hR, iterate_add_apply, adaptive_odd_shift _ _ hv]
    exact hfinish.2

private theorem partialFive_seven_one {N j v z : ℕ} (hdiv : 3 ∣ N)
    (hN : N = 5 + 2 ^ (j + 3) * v)
    (hB : 3 ^ j * v = 4 * z + 1 ∨ 3 * (3 ^ j * v) = 4 * z + 1) :
    shortcutStep^[(2 + j) + 3] (N - 7) = 9 * z + 2 ∧
      shortcutStep^[(2 + j) + 3] (N / 3 - 5) = z := by
  let V := 2 ^ j * v
  have hf : N = 5 + 8 * V := by rw [hN, pow_add]; dsimp only [V]; ring
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hv : 0 < v := by
    by_contra! h
    have hzero : v = 0 := by omega
    simp [hzero] at hB
  have hL : shortcutStep^[3] (N - 7) = 2 ^ j * (9 * v) - 1 := by
    have hV : 0 < V := by dsimp only [V]; positivity
    rw [show N - 7 = 6 + 2 ^ 3 * (V - 1) by omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 6 = 8 by decide,
      show shortcutSlope 3 6 = 9 by decide,
      show 2 ^ j * (9 * v) = 9 * V by dsimp only [V]; ring]
    omega
  have hR : shortcutStep^[3] (N / 3 - 5) = 2 ^ j * v - 1 := by
    let k := V / 3
    have hV : V = 2 + 3 * k := by dsimp only [k]; omega
    change shortcutStep^[3] (N / 3 - 5) = V - 1
    rw [show N / 3 - 5 = 2 + 2 ^ 3 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 2 = 1 by decide,
      show shortcutSlope 3 2 = 3 by decide]
    omega
  exact partialFive_finish_pair hv hL hR (by decide) (partialFive_skip_to_gapTwo hB)

private theorem partialFive_seven_two {N j v z : ℕ}
    (hN : N = 3 + 3 * (2 ^ (j + 2) * v)) (hB : 3 ^ j * v = 4 * z + 1) :
    shortcutStep^[(2 + j) + 2] (N - 7) = 9 * z + 2 ∧
      shortcutStep^[(2 + j) + 2] (N / 3 - 5) = z := by
  let V := 2 ^ j * v
  have hf : N = 3 + 12 * V := by rw [hN, pow_add]; dsimp only [V]; ring
  have hv : 0 < v := by
    by_contra! h
    have hzero : v = 0 := by omega
    simp [hzero] at hB
  have hL : shortcutStep^[2] (N - 7) = 2 ^ j * (3 * v) - 1 := by
    rw [show 2 ^ j * (3 * v) = 3 * V by dsimp only [V]; ring,
      show N - 7 = 2 ^ 2 * (3 * V - 1) by omega, shortcutFork_halvings]
  have hR : shortcutStep^[2] (N / 3 - 5) = 2 ^ j * v - 1 := by
    change shortcutStep^[2] (N / 3 - 5) = V - 1
    rw [show N / 3 - 5 = 2 ^ 2 * (V - 1) by omega, shortcutFork_halvings]
  exact partialFive_finish_pair hv hL hR (by decide) (shortExit_shortDeparture_gapTwo hB)

private theorem partialFive_seven_three {N z : ℕ} (hN : N = 48 * z + 15) :
    shortcutStep^[4] (N - 7) = 9 * z + 2 ∧ shortcutStep^[4] (N / 3 - 5) = z := by
  constructor
  · rw [show N - 7 = 8 + 2 ^ 4 * (3 * z) by omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 8 = 2 by decide,
      show shortcutSlope 4 8 = 3 by decide]
    omega
  · rw [show N / 3 - 5 = 2 ^ 4 * z by omega, shortcutFork_halvings]

private theorem partialFive_ten_zero {N j v z : ℕ}
    (hN : N = 9 + 18 * (2 ^ j * v))
    (hB : 3 * (3 ^ j * v) = 4 * z + 1 ∨ 9 * (3 ^ j * v) = 4 * z + 1) :
    shortcutStep^[(2 + j) + 1] (N - 10) = 9 * z + 2 ∧
      shortcutStep^[(2 + j) + 1] (N / 3 - 5) = z := by
  let V := 2 ^ j * v
  have hv : 0 < v := by
    by_contra! h
    have hzero : v = 0 := by omega
    simp [hzero] at hB
  have hL : shortcutStep^[1] (N - 10) = 2 ^ j * (9 * (3 * v)) - 1 := by
    rw [show N - 10 = 2 ^ 1 * (9 * V) - 1 by change N = 9 + 18 * V at hN; omega,
      adaptive_odd_shift _ _ (by dsimp only [V]; positivity)]
    rw [show (3 : ℕ) ^ 1 * (9 * V) = 2 ^ j * (9 * (3 * v)) by dsimp only [V]; ring]
  have hR : shortcutStep^[1] (N / 3 - 5) = 2 ^ j * (3 * v) - 1 := by
    rw [show 2 ^ j * (3 * v) = 3 * V by dsimp only [V]; ring,
      show N / 3 - 5 = 2 ^ 1 * (3 * V - 1) by change N = 9 + 18 * V at hN; omega,
      shortcutFork_halvings]
  have hb : 3 ^ j * (3 * v) = 4 * z + 1 ∨ 3 * (3 ^ j * (3 * v)) = 4 * z + 1 := by
    rw [show 3 ^ j * (3 * v) = 3 * (3 ^ j * v) by ring,
      show 3 * (3 * (3 ^ j * v)) = 9 * (3 ^ j * v) by ring]
    exact hB
  exact partialFive_finish_pair (by omega : 0 < 3 * v) hL hR (by decide)
    (partialFive_skip_to_gapTwo hb)

private theorem partialFive_ten_one {N z : ℕ} (hN : N = 8 * z + 11) (hdiv : 3 ∣ N) :
    shortcutStep^[3] (N - 10) = 9 * z + 2 ∧ shortcutStep^[3] (N / 3 - 5) = z := by
  let k := z / 3
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hk : z = 2 + 3 * k := by dsimp only [k]; omega
  constructor
  · rw [show N - 10 = 17 + 2 ^ 3 * (3 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 17 = 20 by decide, show shortcutSlope 3 17 = 9 by decide, hk]
    omega
  · rw [show N / 3 - 5 = 4 + 2 ^ 3 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 4 = 2 by decide, show shortcutSlope 3 4 = 3 by decide]
    exact hk.symm

private theorem partialFive_ten_two {N z : ℕ} (hN : N = 24 * z + 15) :
    shortcutStep^[3] (N - 10) = 9 * z + 2 ∧ shortcutStep^[3] (N / 3 - 5) = z := by
  constructor
  · rw [show N - 10 = 5 + 2 ^ 3 * (3 * z) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide]
    omega
  · rw [show N / 3 - 5 = 2 ^ 3 * z by omega, shortcutFork_halvings]

private theorem partialFive_reserved_outside {w : ℕ}
    (h81 : w % 81 = 53 ∨ w % 81 = 5) : ¬ MinusFivePartialExitComparison w := by
  have hexp {j v : ℕ} (h : 3 ^ j * v = 4 * w + 1) : j ≤ 1 := by
    by_contra! hj
    have hd : (9 : ℕ) ∣ 3 ^ j := by
      rw [show j = 2 + (j - 2) by omega, pow_add]
      exact dvd_mul_right _ _
    have hm := Nat.mod_eq_zero_of_dvd (h ▸ dvd_mul_of_dvd_left hd v)
    omega
  intro h
  rcases h with ⟨N, j, v, hdiv, hN, hB⟩ | ⟨N, j, v, hdiv, hN, hB⟩ |
    ⟨N, hdiv, hN⟩ | ⟨N, j, v, hdiv, hN, hB⟩ | ⟨N, hdiv, hN⟩ | ⟨N, hdiv, hN⟩
  · have hd := dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 19) hdiv
    rcases hB with hb | hb
    · have hj := hexp hb
      interval_cases j <;> norm_num at hN hb
      · exact shortExit_reserved_shapes h81 hd (A := 32) (C := 13)
          (by rw [hN, hb]; ring) (by decide) (by decide)
      · exact shortExit_reserved_shapes h81 (dvd_mul_of_dvd_right hd 3)
          (A := 64) (C := 31) (by clear h81 hdiv hd hexp; omega) (by decide) (by decide)
    · have hj' := hexp (show 3 ^ (j + 1) * v = 4 * w + 1 by rw [pow_succ', mul_assoc, hb])
      have hj : j = 0 := by omega
      subst j
      norm_num at hN hb
      exact shortExit_reserved_shapes h81 (dvd_mul_of_dvd_right hd 3)
        (A := 32) (C := 23) (by clear h81 hdiv hd hexp; omega) (by decide) (by decide)
  · have hd := dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 19) hdiv
    have hj := hexp hB
    interval_cases j <;> norm_num at hN hB
    · exact shortExit_reserved_shapes h81 hd (A := 48) (C := 15)
        (by rw [hN, hB]; ring) (by decide) (by decide)
    · exact shortExit_reserved_shapes h81 hd (A := 32) (C := 11)
        (by clear h81 hdiv hd hexp; omega) (by decide) (by decide)
  · exact shortExit_reserved_shapes h81 (dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 19) hdiv)
      hN (by decide) (by decide)
  · rcases hB with hb | hb
    · have hj' := hexp (show 3 ^ (j + 1) * v = 4 * w + 1 by rw [pow_succ', mul_assoc, hb])
      have hj : j = 0 := by omega
      subst j
      norm_num at hN hb
      exact shortExit_reserved_shapes h81 (dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 13) hdiv)
        (A := 24) (C := 15) (by clear h81 hdiv hexp; omega) (by decide) (by decide)
    · have hj' := hexp (show 3 ^ (j + 2) * v = 4 * w + 1 by
        rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
        rw [show 3 ^ j * 9 * v = 9 * (3 ^ j * v) by ring, hb])
      omega
  · exact shortExit_reserved_shapes h81 (dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 13) hdiv)
      hN (by decide) (by decide)
  · exact shortExit_reserved_shapes h81 (dvd_trans (by decide : (81 : ℕ) ∣ 3 ^ 13) hdiv)
      hN (by decide) (by decide)

private theorem partialFive_minusTwentyEight_outside {w : ℕ} (h128 : w % 128 = 100)
    (h81 : w % 81 = 53) : ¬ MinusFiveExtendedCovered w := by
  rintro (h | h | h | h | h)
  · exact shortExit_pairedSource_outside (Or.inl h128) (Or.inl h81) h
  · exact partialFive_reserved_outside (Or.inl h81) h
  · exact partialFive_not_shortSeven_of_residue h128 h
  · exact not_signedCycleGapTwoCovered_of_reserved (Or.inl h128) h
  · exact shortExit_residue_nonzero (A := 4) (C := 1) (Or.inl h81)
      (by decide) (by decide) (Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 81 ∣ 3 ^ 7) h))

private theorem partialFive_seven_replay {s w : ℕ} (hsp : 0 < s)
    (hw : w + 76 = 2 ^ 26 * (81 * s)) :
    shortcutStep^[26] w = 3 ^ 19 * s - 7 ∧ shortcutStep^[26] (9 * w + 2) = 3 ^ 18 * s - 5 := by
  constructor
  · rw [show w = 67108788 + 2 ^ 26 * (81 * s - 1) by omega,
      shortcutIterate_add_pow, show shortcutStep^[26] 67108788 = 14348900 by
        norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff],
      show shortcutSlope 26 67108788 = 14348907 by
        norm_num [shortcutSlope, shortcutStep, Nat.even_iff]]
    omega
  · rw [show 9 * w + 2 = 603979094 + 2 ^ 26 * (9 * (81 * s - 1)) by omega,
      shortcutIterate_add_pow, show shortcutStep^[26] 603979094 = 4782964 by
        norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff],
      show shortcutSlope 26 603979094 = 531441 by
        norm_num [shortcutSlope, shortcutStep, Nat.even_iff]]
    omega

/-- The short minus-seven departure closes through two comparisons of lower
weight, before using any of the later parity of either path. -/
theorem shortcutInvariant_gapTwo_of_minusFive_shortSevenSource {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {w : ℕ} (hc : MinusFiveShortSevenSource w)
    (hbelow : ∀ v, minusFiveExtendedWeight v < minusFiveExtendedWeight w → v % 3 = 2 →
      (P v ↔ P (9 * v + 2))) : P w ↔ P (9 * w + 2) := by
  classical
  have hW : minusFiveExtendedWeight w = 240 * w := by
    simp [minusFiveExtendedWeight, show MinusFiveExtendedCovered w from Or.inr (Or.inr (Or.inl hc))]
  obtain ⟨s, hs, hw⟩ := hc
  have hsp : 0 < s := by omega
  obtain ⟨hL, hR⟩ := partialFive_seven_replay hsp hw
  let a := 4 * (3 ^ 15 * s) - 1
  let b := 3 ^ 17 * s - 1
  have hapos : 0 < 3 ^ 15 * s := by positivity
  have haL : shortcutStep^[2] a = b := by
    rw [show a = 2 ^ 2 * (3 ^ 15 * s) - 1 by rfl, adaptive_odd_shift _ _ hapos]
    dsimp only [b]
    omega
  have haR : shortcutStep^[2] (9 * a + 2) = 3 ^ 18 * s - 5 := by
    rw [show 9 * a + 2 = 1 + 2 ^ 2 * (3 ^ 17 * s - 2) by dsimp only [a]; omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide]
    omega
  have hbL : shortcutStep^[26] w = 9 * b + 2 := by
    rw [hL]
    dsimp only [b]
    omega
  have ha_lt : a < w := by dsimp only [a]; omega
  have hb_lt : b < w := by dsimp only [b]; omega
  have hlt {v : ℕ} (hv : v < w) : minusFiveExtendedWeight v < minusFiveExtendedWeight w := by
    rw [hW]
    exact (partialFive_weight_le v).trans_lt (Nat.mul_lt_mul_of_pos_left hv (by decide))
  have ha3 : a % 3 = 2 := by dsimp only [a]; omega
  have hb3 : b % 3 = 2 := by dsimp only [b]; omega
  calc
    P w ↔ P (9 * b + 2) := shortExit_label_endpoint hp hbL
    _ ↔ P b := (hbelow b (hlt hb_lt) hb3).symm
    _ ↔ P a := (shortExit_label_endpoint hp haL).symm
    _ ↔ P (9 * a + 2) := hbelow a (hlt ha_lt) ha3
    _ ↔ P (3 ^ 18 * s - 5) := shortExit_label_endpoint hp haR
    _ ↔ P (9 * w + 2) := (shortExit_label_endpoint hp hR).symm

private theorem partialFive_seven_source {N z l : ℕ} (hdiv : (3 : ℕ) ^ 19 ∣ N)
    (hpos : 0 < N) (hmod : N % 8 ≠ 1) (hsize : N ≤ 48 * z + 15)
    (hL : shortcutStep^[l] (N - 7) = 9 * z + 2) (hR : shortcutStep^[l] (N / 3 - 5) = z) :
    ∃ w k, w < 240 * z ∧ w % 3 = 2 ∧ ¬ MinusFiveExtendedCovered w ∧
      shortcutStep^[k] w = 9 * z + 2 ∧ shortcutStep^[k] (9 * w + 2) = z := by
  obtain ⟨s, hs⟩ := hdiv
  have hsp : 0 < s := by
    by_contra! h
    have hzero : s = 0 := by omega
    simp [hzero] at hs
    omega
  let w := 2 ^ 26 * (81 * s) - 76
  have hw : w + 76 = 2 ^ 26 * (81 * s) := by dsimp only [w]; omega
  have hcost : 2 ^ 26 * (81 * s) < 5 * N := by
    simpa only [mul_assoc, hs] using Nat.mul_lt_mul_of_pos_right
      (by decide : 2 ^ 26 * 81 < 5 * 3 ^ 19) hsp
  obtain ⟨hsL, hsR⟩ := partialFive_seven_replay hsp hw
  have hR' : shortcutStep^[l] (3 ^ 18 * s - 5) = z := by
    rw [show 3 ^ 18 * s - 5 = N / 3 - 5 by omega]
    exact hR
  have h128 : w % 128 = 52 := by dsimp only [w]; omega
  have h81 : w % 81 = 5 := by dsimp only [w]; omega
  refine ⟨w, l + 26, by dsimp only [w]; omega, by omega, ?_, ?_, ?_⟩
  · rintro (h | h | h | h | h)
    · exact shortExit_pairedSource_outside (Or.inr h128) (Or.inr h81) h
    · exact partialFive_reserved_outside (Or.inr h81) h
    · exact partialFive_not_shortSeven_of_input hs hmod hw h
    · exact not_signedCycleGapTwoCovered_of_reserved (Or.inr h128) h
    · exact shortExit_residue_nonzero (A := 4) (C := 1) (Or.inr h81)
        (by decide) (by decide) (Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 81 ∣ 3 ^ 7) h))
  · rw [iterate_add_apply, hsL, ← hs, hL]
  · rw [iterate_add_apply, hsR, hR']

private theorem partialFive_ten_source {N z l : ℕ} (hdiv : (3 : ℕ) ^ 13 ∣ N)
    (hpos : 0 < N) (hsize : N ≤ 48 * z + 15)
    (hL : shortcutStep^[l] (N - 10) = 9 * z + 2) (hR : shortcutStep^[l] (N / 3 - 5) = z) :
    ∃ w k, w < 240 * z ∧ w % 3 = 2 ∧ ¬ MinusFiveExtendedCovered w ∧
      shortcutStep^[k] w = 9 * z + 2 ∧ shortcutStep^[k] (9 * w + 2) = z := by
  obtain ⟨s, hs⟩ := hdiv
  have hsp : 0 < s := by
    by_contra! h
    have hzero : s = 0 := by omega
    simp [hzero] at hs
    omega
  have hz : 0 < z := by omega
  let w := 2 ^ 15 * (81 * s) - 28
  have hcost : 2 ^ 15 * (81 * s) < 2 * N := by
    simpa only [mul_assoc, hs] using Nat.mul_lt_mul_of_pos_right
      (by decide : 2 ^ 15 * 81 < 2 * 3 ^ 13) hsp
  have hsL : shortcutStep^[15] w = N - 10 := by
    rw [show w = 32740 + 2 ^ 15 * (81 * s - 1) by dsimp only [w]; omega,
      shortcutIterate_add_pow, show shortcutStep^[15] 32740 = 19673 by
        norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff],
      show shortcutSlope 15 32740 = 19683 by
        norm_num [shortcutSlope, shortcutStep, Nat.even_iff], hs]
    omega
  have hsR : shortcutStep^[15] (9 * w + 2) = N / 3 - 5 := by
    rw [show 9 * w + 2 = 294662 + 2 ^ 15 * (9 * (81 * s - 1)) by dsimp only [w]; omega,
      shortcutIterate_add_pow, show shortcutStep^[15] 294662 = 6556 by
        norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff],
      show shortcutSlope 15 294662 = 729 by
        norm_num [shortcutSlope, shortcutStep, Nat.even_iff], hs]
    omega
  have h128 : w % 128 = 100 := by dsimp only [w]; omega
  have h81 : w % 81 = 53 := by dsimp only [w]; omega
  refine ⟨w, l + 15, by dsimp only [w]; omega, by omega, ?_, ?_, ?_⟩
  · exact partialFive_minusTwentyEight_outside h128 h81
  · rw [iterate_add_apply, hsL, hL]
  · rw [iterate_add_apply, hsR, hR]

private theorem partialFive_smallerSource {z : ℕ}
    (h : MinusFivePartialExitComparison z) :
    ∃ w k, w < 240 * z ∧ w % 3 = 2 ∧ ¬ MinusFiveExtendedCovered w ∧
      shortcutStep^[k] w = 9 * z + 2 ∧ shortcutStep^[k] (9 * w + 2) = z := by
  cases h with
  | sevenOneHalving N j v hdiv hN hB =>
    have hpow := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
    have hN' : N = 5 + 8 * (2 ^ j * v) := by
      rw [hN, pow_add, show (2 : ℕ) ^ j * 2 ^ 3 * v = 8 * (2 ^ j * v) by ring]
    have hsize : N ≤ 48 * z + 15 := by
      clear hdiv hN
      rcases hB with hb | hb <;> omega
    have hmod : N % 8 ≠ 1 := by clear hdiv hN hB hpow hsize; omega
    have h3 := dvd_trans (by decide : (3 : ℕ) ∣ 3 ^ 19) hdiv
    obtain ⟨hL, hR⟩ := partialFive_seven_one h3 hN hB
    exact partialFive_seven_source hdiv (by rw [hN']; positivity) hmod hsize hL hR
  | sevenTwoHalvings N j v hdiv hN hB =>
    have hpow := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
    have hN' : N = 3 + 12 * (2 ^ j * v) := by
      rw [hN, pow_add, show 3 * (2 ^ j * 2 ^ 2 * v) = 12 * (2 ^ j * v) by ring]
    have hsize : N ≤ 48 * z + 15 := by clear hdiv hN; omega
    have hmod : N % 8 ≠ 1 := by clear hdiv hN hB hpow hsize; omega
    obtain ⟨hL, hR⟩ := partialFive_seven_two hN hB
    exact partialFive_seven_source hdiv (by rw [hN']; positivity) hmod hsize hL hR
  | sevenThreeHalvings N hdiv hN =>
    have hmod : N % 8 ≠ 1 := by clear hdiv; omega
    obtain ⟨hL, hR⟩ := partialFive_seven_three hN
    exact partialFive_seven_source hdiv (by rw [hN]; positivity) hmod (by omega) hL hR
  | tenNoHalving N j v hdiv hN hB =>
    have hpow := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
    have hsize : N ≤ 48 * z + 15 := by
      clear hdiv
      rcases hB with hb | hb <;> omega
    obtain ⟨hL, hR⟩ := partialFive_ten_zero hN hB
    exact partialFive_ten_source hdiv (by rw [hN]; positivity) hsize hL hR
  | tenOneHalving N hdiv hN =>
    have h3 := dvd_trans (by decide : (3 : ℕ) ∣ 3 ^ 13) hdiv
    obtain ⟨hL, hR⟩ := partialFive_ten_one hN h3
    exact partialFive_ten_source hdiv (by rw [hN]; positivity) (by omega) hL hR
  | tenAtLeastTwoHalvings N hdiv hN =>
    obtain ⟨hL, hR⟩ := partialFive_ten_two hN
    exact partialFive_ten_source hdiv (by rw [hN]; positivity) (by omega) hL hR

/-- A partial-period exit returns to one admissible comparison with strictly
smaller extended weight, independently of the later runs. -/
theorem shortcut_gapTwo_minusFive_partialExit_smallerComparison {z : ℕ}
    (h : MinusFivePartialExitComparison z) :
    ∃ w k, minusFiveExtendedWeight w < minusFiveExtendedWeight z ∧ w % 3 = 2 ∧
      shortcutStep^[k] w = 9 * z + 2 ∧ shortcutStep^[k] (9 * w + 2) = z := by
  classical
  have hW : minusFiveExtendedWeight z = 240 * z := by
    simp [minusFiveExtendedWeight, show MinusFiveExtendedCovered z from Or.inr (Or.inl h)]
  obtain ⟨w, k, hw, hw3, hout, hL, hR⟩ := partialFive_smallerSource h
  have hwW : minusFiveExtendedWeight w = w := by simp [minusFiveExtendedWeight, hout]
  exact ⟨w, k, by rwa [hW, hwW], hw3, hL, hR⟩

/-- Both sets of exits and the earlier comparisons descend in the same order. -/
theorem shortcutInvariant_gapTwo_of_minusFive_extendedComplement {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hrest : ∀ z, z % 3 = 2 → ¬ MinusFiveExtendedCovered z →
      (∀ w, minusFiveExtendedWeight w < minusFiveExtendedWeight z → w % 3 = 2 →
        (P w ↔ P (9 * w + 2))) → (P z ↔ P (9 * z + 2))) :
    ∀ z, z % 3 = 2 ∨ MinusFivePartialExitComparison z → (P z ↔ P (9 * z + 2)) := by
  classical
  have all : ∀ k z, minusFiveExtendedWeight z = k → z % 3 = 2 → (P z ↔ P (9 * z + 2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hw hz
      have hbelow (w : ℕ) (hlt : minusFiveExtendedWeight w < minusFiveExtendedWeight z)
          (hw3 : w % 3 = 2) : P w ↔ P (9 * w + 2) :=
        ih _ (hw ▸ hlt) w rfl hw3
      by_cases hc : MinusFiveExtendedCovered z
      · have hW : minusFiveExtendedWeight z = 240 * z := by simp [minusFiveExtendedWeight, hc]
        have hnum (w : ℕ) (hw : w < z) (hw3 : w % 3 = 2) : P w ↔ P (9 * w + 2) := by
          apply hbelow w _ hw3
          rw [hW]
          exact (partialFive_weight_le w).trans_lt (Nat.mul_lt_mul_of_pos_left hw (by decide))
        rcases hc with hc | hc | hc | hc | hc
        · apply shortExit_coveredStep hp hz hc
          · exact hnum
          · intro w hw hw3 h128 h81
            have hout := partialFive_minusTwentyEight_outside h128 h81
            have hWw : minusFiveExtendedWeight w = w := by simp [minusFiveExtendedWeight, hout]
            apply hbelow w _ hw3
            rw [hW, hWw]
            omega
        · obtain ⟨w, l, hlt, hw3, hL, hR⟩ := shortcut_gapTwo_minusFive_partialExit_smallerComparison hc
          exact (shortExit_label_endpoint hp hR).symm.trans
            ((hbelow w hlt hw3).symm.trans (shortExit_label_endpoint hp hL))
        · exact shortcutInvariant_gapTwo_of_minusFive_shortSevenSource hp hc hbelow
        · exact shortcutInvariant_gapTwo_of_signedCycleProgression hp hz hc hnum
        · exact shortcutInvariant_gapTwo_of_quarterCycleReturn hp hc hnum
      · exact hrest z hz hc hbelow
  intro z hz
  rcases hz with hz | hz
  · exact all _ z rfl hz
  · obtain ⟨w, l, _, hw3, hL, hR⟩ := shortcut_gapTwo_minusFive_partialExit_smallerComparison hz
    exact (shortExit_label_endpoint hp hR).symm.trans
      ((all _ w rfl hw3).symm.trans (shortExit_label_endpoint hp hL))

/-- The remaining weighted comparisons after all these returns imply Collatz. -/
theorem collatz_of_gapTwo_minusFive_extendedComplement
    (hrest : ∀ z, z % 3 = 2 → ¬ MinusFiveExtendedCovered z →
      (∀ w, minusFiveExtendedWeight w < minusFiveExtendedWeight z → w % 3 = 2 →
        (ReachesOne w ↔ ReachesOne (9 * w + 2))) → (ReachesOne z ↔ ReachesOne (9 * z + 2)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  have hall := shortcutInvariant_gapTwo_of_minusFive_extendedComplement hp hrest
  exact collatz_of_shallowDyadicGapTwo (fun z hz _ => hall z (Or.inl hz)) n hn

#print axioms signedFive_threeHalving_checkpoints
#print axioms signedFive_threeHalving_smallerVisitor
#print axioms signedFive_oneOddResidual_upperAtLeastTwo_checkpoints
#print axioms signedFive_oneOddResidual_upperAtLeastTwo_smallerVisitor
#print axioms signedFive_twoOddResidual_upperHalving_smallerVisitor
#print axioms signedFive_twoOddResidual_followingRun_smallerVisitor
#print axioms signedFive_twoOddResidual_ternary_smallerVisitor
#print axioms shortcut_gapTwo_minusFive_shortExit_smallerComparison
#print axioms shortcutInvariant_gapTwo_of_minusFive_weightedComplement
#print axioms collatz_of_gapTwo_minusFive_weightedComplement
#print axioms signedFive_twoHalvingSingleOdd_smallerVisitor
#print axioms shortcutInvariant_gapTwo_of_minusFive_shortSevenSource
#print axioms shortcut_gapTwo_minusFive_partialExit_smallerComparison
#print axioms shortcutInvariant_gapTwo_of_minusFive_extendedComplement
#print axioms collatz_of_gapTwo_minusFive_extendedComplement
#print axioms shortcutInvariant_adjacent_of_quarterPrecisionFour
#print axioms shortcutInvariant_gapTwo_of_quarterCycleReturn

end CollatzConjecture
