import Collatz.Community.Ledger.HV18RunLegality

/-! # End point equation of run words and the tail regime of the survival bound (HV18)

`path_word_iff`: a path along `word a r` from `2^a m` to `u` exists exactly when
`2 ^ dcost r * u = 3 ^ (a + tcost r) * m + bcoef r`.

`tail_regime`: if the end point is at least `3^e`, the constant term is at most half
of `2^(dcost r) 3^e`, and `16 * 3^(4 (a + tcost r)) ≤ 2^(dcost r + a + c) * 3^(4e)`,
then `2^(3 dcost r) ≤ 2^(a+c) m^4`.  The two-run and three-run statements asked for
by the B12/B13 cards are instances (`e` the length of the final A-run).
This proves the B12/B13 inequality only on the stated regime; the complementary
region is open, and no survival constant is proved here.
-/

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds
open ExplicitSurvivalReduction

/-- Forward end point equation of a run body. -/
theorem path_body_eq {r : List (ℕ × ℕ)} {x u : ℕ} (h : Path (body r) x u) :
    2 ^ dcost r * u = 3 ^ tcost r * x + bcoef r := by
  induction r generalizing x with
  | nil => cases h; simp [dcost, tcost, bcoef]
  | cons z r ih =>
    rcases z with ⟨b, c⟩
    obtain ⟨v, hb, hrest⟩ := path_append_split (show Path
      (List.replicate b B ++ (List.replicate c A ++ body r)) x u by
      simpa only [body, List.append_assoc] using h)
    obtain ⟨y, ha, hr⟩ := path_append_split hrest
    have hB := path_B_run_eq hb
    have hA := path_A_run_eq ha
    have hR := @ih y hr
    have h89 : (8 : ℕ) ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have h8 : (2 : ℕ) ^ (3 * b) = 8 ^ b := by rw [pow_mul]; norm_num
    have h9 : (3 : ℕ) ^ (2 * b) = 9 ^ b := by rw [pow_mul]; norm_num
    have e1 : (2 : ℕ) ^ (3 * b + c + dcost r) = 8 ^ b * (2 ^ c * 2 ^ dcost r) := by
      rw [← h8]; ring
    have e2 : (3 : ℕ) ^ (2 * b + c + tcost r) = 9 ^ b * (3 ^ c * 3 ^ tcost r) := by
      rw [← h9]; ring
    have e3 : (3 : ℕ) ^ (c + tcost r) = 3 ^ c * 3 ^ tcost r := pow_add 3 c (tcost r)
    have e4 : (2 : ℕ) ^ (3 * b + c) = 8 ^ b * 2 ^ c := by rw [← h8]; ring
    simp only [dcost, tcost, bcoef]
    rw [e1, e2, e3, e4]
    obtain ⟨E, hE⟩ : ∃ E, 9 ^ b - 8 ^ b = E := ⟨_, rfl⟩
    rw [hE]
    have hQ : 9 ^ b = E + 8 ^ b := by omega
    rw [hQ] at hB ⊢
    have m1 : 2 ^ dcost r * u * (8 ^ b * 2 ^ c) =
        (3 ^ tcost r * y + bcoef r) * (8 ^ b * 2 ^ c) := by rw [hR]
    have m2 : 2 ^ c * y * (8 ^ b * 3 ^ tcost r) = 3 ^ c * v * (8 ^ b * 3 ^ tcost r) := by
      rw [hA]
    have m3 : 8 ^ b * (v + 1) * (3 ^ c * 3 ^ tcost r) =
        (E + 8 ^ b) * (x + 1) * (3 ^ c * 3 ^ tcost r) := by rw [hB]
    linarith [m1, m2, m3]

/-- Forward end point equation of a run word. -/
theorem path_word_eq {a : ℕ} {r : List (ℕ × ℕ)} {m u : ℕ}
    (h : Path (word a r) (2 ^ a * m) u) :
    2 ^ dcost r * u = 3 ^ (a + tcost r) * m + bcoef r := by
  have h' : Path (List.replicate a A ++ body r) (2 ^ a * m) u := h
  obtain ⟨v, ha, hr⟩ := path_append_split h'
  have hA := path_A_run_eq ha
  have hv : v = 3 ^ a * m := by
    have h2 : 0 < 2 ^ a := pow_pos (by norm_num) a
    apply Nat.eq_of_mul_eq_mul_left h2
    rw [hA]; ring
  have hR := path_body_eq hr
  rw [hv] at hR
  rw [hR]; ring

/-- Exact description of the paths along a run word from `2^a m`. -/
theorem path_word_iff (a : ℕ) (r : List (ℕ × ℕ)) (m u : ℕ) :
    Path (word a r) (2 ^ a * m) u ↔
      2 ^ dcost r * u = 3 ^ (a + tcost r) * m + bcoef r :=
  ⟨path_word_eq, word_family_eq a r m u⟩

/-- **Tail regime.** -/
theorem tail_regime {a m u e c : ℕ} {r : List (ℕ × ℕ)}
    (hP : Path (word a r) (2 ^ a * m) u) (he : 3 ^ e ≤ u)
    (h1 : 2 * bcoef r ≤ 2 ^ dcost r * 3 ^ e)
    (h2 : 16 * 3 ^ (4 * (a + tcost r)) ≤ 2 ^ (dcost r + a + c) * 3 ^ (4 * e)) :
    2 ^ (3 * dcost r) ≤ 2 ^ (a + c) * m ^ 4 := by
  have hEq := path_word_eq hP
  have h3 : 2 ^ dcost r * 3 ^ e ≤ 2 ^ dcost r * u := Nat.mul_le_mul_left _ he
  have hA : 2 ^ dcost r * 3 ^ e ≤ 2 * (3 ^ (a + tcost r) * m) := by linarith
  have hB : (2 ^ dcost r * 3 ^ e) ^ 4 ≤ (2 * (3 ^ (a + tcost r) * m)) ^ 4 :=
    Nat.pow_le_pow_left hA 4
  have hC : (2 ^ dcost r * 3 ^ (4 * e)) * 2 ^ (3 * dcost r)
      ≤ (2 ^ dcost r * 3 ^ (4 * e)) * (2 ^ (a + c) * m ^ 4) := by
    calc (2 ^ dcost r * 3 ^ (4 * e)) * 2 ^ (3 * dcost r)
        = (2 ^ dcost r * 3 ^ e) ^ 4 := by ring
      _ ≤ (2 * (3 ^ (a + tcost r) * m)) ^ 4 := hB
      _ = (16 * 3 ^ (4 * (a + tcost r))) * m ^ 4 := by ring
      _ ≤ (2 ^ (dcost r + a + c) * 3 ^ (4 * e)) * m ^ 4 := Nat.mul_le_mul_right _ h2
      _ = (2 ^ dcost r * 3 ^ (4 * e)) * (2 ^ (a + c) * m ^ 4) := by ring
  exact Nat.le_of_mul_le_mul_left hC (by positivity)

/-- The trivial regime: a short word needs no arithmetic. -/
theorem trivial_regime {a q c m : ℕ} (hm : 0 < m) (h : 3 * q ≤ a + c) :
    2 ^ (3 * q) ≤ 2 ^ (a + c) * m ^ 4 := by
  have h1 : (2 : ℕ) ^ (3 * q) ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) h
  have h2 : 1 ≤ m ^ 4 := Nat.succ_le_of_lt (pow_pos hm 4)
  calc 2 ^ (3 * q) ≤ 2 ^ (a + c) := h1
    _ = 2 ^ (a + c) * 1 := by ring
    _ ≤ 2 ^ (a + c) * m ^ 4 := Nat.mul_le_mul_left _ h2

/-- If `3^e` divides the constant term and the leading coefficient of the end point
equation, the end point of a path from a positive source is at least `3^e`. -/
theorem end_point_ge_of_coeff {a m u e N : ℕ} {r : List (ℕ × ℕ)} (hm : 0 < m)
    (hP : Path (word a r) (2 ^ a * m) u)
    (hN : 3 ^ (a + tcost r) * m + bcoef r = 3 ^ e * N) : 3 ^ e ≤ u := by
  have hEq := path_word_eq hP
  rw [hN] at hEq
  have hdvd : 3 ^ e ∣ 2 ^ dcost r * u := ⟨N, hEq⟩
  have hcop : Nat.Coprime (3 ^ e) (2 ^ dcost r) :=
    Nat.Coprime.pow e (dcost r) (by decide : Nat.Coprime 3 2)
  have hu : 3 ^ e ∣ u := hcop.dvd_of_dvd_mul_left hdvd
  have hpos : 0 < u := lt_of_lt_of_le (by positivity) (path_le hP)
  exact Nat.le_of_dvd hpos hu

theorem two_run_bcoef (b c d e : ℕ) :
    bcoef [(b, c), (d, e)] =
      3 ^ e * (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d)) := by
  simp only [tcost, bcoef]
  ring

theorem two_run_tcost (b c d e : ℕ) :
    tcost [(b, c), (d, e)] = 2 * b + c + 2 * d + e := by
  simp only [tcost]; omega

/-- Tail regime of B12 (two runs, long final A-run), in the notation of the card:
`q = 3b+c+3d+e`, `L = 3^(a+2b+c+2d)`, `C = 3^(c+2d)(9^b-8^b) + 2^(3b+c)(9^d-8^d)`. -/
theorem tail_regime_two_runs {a b c d e m u : ℕ} (hm : 0 < m)
    (hP : Path (word a [(b, c), (d, e)]) (2 ^ a * m) u)
    (hC : 2 * (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))
      ≤ 2 ^ (3 * b + c + 3 * d + e))
    (hL : 3 ^ (4 * (a + 2 * b + c + 2 * d)) ≤ 2 ^ (3 * b + c + 3 * d + e + a + 236)) :
    2 ^ (3 * (3 * b + c + 3 * d + e)) ≤ 2 ^ (a + 240) * m ^ 4 := by
  have he : 3 ^ e ≤ u := end_point_ge_of_coeff hm hP (two_run_coeff a b c d e m)
  have h1 : 2 * bcoef [(b, c), (d, e)] ≤ 2 ^ dcost [(b, c), (d, e)] * 3 ^ e := by
    rw [two_run_bcoef, two_run_dcost]
    calc 2 * (3 ^ e * (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d)))
        = (2 * (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))) * 3 ^ e := by
          ring
      _ ≤ 2 ^ (3 * b + c + 3 * d + e) * 3 ^ e := Nat.mul_le_mul_right _ hC
  have h2 : 16 * 3 ^ (4 * (a + tcost [(b, c), (d, e)])) ≤
      2 ^ (dcost [(b, c), (d, e)] + a + 240) * 3 ^ (4 * e) := by
    rw [two_run_tcost, two_run_dcost]
    calc 16 * 3 ^ (4 * (a + (2 * b + c + 2 * d + e)))
        = 16 * 3 ^ (4 * (a + 2 * b + c + 2 * d)) * 3 ^ (4 * e) := by ring
      _ ≤ 16 * 2 ^ (3 * b + c + 3 * d + e + a + 236) * 3 ^ (4 * e) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
      _ = 2 ^ (3 * b + c + 3 * d + e + a + 240) * 3 ^ (4 * e) := by ring
  have hh := tail_regime hP he h1 h2
  rwa [two_run_dcost] at hh

/-- The same in the form of the B12 target for the actual word. -/
theorem tail_regime_two_runs_cost {a b c d e m u : ℕ} (hm : 0 < m)
    (hP : Path (word a [(b, c), (d, e)]) (2 ^ a * m) u)
    (hC : 2 * (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))
      ≤ 2 ^ (3 * b + c + 3 * d + e))
    (hL : 3 ^ (4 * (a + 2 * b + c + 2 * d)) ≤ 2 ^ (3 * b + c + 3 * d + e + a + 236)) :
    2 ^ (3 * binaryCost (word a [(b, c), (d, e)])) ≤ 2 ^ 240 * (2 ^ a * m) ^ 4 := by
  have hh := tail_regime_two_runs hm hP hC hL
  rw [two_run_binaryCost]
  calc 2 ^ (3 * (a + (3 * b + c + 3 * d + e)))
      = 2 ^ (3 * a) * 2 ^ (3 * (3 * b + c + 3 * d + e)) := by ring
    _ ≤ 2 ^ (3 * a) * (2 ^ (a + 240) * m ^ 4) := Nat.mul_le_mul_left _ hh
    _ = 2 ^ 240 * (2 ^ a * m) ^ 4 := by ring

theorem three_run_bcoef (b1 c1 b2 c2 b3 e : ℕ) :
    bcoef [(b1, c1), (b2, c2), (b3, e)] =
      3 ^ e * (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3)) := by
  simp only [tcost, bcoef]
  ring

theorem three_run_tcost (b1 c1 b2 c2 b3 e : ℕ) :
    tcost [(b1, c1), (b2, c2), (b3, e)] = 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3 + e := by
  simp only [tcost]; omega

/-- Tail regime of B13 (three runs, long final A-run), in the notation of the card. -/
theorem tail_regime_three_runs {a b1 c1 b2 c2 b3 e m u : ℕ} (hm : 0 < m)
    (hP : Path (word a [(b1, c1), (b2, c2), (b3, e)]) (2 ^ a * m) u)
    (hC : 2 * (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))
      ≤ 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e))
    (hL : 3 ^ (4 * (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3)) ≤
      2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e + a + 476)) :
    2 ^ (3 * (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e)) ≤ 2 ^ (a + 480) * m ^ 4 := by
  have he : 3 ^ e ≤ u :=
    end_point_ge_of_coeff hm hP (three_run_coeff a b1 c1 b2 c2 b3 e m)
  have h1 : 2 * bcoef [(b1, c1), (b2, c2), (b3, e)] ≤
      2 ^ dcost [(b1, c1), (b2, c2), (b3, e)] * 3 ^ e := by
    rw [three_run_bcoef, three_run_dcost]
    calc 2 * (3 ^ e * (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3)))
        = (2 * (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))) * 3 ^ e := by ring
      _ ≤ 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e) * 3 ^ e :=
          Nat.mul_le_mul_right _ hC
  have h2 : 16 * 3 ^ (4 * (a + tcost [(b1, c1), (b2, c2), (b3, e)])) ≤
      2 ^ (dcost [(b1, c1), (b2, c2), (b3, e)] + a + 480) * 3 ^ (4 * e) := by
    rw [three_run_tcost, three_run_dcost]
    calc 16 * 3 ^ (4 * (a + (2 * b1 + c1 + 2 * b2 + c2 + 2 * b3 + e)))
        = 16 * 3 ^ (4 * (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3)) * 3 ^ (4 * e) := by ring
      _ ≤ 16 * 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e + a + 476) * 3 ^ (4 * e) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
      _ = 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e + a + 480) * 3 ^ (4 * e) := by ring
  have hh := tail_regime hP he h1 h2
  rwa [three_run_dcost] at hh

/-- The same in the form of the B13 target for the actual word. -/
theorem tail_regime_three_runs_cost {a b1 c1 b2 c2 b3 e m u : ℕ} (hm : 0 < m)
    (hP : Path (word a [(b1, c1), (b2, c2), (b3, e)]) (2 ^ a * m) u)
    (hC : 2 * (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))
      ≤ 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e))
    (hL : 3 ^ (4 * (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3)) ≤
      2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e + a + 476)) :
    2 ^ (3 * binaryCost (word a [(b1, c1), (b2, c2), (b3, e)])) ≤
      2 ^ 480 * (2 ^ a * m) ^ 4 := by
  have hh := tail_regime_three_runs hm hP hC hL
  rw [three_run_binaryCost]
  calc 2 ^ (3 * (a + (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e)))
      = 2 ^ (3 * a) * 2 ^ (3 * (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e)) := by ring
    _ ≤ 2 ^ (3 * a) * (2 ^ (a + 480) * m ^ 4) := Nat.mul_le_mul_left _ hh
    _ = 2 ^ 480 * (2 ^ a * m) ^ 4 := by ring

#print axioms path_word_iff
#print axioms tail_regime
#print axioms tail_regime_two_runs
#print axioms tail_regime_two_runs_cost
#print axioms tail_regime_three_runs
#print axioms tail_regime_three_runs_cost

end CollatzConjecture.HV18RunCarry
