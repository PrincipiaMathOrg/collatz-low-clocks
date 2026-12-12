import Collatz.Ledger.ShortcutOddCountMoment

/-!
# A finite deadline obstruction for the two binary tower arms

The lower arm reaches 1 with arbitrarily strong coefficient decrease.
The upper arm has no coefficient decrease within the stated finite deadline.
The witness takes its Mersenne climb from Principia note n-a075dd914d and
then follows the parity of the positive cycle (2,1) for a dyadic block.
-/

namespace CollatzConjecture.FiniteTowerDeadline

open Function

private theorem iterate_append (i j n : ℕ) :
    shortcutStep^[i + j] n = shortcutStep^[j] (shortcutStep^[i] n) := by
  rw [Nat.add_comm, iterate_add_apply]

-- Split the count using the slope product, with no orbit-matching import.
private theorem count_append (i j n : ℕ) :
    shortcutOddCount (i + j) n =
      shortcutOddCount i n + shortcutOddCount j (shortcutStep^[i] n) := by
  apply Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ))
  simpa only [shortcutSlope_eq_three_pow, pow_add] using shortcutSlope_add i j n

private theorem count_mono {i j n : ℕ} (h : i ≤ j) :
    shortcutOddCount i n ≤ shortcutOddCount j n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_append]
  omega

private theorem step_double (a : ℕ) : shortcutStep (2 * a) = a := by
  have he : Even (2 * a) := ⟨a, by omega⟩
  simp only [shortcutStep, ite_eq_left he]
  omega

private theorem step_double_sub_one {a : ℕ} (ha : 0 < a) :
    ¬ Even (2 * a - 1) ∧ shortcutStep (2 * a - 1) = 3 * a - 1 := by
  have ho : ¬ Even (2 * a - 1) := by rw [Nat.even_iff]; omega
  refine ⟨ho, ?_⟩
  simp only [shortcutStep, ite_eq_right ho]
  omega

private theorem all_odd_block (n : ℕ) {a : ℕ} (ha : 0 < a) :
    shortcutStep^[n] (a * 2 ^ n - 1) = a * 3 ^ n - 1 ∧
      shortcutOddCount n (a * 2 ^ n - 1) = n := by
  induction n generalizing a with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
      rw [show a * 2 ^ (n + 1) - 1 = 2 * (a * 2 ^ n) - 1 by rw [pow_succ]; ac_rfl]
      obtain ⟨ho, hs⟩ := step_double_sub_one (a := a * 2 ^ n) (by positivity)
      have hm : 3 * (a * 2 ^ n) - 1 = (3 * a) * 2 ^ n - 1 := by rw [Nat.mul_assoc]
      rw [iterate_succ_apply, shortcutOddCount, ite_eq_right ho, hs, hm]
      obtain ⟨hi, hc⟩ := ih (a := 3 * a) (by omega)
      rw [hi, hc, pow_succ]
      exact ⟨by ac_rfl, rfl⟩

private theorem halving_block (n : ℕ) : shortcutStep^[n] (2 ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', iterate_succ_apply, step_double, ih]

private theorem cycle_block (n z : ℕ) (hz : z = 1 ∨ z = 2) :
    shortcutStep^[2 * n] z = z ∧ shortcutOddCount (2 * n) z = n := by
  have hstep : shortcutStep^[2] z = z := by
    rcases hz with rfl | rfl <;> decide
  have hcount : shortcutOddCount 2 z = 1 := by
    rcases hz with rfl | rfl <;> decide
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_append, count_append, hstep, hcount]
      exact ⟨ih.1, by omega⟩

private theorem lower_reaches_one {t u : ℕ} (hu : 0 < u)
    (h : 243 * u + 1 = 8 * 2 ^ t) :
    shortcutStep^[t + 7] (16 * u - 1) = 1 := by
  have h4 : shortcutStep^[4] (16 * u - 1) = 81 * u - 1 := by
    simpa only [show (2 : ℕ)^4 = 16 by decide, show (3 : ℕ)^4 = 81 by decide,
      Nat.mul_comm] using (all_odd_block 4 hu).1
  let q := (81 * u - 1) / 4
  have hq : 81 * u - 1 = 2 * (2 * q) := by dsimp [q]; omega
  have hq_eq : 3 * q + 1 = 2 * 2 ^ t := by omega
  have hq_odd : ¬ Even q := by rw [Nat.even_iff]; omega
  have hstep : shortcutStep q = 2 ^ t := by
    simp only [shortcutStep, ite_eq_right hq_odd, hq_eq]
    omega
  have h3 : shortcutStep^[3] (81 * u - 1) = 2 ^ t := by
    rw [hq]
    change shortcutStep (shortcutStep (shortcutStep (2 * (2 * q)))) = _
    rw [step_double, step_double, hstep]
  rw [show t + 7 = (4 + 3) + t by omega, iterate_append, iterate_append, h4, h3]
  exact halving_block t

private theorem upper_climb {t u : ℕ} (hu : 0 < u) (h : 243 * u + 1 = 8 * 2 ^ t) :
    shortcutStep^[t + 8] (32 * u - 1) = 3 ^ (t + 2) - 1 ∧
      shortcutOddCount (t + 8) (32 * u - 1) = t + 7 := by
  have hh : shortcutStep^[5] (32 * u - 1) = 243 * u - 1 ∧
      shortcutOddCount 5 (32 * u - 1) = 5 := by
    simpa only [show (2 : ℕ)^5 = 32 by decide, show (3 : ℕ)^5 = 243 by decide,
      Nat.mul_comm] using all_odd_block 5 hu
  let v := 2 ^ (t + 2) - 1
  have hv : 243 * u - 1 = 2 * v := by
    dsimp [v]
    rw [pow_add]
    norm_num only [show (2 : ℕ)^2 = 4 by decide]
    omega
  have hc : shortcutStep^[t + 2] v = 3 ^ (t + 2) - 1 ∧
      shortcutOddCount (t + 2) v = t + 2 := by
    simpa only [one_mul] using all_odd_block (t + 2) (a := 1) (by decide)
  have he : Even (2 * v) := ⟨v, by omega⟩
  rw [show t + 8 = 5 + ((t + 2) + 1) by omega, iterate_append, count_append, hh.1, hh.2,
    hv, iterate_succ_apply, shortcutOddCount, step_double, ite_eq_left he, hc.1, hc.2]
  omega

private theorem pow_lift (a L : ℕ) (ha : ∃ c, a = 1 + 2 * c) :
    ∃ c, a ^ (2 ^ L) = 1 + 2 ^ (L + 1) * c := by
  induction L with
  | zero => simpa using ha
  | succ L ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 2 ^ L * c * c, ?_⟩
      rw [pow_succ (2 : ℕ) L, pow_mul, hc, pow_succ (2 : ℕ) (L + 1),
        pow_succ (2 : ℕ) L]
      ring

private theorem witness_parameters (L : ℕ) :
    ∃ t u : ℕ, 2 * L ≤ t ∧ 0 < u ∧ 243 * u + 1 = 8 * 2 ^ t ∧
      Nat.ModEq (2 ^ L) (3 ^ (t + 2) - 1) 2 := by
  let w := 2 * 81 ^ (2 ^ L)
  have hw : 2 * L + 3 ≤ w := by
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have hw' : 2 ^ L < (81 : ℕ) ^ (2 ^ L) := Nat.lt_pow_self (by decide)
    dsimp only [w]
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ w by omega)
  have hwdvd : 162 ∣ w := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero L (by decide : (2 : ℕ) ≠ 0))
    refine ⟨81 ^ q, ?_⟩
    dsimp only [w]
    rw [hq, pow_succ', ← Nat.mul_assoc]
  have h2 : Nat.ModEq 243 (2 ^ w) 1 := by
    obtain ⟨d, hd⟩ := hwdvd
    rw [hd, pow_mul]
    simpa only [one_pow] using
      (show Nat.ModEq 243 (2 ^ 162) 1 by decide).pow d
  obtain ⟨u, hu⟩ := h2.symm.dvd'
  have hpow : (2 : ℕ) ^ w = 8 * 2 ^ t := by
    rw [ht, pow_add]
    rfl
  obtain ⟨c, hc⟩ := pow_lift 81 L ⟨40, rfl⟩
  have ht2 : t + 2 = 1 + 2 ^ L * (4 * c) := by
    have he : w = 2 + 2 ^ L * (4 * c) := by
      dsimp only [w]
      rw [hc, pow_succ]
      ring
    omega
  obtain ⟨d, hd⟩ := pow_lift 3 L ⟨1, rfl⟩
  have hm : Nat.ModEq (2 ^ L) (3 ^ (2 ^ L)) 1 := by
    rw [hd, pow_succ, show 1 + 2 ^ L * 2 * d = 2 ^ L * (2 * d) + 1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have hm' : Nat.ModEq (2 ^ L) (3 ^ (t + 2)) 3 := by
    rw [ht2, pow_add, pow_mul, pow_one]
    simpa only [one_pow, mul_one] using (hm.pow (4 * c)).mul_left 3
  have hp : 0 < (2 : ℕ) ^ t := by positivity
  refine ⟨t, u, by omega, by omega, by omega, ?_⟩
  exact hm'.sub_right (Nat.one_le_pow _ _ (by decide)) (by decide)

private theorem excess_bound {o e : ℕ} (h : 2 * e ≤ o) :
    (2 : ℕ) ^ (o + e) ≤ 3 ^ o := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    2 ^ (2 * e + d + e) = (2 ^ 3) ^ e * 2 ^ d := by
      rw [show 2 * e + d + e = 3 * e + d by omega, pow_add, pow_mul]
    _ ≤ (3 ^ 2) ^ e * 3 ^ d :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) e) (Nat.pow_le_pow_left (by decide) d)
    _ = 3 ^ (2 * e + d) := by rw [pow_add, pow_mul]

private theorem budget_bound (B : ℕ) :
    (2 : ℕ) ^ B * 3 ^ (3 * (B + 1)) < 4 ^ (3 * (B + 1)) := by
  calc
    2 ^ B * 3 ^ (3 * (B + 1)) < 2 ^ (B + 1) * 3 ^ (3 * (B + 1)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by positivity)
    _ = (2 * 3 ^ 3) ^ (B + 1) := by rw [pow_mul, mul_pow]
    _ ≤ 4 ^ (3 * (B + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

/-- Arbitrary lower-arm slack can coexist with an upper-arm slope at least
2^j at every clock j with 2^j ≤ 2^B * 3^k. -/
theorem exists_finite_tower_deadline (B : ℕ) :
    ∃ u k : ℕ, 0 < u ∧ B < k ∧
      shortcutStep^[k] (16 * u - 1) = 1 ∧
      2 ^ B * (16 * u - 1) * shortcutSlope k (16 * u - 1) < 2 ^ k ∧
      ∀ j : ℕ, 2 ^ j ≤ 2 ^ B * 3 ^ k → 2 ^ j ≤ shortcutSlope j (32 * u - 1) := by
  let r := 3 * (B + 1)
  let s := 16 * (B + 1)
  obtain ⟨t, u, ht, hu, heq, hmod⟩ := witness_parameters (2 * s)
  let x := 16 * u - 1
  let y := 32 * u - 1
  let k := t + 7 + 2 * r
  have hreach : shortcutStep^[t + 7] x = 1 := lower_reaches_one hu heq
  have hcycle := cycle_block r 1 (Or.inl rfl)
  have hlow : x * shortcutSlope (t + 7) x ≤ 2 ^ (t + 7) := by
    simpa only [hreach, mul_one, Nat.mul_comm] using shortcutSlope_mul_le_shortcutIterate (t + 7) x
  refine ⟨u, k, hu, by dsimp [k, r]; dsimp [s] at ht; omega, ?_, ?_, ?_⟩
  · change shortcutStep^[t + 7 + 2 * r] x = 1
    rw [iterate_append, hreach, hcycle.1]
  · change 2 ^ B * x * shortcutSlope (t + 7 + 2 * r) x < 2 ^ (t + 7 + 2 * r)
    rw [shortcutSlope_add, hreach, shortcutSlope_eq_three_pow (2 * r), hcycle.2,
      pow_add (2 : ℕ) (t + 7) (2 * r), pow_mul (2 : ℕ) 2 r]
    calc
      2 ^ B * x * (shortcutSlope (t + 7) x * 3 ^ r) =
          (2 ^ B * 3 ^ r) * (x * shortcutSlope (t + 7) x) := by ac_rfl
      _ ≤ (2 ^ B * 3 ^ r) * 2 ^ (t + 7) := Nat.mul_le_mul_left _ hlow
      _ < 4 ^ r * 2 ^ (t + 7) := Nat.mul_lt_mul_of_pos_right (budget_bound B) (by positivity)
      _ = _ := Nat.mul_comm _ _
  · intro j hj
    change 2 ^ j ≤ 2 ^ B * 3 ^ k at hj
    change 2 ^ j ≤ shortcutSlope j y
    rw [shortcutSlope_eq_three_pow]
    let N := t + 8
    obtain ⟨hstate, hcount⟩ := upper_climb hu heq
    have hN : shortcutOddCount N y = N - 1 := by
      change shortcutOddCount (t + 8) (32 * u - 1) = t + 8 - 1
      rw [hcount]
      omega
    have h5 : shortcutOddCount 5 y = 5 := by
      change shortcutOddCount 5 (32 * u - 1) = 5
      simpa only [show (2 : ℕ)^5 = 32 by decide, Nat.mul_comm] using (all_odd_block 5 hu).2
    by_cases hj5 : j ≤ 5
    · have hsplit : shortcutOddCount j y + shortcutOddCount (5 - j) (shortcutStep^[j] y) = 5 := by
        rw [← count_append, show j + (5 - j) = 5 by omega, h5]
      have hfull : shortcutOddCount j y = j := by
        have := shortcutOddCount_le (5 - j) (shortcutStep^[j] y)
        have := shortcutOddCount_le j y
        omega
      rw [hfull]
      exact Nat.pow_le_pow_left (by decide) j
    by_cases hjN : j ≤ N
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjN
      have htail := shortcutOddCount_le d (shortcutStep^[j] y)
      have hsplit : shortcutOddCount N y =
          shortcutOddCount j y + shortcutOddCount d (shortcutStep^[j] y) := by rw [hd, count_append]
      exact (Nat.pow_le_pow_right (by decide)
        (show j ≤ shortcutOddCount j y + 1 by omega)).trans (excess_bound (by omega))
    have hbank : 2 * (2 * s + 1) ≤ N - 1 := by
      dsimp [N]
      omega
    by_cases hj' : j ≤ N + 2 * s
    · calc
        2 ^ j ≤ 2 ^ ((N - 1) + (2 * s + 1)) :=
          Nat.pow_le_pow_right (by decide) (by dsimp [N] at *; omega)
        _ ≤ 3 ^ (N - 1) := excess_bound hbank
        _ ≤ 3 ^ shortcutOddCount j y := Nat.pow_le_pow_right (by decide) (by
          rw [← hN]
          exact count_mono (by omega))
    have hshadow : shortcutOddCount (2 * s) (shortcutStep^[N] y) = s := by
      have hs2 : shortcutOddCount (2 * s) 2 = s := (cycle_block s 2 (Or.inr rfl)).2
      have hstate' : shortcutStep^[N] y = 3 ^ (t + 2) - 1 := hstate
      calc
        shortcutOddCount (2 * s) (shortcutStep^[N] y) =
            shortcutOddCount (2 * s) ((3 ^ (t + 2) - 1) % 2 ^ (2 * s)) := by
          rw [hstate', shortcutOddCount_mod_pow]
        _ = shortcutOddCount (2 * s) (2 % 2 ^ (2 * s)) := congrArg _ hmod
        _ = s := (shortcutOddCount_mod_pow _ _).trans hs2
    have hlong : shortcutOddCount (N + 2 * s) y = N - 1 + s := by
      rw [count_append, hN, hshadow]
    have hneed : B + k ≤ shortcutOddCount j y := by
      have hm := count_mono (n := y) (show N + 2 * s ≤ j by omega)
      rw [hlong] at hm
      dsimp [N, k, s, r] at *
      omega
    exact hj.trans (calc
      2 ^ B * 3 ^ k ≤ 3 ^ B * 3 ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) B)
      _ = 3 ^ (B + k) := (pow_add _ _ _).symm
      _ ≤ 3 ^ shortcutOddCount j y := Nat.pow_le_pow_right (by decide) hneed)

#print axioms exists_finite_tower_deadline

end CollatzConjecture.FiniteTowerDeadline
