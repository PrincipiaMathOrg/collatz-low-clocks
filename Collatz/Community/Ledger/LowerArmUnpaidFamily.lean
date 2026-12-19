import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
# A lower-arm unpaid family: `B = 2^(L+4) j - 6`, `B ≡ -8 (mod 3^30)`

Lean part lean-f37246f4a158 (asked for by @JulianJuan). Put `K = 196609` and let `T` be
`shortcutStep`. For `L ≥ 62` and `j` with `j * 2^(L+3) ≡ -1 (mod 3^30)` and `j < 2 * 3^30`,
put `B = 2^(L+4) j - 6`. Then

* (a) `B % 144 = 10`;
* (b) `B < K * T^[i] B` for every `i ≤ Nat.log 2 B + 1` (the lower forward test fails);
* (c) for `v = v₃(2^a B + 1)`, never `0 < v ∧ K * 2^(a+v) ≤ 3^v` (the lower inverse bank
  fails): for every `a < 2 * 3^29 - 3` with no bound on `L` (`bank_fails_small`), and for
  every `a` whatsoever when `L < 2^45` (`bank_fails_all`).

The one exponent left out of `bank_fails_small`, `a = 2 * 3^29 - 3`, is not an accident:
there `3^30 ∣ 2^a B + 1`, and since `2` generates the `3`-adic units, `v₃(2^a B + 1)` is
unbounded as `L` runs through its class modulo `2 * 3^29`; once `v ≥ 1.71 a` the bank
succeeds. So (c) with no bound on `L` is false at that exponent for some (astronomically
large) `L`; `bank_fails_all` is the true statement for every `L < 2^45`.

Steps: `T^4 B = 3 * 2^L j - 1`, `T^k (2^(m+k) c - 1) = 2^m 3^k c - 1` (`odd_run`),
`n ≤ 2^m T^m n`, and `3^30 ∣ 2^n - 1 → 2 * 3^29 ≤ n` (lifting the exponent:
`v₃(4^m - 1) = 1 + v₃(m)`).
-/

namespace CollatzConjecture.LowerArmUnpaidFamily

theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

/-- `n ≤ 2 T n`, iterated. -/
theorem le_two_pow_mul_iter (m : ℕ) : ∀ n, n ≤ 2 ^ m * shortcutStep^[m] n := by
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply]
    have h1 : n ≤ 2 * shortcutStep n := by rw [step_mod]; split_ifs <;> omega
    have h2 := ih (shortcutStep n)
    calc n ≤ 2 * shortcutStep n := h1
      _ ≤ 2 * (2 ^ m * shortcutStep^[m] (shortcutStep n)) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ (m + 1) * shortcutStep^[m] (shortcutStep n) := by rw [pow_succ]; ring

/-- The odd run: `T^k (2^(m+k) c - 1) = 2^m 3^k c - 1` for `c > 0`. -/
theorem odd_run (k : ℕ) : ∀ m c : ℕ, 0 < c →
    shortcutStep^[k] (2 ^ (m + k) * c - 1) = 2 ^ m * (3 ^ k * c) - 1 := by
  induction k with
  | zero => intro m c _; simp
  | succ k ih =>
    intro m c hc
    rw [Function.iterate_succ_apply]
    have hstep : shortcutStep (2 ^ (m + (k + 1)) * c - 1) = 2 ^ (m + k) * (3 * c) - 1 := by
      have hy : 0 < 2 ^ (m + k) * c := Nat.mul_pos (by positivity) hc
      have e1 : 2 ^ (m + (k + 1)) * c = 2 * (2 ^ (m + k) * c) := by
        rw [← add_assoc, pow_succ]; ring
      have e2 : 2 ^ (m + k) * (3 * c) = 3 * (2 ^ (m + k) * c) := by ring
      rw [e1, e2, step_mod]
      generalize 2 ^ (m + k) * c = y at hy ⊢
      split_ifs <;> omega
    rw [hstep, ih m (3 * c) (by omega)]
    congr 1
    rw [pow_succ]; ring

/-- (a) `B % 144 = 10`. -/
theorem B_mod (L j : ℕ) (hmod : 3 ^ 30 ∣ j * 2 ^ (L + 3) + 1) :
    (2 ^ (L + 4) * j - 6) % 144 = 10 := by
  have h9 : 9 ∣ j * 2 ^ (L + 3) + 1 := dvd_trans (by norm_num) hmod
  have e : 2 ^ (L + 4) * j = 2 * (j * 2 ^ (L + 3)) := by ring
  have e8 : j * 2 ^ (L + 3) = 8 * (j * 2 ^ L) := by ring
  rw [e]
  rw [e8] at h9 ⊢
  generalize j * 2 ^ L = Z at h9 ⊢
  omega

/-- (b) The lower forward test fails: `B < K T^i B` for every `i ≤ log₂ B + 1`. -/
theorem forward_fails (L j : ℕ) (hL : 62 ≤ L) (hj0 : 0 < j) (hjlt : j < 2 * 3 ^ 30) :
    ∀ i ≤ Nat.log 2 (2 ^ (L + 4) * j - 6) + 1,
      2 ^ (L + 4) * j - 6 < 196609 * shortcutStep^[i] (2 ^ (L + 4) * j - 6) := by
  intro i hi
  have hjpow : j < 2 ^ 49 := lt_of_lt_of_le hjlt (by norm_num)
  have hBlt : 2 ^ (L + 4) * j < 2 ^ (L + 53) := by
    calc 2 ^ (L + 4) * j < 2 ^ (L + 4) * 2 ^ 49 := Nat.mul_lt_mul_of_pos_left hjpow (by positivity)
      _ = 2 ^ (L + 53) := by rw [← pow_add]
  set X := 2 ^ L * j with hX
  have hXpos : 1 ≤ X := Nat.mul_pos (by positivity) hj0
  have hB : 2 ^ (L + 4) * j = 16 * X := by rw [hX, pow_add]; ring
  rw [hB] at hi hBlt ⊢
  have h1 : shortcutStep (16 * X - 6) = 8 * X - 3 := by rw [step_mod]; split_ifs <;> omega
  have h2 : shortcutStep (8 * X - 3) = 12 * X - 4 := by rw [step_mod]; split_ifs <;> omega
  have h3 : shortcutStep (12 * X - 4) = 6 * X - 2 := by rw [step_mod]; split_ifs <;> omega
  have h4 : shortcutStep (6 * X - 2) = 3 * X - 1 := by rw [step_mod]; split_ifs <;> omega
  have hT4 : shortcutStep^[4] (16 * X - 6) = 3 * X - 1 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * X - 6)))) = _
    rw [h1, h2, h3, h4]
  rcases lt_or_ge i 4 with hi4 | hi4
  · interval_cases i
    · show 16 * X - 6 < 196609 * (16 * X - 6)
      omega
    · show 16 * X - 6 < 196609 * shortcutStep (16 * X - 6)
      rw [h1]; omega
    · show 16 * X - 6 < 196609 * shortcutStep (shortcutStep (16 * X - 6))
      rw [h1, h2]; omega
    · show 16 * X - 6 < 196609 * shortcutStep (shortcutStep (shortcutStep (16 * X - 6)))
      rw [h1, h2, h3]; omega
  rcases le_or_gt i (L + 4) with hiL | hiL
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    rw [Function.iterate_add_apply, hT4]
    have hkL : k ≤ L := by omega
    have e : 2 ^ ((L - k) + k) * (3 * j) = 3 * X := by
      rw [Nat.sub_add_cancel hkL, hX]; ring
    rw [← e, odd_run k (L - k) (3 * j) (by omega)]
    have hge : 2 ^ L ≤ 2 ^ (L - k) * 3 ^ k := by
      calc 2 ^ L = 2 ^ (L - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkL]
        _ ≤ 2 ^ (L - k) * 3 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) k)
    have hV : 3 * X ≤ 2 ^ (L - k) * (3 ^ k * (3 * j)) := by
      calc 3 * X = 2 ^ L * (3 * j) := by rw [hX]; ring
        _ ≤ (2 ^ (L - k) * 3 ^ k) * (3 * j) := Nat.mul_le_mul_right _ hge
        _ = 2 ^ (L - k) * (3 ^ k * (3 * j)) := by ring
    generalize 2 ^ (L - k) * (3 ^ k * (3 * j)) = V at hV ⊢
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + (L + 4) := ⟨i - (L + 4), by omega⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hT4]
    have e : 2 ^ (0 + L) * (3 * j) = 3 * X := by rw [zero_add, hX]; ring
    rw [← e, odd_run L 0 (3 * j) (by omega)]
    set Y := 2 ^ 0 * (3 ^ L * (3 * j)) with hYdef
    -- m ≤ 49
    have hlog : Nat.log 2 (16 * X - 6) < L + 53 :=
      Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hm49 : m ≤ 49 := by omega
    -- normal forms with L = 62 + r
    have hLr : L = (L - 62) + 62 := by omega
    have hX' : X = 2 ^ 62 * (2 ^ (L - 62) * j) := by
      rw [hX]; conv_lhs => rw [hLr]
      rw [pow_add]; ring
    have hY' : Y = 3 ^ 63 * (3 ^ (L - 62) * j) := by
      rw [hYdef]; conv_lhs => rw [hLr]
      rw [pow_add]; ring
    have hcd : 2 ^ (L - 62) * j ≤ 3 ^ (L - 62) * j :=
      Nat.mul_le_mul_right j (Nat.pow_le_pow_left (by norm_num) _)
    have hc1 : 1 ≤ 2 ^ (L - 62) * j := Nat.mul_pos (by positivity) hj0
    generalize 2 ^ (L - 62) * j = c at hX' hcd hc1
    generalize 3 ^ (L - 62) * j = d at hY' hcd
    have key : 2 ^ m * (16 * X - 6) < 196609 * (Y - 1) := by
      have hpow : 2 ^ m ≤ 562949953421312 := by
        calc 2 ^ m ≤ 2 ^ 49 := Nat.pow_le_pow_right (by norm_num) hm49
          _ = 562949953421312 := by norm_num
      have hX16 : 16 * X = 73786976294838206464 * c := by rw [hX']; ring
      have hY3 : 196609 * Y = 225031047407963529032031683864816043 * d := by rw [hY']; ring
      have hm' : 2 ^ m * (16 * X - 6) ≤ 562949953421312 * (16 * X) :=
        Nat.mul_le_mul hpow (Nat.sub_le _ _)
      rw [Nat.mul_sub_one, hY3]
      generalize 2 ^ m * (16 * X - 6) = W at hm' ⊢
      rw [hX16] at hm'
      omega
    have hg := le_two_pow_mul_iter m (Y - 1)
    have hT : 196609 * (Y - 1) ≤ 2 ^ m * (196609 * shortcutStep^[m] (Y - 1)) := by
      calc 196609 * (Y - 1) ≤ 196609 * (2 ^ m * shortcutStep^[m] (Y - 1)) :=
            Nat.mul_le_mul_left _ hg
        _ = 2 ^ m * (196609 * shortcutStep^[m] (Y - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left (key.trans_le hT)

/-- `3^30 ∣ 2^n - 1` forces `2 * 3^29 ≤ n` (for `n > 0`). -/
theorem ord_bound (n : ℕ) (hn : 0 < n) (h : 3 ^ 30 ∣ 2 ^ n - 1) : 2 * 3 ^ 29 ≤ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm0 : m ≠ 0 := by omega
    have e : 2 ^ n - 1 = 4 ^ m - 1 ^ m := by
      rw [hm, one_pow, ← two_mul, pow_mul]; norm_num
    rw [e] at h
    have hv := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hm0
    have hne : 4 ^ m - 1 ^ m ≠ 0 := by
      rw [one_pow]
      have := Nat.one_lt_pow hm0 (by norm_num : 1 < 4)
      omega
    have h30 := (padicValNat_dvd_iff_le (p := 3) hne).mp h
    have h3 : multiplicity 3 (4 - 1) = 1 := by
      first
        | exact multiplicity_eq_of_dvd_of_not_dvd (k := 1) (by norm_num) (by norm_num)
        | simp
    have h30' : 29 ≤ multiplicity 3 m := by
      first
        | omega
        | (rw [hv, h3] at h30; omega)
        | (simp only [hv, h3] at h30; omega)
    have hm29 : 3 ^ 29 ∣ m := by
      first
        | exact (padicValNat_dvd_iff_le hm0).mpr h30'
        | exact (multiplicity_dvd_iff_le hm0).mpr h30'
        | exact pow_dvd_of_le_multiplicity h30'
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm29
    omega
  · exfalso
    have h3 : 3 ∣ 2 ^ n - 1 := dvd_trans (by norm_num) h
    have hmod : 2 ^ n % 3 = 2 := by
      rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- The core of (c): a bank at `a` needs `v ≥ 31` and `2 * 3^29 ≤ a + 3`. -/
theorem bank_core (B a : ℕ) (hB8 : 3 ^ 30 ∣ B + 8)
    (hK : 196609 * 2 ^ (a + padicValNat 3 (2 ^ a * B + 1)) ≤
      3 ^ padicValNat 3 (2 ^ a * B + 1)) :
    31 ≤ padicValNat 3 (2 ^ a * B + 1) ∧ 2 * 3 ^ 29 ≤ a + 3 := by
  set v := padicValNat 3 (2 ^ a * B + 1) with hvdef
  have h31 : 31 ≤ v := by
    by_contra hlt
    push_neg at hlt
    have small : ∀ w < 31, 3 ^ w < 196609 * 2 ^ w := by
      intro w hw; interval_cases w <;> norm_num
    have hs := small v hlt
    have : 2 ^ v ≤ 2 ^ (a + v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdv : 3 ^ 30 ∣ 2 ^ a * B + 1 :=
    (pow_dvd_pow 3 (by omega : 30 ≤ v)).trans (by
      have h := pow_multiplicity_dvd (3 : ℕ) (2 ^ a * B + 1)
      rw [← padicValNat_def'] at h
      exact h)
  have hsum : 2 ^ a * B + 1 + (2 ^ (a + 3) - 1) = 2 ^ a * (B + 8) := by
    have e : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
    have hP : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [e, mul_add]
    generalize 2 ^ a * B = Q
    generalize 2 ^ a = P at hP ⊢
    omega
  have hmul : 3 ^ 30 ∣ 2 ^ a * B + 1 + (2 ^ (a + 3) - 1) := by
    rw [hsum]; exact Dvd.dvd.mul_left hB8 _
  have h1 : 3 ^ 30 ∣ 2 ^ (a + 3) - 1 := (Nat.dvd_add_right hdv).mp hmul
  exact ⟨h31, ord_bound (a + 3) (by omega) h1⟩

theorem B_add_eight (L j : ℕ) (hmod : 3 ^ 30 ∣ j * 2 ^ (L + 3) + 1) :
    3 ^ 30 ∣ (2 ^ (L + 4) * j - 6) + 8 := by
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num at hmod
    · exact h
  have e : 2 ^ (L + 4) * j = 2 * (j * 2 ^ (L + 3)) := by ring
  have h16 : 16 ≤ 2 ^ (L + 4) * j := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (L + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (L + 4) * j := Nat.le_mul_of_pos_right _ hj0
  have e2 : (2 ^ (L + 4) * j - 6) + 8 = 2 * (j * 2 ^ (L + 3) + 1) := by omega
  rw [e2]; exact Dvd.dvd.mul_left hmod 2

/-- (c), no bound on `L`: the lower inverse bank fails at every `a < 2 * 3^29 - 3`. -/
theorem bank_fails_small (L j : ℕ) (hmod : 3 ^ 30 ∣ j * 2 ^ (L + 3) + 1) :
    ∀ a < 2 * 3 ^ 29 - 3,
      ¬(0 < padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1) ∧
        196609 * 2 ^ (a + padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1)) ≤
          3 ^ padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1)) := by
  intro a ha ⟨_, hK⟩
  have := (bank_core _ a (B_add_eight L j hmod) hK).2
  omega

/-- (c), every `a`, for `L < 2^45`. -/
theorem bank_fails_all (L j : ℕ) (hmod : 3 ^ 30 ∣ j * 2 ^ (L + 3) + 1)
    (hjlt : j < 2 * 3 ^ 30) (hL : L < 2 ^ 45) (a : ℕ) :
    ¬(0 < padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1) ∧
      196609 * 2 ^ (a + padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1)) ≤
        3 ^ padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1)) := by
  rintro ⟨hv0, hK⟩
  obtain ⟨h31, hord⟩ := bank_core _ a (B_add_eight L j hmod) hK
  set B := 2 ^ (L + 4) * j - 6 with hBdef
  set v := padicValNat 3 (2 ^ a * B + 1) with hvdef
  have hle : 3 ^ v ≤ 2 ^ a * B + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (by
      have h := pow_multiplicity_dvd (3 : ℕ) (2 ^ a * B + 1)
      rw [← padicValNat_def'] at h
      exact h)
  have hP : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a * (196609 * 2 ^ v) ≤ 2 ^ a * (B + 1) := by
    have e : 196609 * 2 ^ (a + v) = 2 ^ a * (196609 * 2 ^ v) := by rw [pow_add]; ring
    have e2 : 2 ^ a * (B + 1) = 2 ^ a * B + 2 ^ a := by ring
    rw [e2]; rw [e] at hK; omega
  have h3 : 196609 * 2 ^ v ≤ B + 1 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hjpow : j < 2 ^ 49 := lt_of_lt_of_le hjlt (by norm_num)
  have hBlt : B + 1 < 2 ^ (L + 53) := by
    have : 2 ^ (L + 4) * j < 2 ^ (L + 53) := by
      calc 2 ^ (L + 4) * j < 2 ^ (L + 4) * 2 ^ 49 :=
            Nat.mul_lt_mul_of_pos_left hjpow (by positivity)
        _ = 2 ^ (L + 53) := by rw [← pow_add]
    have : 1 < 2 ^ (L + 53) := Nat.one_lt_two_pow (by omega)
    omega
  have hvL : v < L + 53 := by
    have : 2 ^ v < 2 ^ (L + 53) := by omega
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hc
    omega
  have hbig : (2 : ℕ) ^ 45 + 53 ≤ 2 * 3 ^ 29 - 3 := by norm_num
  have hva : v ≤ a := by omega
  have h34 : 3 ^ v < 4 ^ v := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h4 : 4 ^ v ≤ 2 ^ (a + v) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The part's statement: (a), (b), and (c) at every `a < 2 * 3^29 - 3`. -/
theorem lower_arm_unpaid (L j : ℕ) (hL : 62 ≤ L) (hj : j % 2 = 1)
    (hmod : 3 ^ 30 ∣ j * 2 ^ (L + 3) + 1) (hjlt : j < 2 * 3 ^ 30) :
    (2 ^ (L + 4) * j - 6) % 144 = 10 ∧
    (∀ i ≤ Nat.log 2 (2 ^ (L + 4) * j - 6) + 1,
      2 ^ (L + 4) * j - 6 < 196609 * shortcutStep^[i] (2 ^ (L + 4) * j - 6)) ∧
    (∀ a < 2 * 3 ^ 29 - 3,
      ¬(0 < padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1) ∧
        196609 * 2 ^ (a + padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1)) ≤
          3 ^ padicValNat 3 (2 ^ a * (2 ^ (L + 4) * j - 6) + 1))) :=
  ⟨B_mod L j hmod, forward_fails L j hL (by omega) hjlt, bank_fails_small L j hmod⟩

end CollatzConjecture.LowerArmUnpaidFamily
