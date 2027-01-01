import Collatz.Community.Ledger.FailedHelperTowerForm

/-!
# A row-303 price whose middle arm stays above its parent for every clock up to `k`

Part lean-30d40a0f2fe6 (asked for by @kelvinleung). `T = shortcutStep`.

Fix `k ≥ 5`. Take `v` odd, `v ≡ 1 (mod 3)`, `243 v + 1 = 2^k z`, grade `s = 2`, `u = 4 v`,
`c = 3^(s+2) v = 81 v`. The middle arm is `x = 3 c - 1 = 243 v - 1 = 2^k z - 2`.

* `middle_iterate`: for `1 ≤ j ≤ k`, `T^[j] (2^k z - 2) = 3^(j-1) * 2^(k-j) * z - 1`
  (one even step, then `k-1` consecutive odd steps along `FailedHelperTowerForm.tower`).
* `middle_mono`: these values are nondecreasing in `j` on `1 ≤ j ≤ k`.
* `middle_floor`: each of them is at least `2^(k-1) z - 1 = (243 v - 1) / 2`.
* `family`: for every `k ≥ 5` and every size bound `N` there are `v, z, B` with all the
  congruences above, `B ≡ 91 (mod 288)` (a row-303 parent `B = 91 + 144 i` of exact height 4,
  so `¬ 2^23 ∣ 272 + 432 i`: it stays in the row-303 callback of
  `ThreeLow224RankWindow.residue_agreement_iff_remaining`), `16 v ≤ B < 32 v`
  (so `B/8 < u ≤ B/4`), `N ≤ B`, `(3^2 v) % 4 = 1`, `(9 c - 1) % 8 = 4`, `c % 8 = 5`,
  `(81 c + 58283) % 32 = 16`, and `B < F * T^[j] (3 c - 1)` for every fee `F ≥ 1` and every
  clock `j ≤ k`.
* `family_hundred`: the instance `k = 100 n`, `n ≥ 16`, `B ≥ 2^(300 n)`.

These are exact identities about the ordinary arm. They do NOT assert failure at clocks `> k`,
of supplementary Funded/UpperUnpaid predicates, or of any non-synchronous same-rank payment.
-/

namespace CollatzConjecture.Row303MiddleArmTower

open Function

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

/-- The even first step of the middle arm. -/
theorem first_step (m z : ℕ) (hz : 0 < z) :
    shortcutStep (2 ^ (m + 1) * z - 2) = 2 ^ m * z - 1 := by
  have hp : 0 < 2 ^ m * z := Nat.mul_pos (by positivity) hz
  have e : 2 ^ (m + 1) * z = 2 * (2 ^ m * z) := by ring
  have h : 2 ^ (m + 1) * z - 2 = 2 * (2 ^ m * z - 1) := by omega
  rw [h, step_def, if_pos (even_two_mul _)]
  omega

/-- Shifted form: `T^[i+1] (2^(i+m+1) z - 2) = 3^i 2^m z - 1`. -/
theorem middle_iterate' (i m z : ℕ) (hz : 0 < z) :
    shortcutStep^[i + 1] (2 ^ (i + m + 1) * z - 2) = 3 ^ i * 2 ^ m * z - 1 := by
  rw [Function.iterate_succ_apply, first_step (i + m) z hz]
  have e : 2 ^ (i + m) * z = 2 ^ i * (2 ^ m * z) := by ring
  rw [e, FailedHelperTowerForm.tower i (2 ^ m * z) (Nat.mul_pos (by positivity) hz)]
  congr 1; ring

/-- The middle arm for every clock `1 ≤ j ≤ k`. -/
theorem middle_iterate (k z j : ℕ) (hz : 0 < z) (hj : 1 ≤ j) (hjk : j ≤ k) :
    shortcutStep^[j] (2 ^ k * z - 2) = 3 ^ (j - 1) * 2 ^ (k - j) * z - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = i + m + 1 := ⟨k - (i + 1), by omega⟩
  rw [middle_iterate' i m z hz, show i + m + 1 - (i + 1) = m by omega, show i + 1 - 1 = i by omega]

/-- The coefficients `3^(j-1) 2^(k-j)` are nondecreasing in `j`. -/
theorem coeff_mono (i m : ℕ) : 3 ^ i * 2 ^ (m + 1) ≤ 3 ^ (i + 1) * 2 ^ m := by
  rw [pow_succ, pow_succ]
  have : 0 ≤ 3 ^ i * 2 ^ m := Nat.zero_le _
  nlinarith

/-- The middle arm is nondecreasing on clocks `1 ≤ j < k`. -/
theorem middle_mono (k z j : ℕ) (hz : 0 < z) (hj : 1 ≤ j) (hjk : j < k) :
    shortcutStep^[j] (2 ^ k * z - 2) ≤ shortcutStep^[j + 1] (2 ^ k * z - 2) := by
  rw [middle_iterate k z j hz hj hjk.le, middle_iterate k z (j + 1) hz (by omega) hjk]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = i + m + 2 := ⟨k - (i + 2), by omega⟩
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i + m + 2 - (i + 1) = m + 1 := by omega
  have h3 : i + 1 + 1 - 1 = i + 1 := by omega
  have h4 : i + m + 2 - (i + 1 + 1) = m := by omega
  rw [h1, h2, h3, h4]
  have := Nat.mul_le_mul_right z (coeff_mono i m)
  omega

/-- Every clock `1 ≤ j ≤ k` of the middle arm is at least `2^(k-1) z - 1`. -/
theorem middle_floor (k z j : ℕ) (hz : 0 < z) (hj : 1 ≤ j) (hjk : j ≤ k) :
    2 ^ (k - 1) * z - 1 ≤ shortcutStep^[j] (2 ^ k * z - 2) := by
  rw [middle_iterate k z j hz hj hjk]
  have hc : 2 ^ (k - 1) ≤ 3 ^ (j - 1) * 2 ^ (k - j) := by
    have e : 2 ^ (k - 1) = 2 ^ (j - 1) * 2 ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
  have := Nat.mul_le_mul_right z hc
  omega

/-- The CRT family, uniformly in `k ≥ 5` and the size bound `N`. -/
theorem family (k N : ℕ) (hk : 5 ≤ k) :
    ∃ v z B : ℕ, N ≤ v ∧ N ≤ B ∧ Odd v ∧ v % 3 = 1 ∧ 243 * v + 1 = 2 ^ k * z ∧ 0 < z ∧
      B % 144 = 91 ∧ B % 288 = 91 ∧ (∃ i, B = 91 + 144 * i ∧ ¬ 2 ^ 23 ∣ 272 + 432 * i) ∧
      16 * v ≤ B ∧ B < 32 * v ∧ B / 8 < 4 * v ∧ 4 * v ≤ B / 4 ∧
      (3 ^ 2 * v) % 4 = 1 ∧ (9 * (81 * v) - 1) % 8 = 4 ∧ (81 * v) % 8 = 5 ∧
      (81 * (81 * v) + 58283) % 32 = 16 ∧
      3 * (81 * v) - 1 = 2 ^ k * z - 2 ∧ B < 3 * (81 * v) - 1 ∧
      (∀ j, 1 ≤ j → j ≤ k →
        shortcutStep^[j] (3 * (81 * v) - 1) = 3 ^ (j - 1) * 2 ^ (k - j) * z - 1) ∧
      (∀ j, 1 ≤ j → j < k →
        shortcutStep^[j] (3 * (81 * v) - 1) ≤ shortcutStep^[j + 1] (3 * (81 * v) - 1)) ∧
      (∀ j, j ≤ k → ∀ F, 1 ≤ F → B < F * shortcutStep^[j] (3 * (81 * v) - 1)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ k := ⟨_, rfl⟩
  have hcop : Nat.Coprime 243 P := by
    rw [hP]; exact Nat.Coprime.pow_right k (by norm_num)
  have h32 : 32 ∣ P := by
    rw [hP, show k = 5 + (k - 5) by omega, pow_add]; exact Dvd.intro _ rfl
  have hP32 : 32 ≤ P := Nat.le_of_dvd (by rw [hP]; positivity) h32
  have hP3 : Nat.Coprime P 3 := by rw [hP]; exact Nat.Coprime.pow_left k (by norm_num)
  have hhalfP : 2 * 2 ^ (k - 1) = P := by rw [hP, ← pow_succ']; congr 1; omega
  have hφ : 0 < Nat.totient P := by
    exact Nat.totient_pos.mpr (by omega)
  obtain ⟨m, hm⟩ : ∃ m, 243 * m % P = 1 := by
    refine ⟨243 ^ (Nat.totient P - 1), ?_⟩
    have e : 243 * 243 ^ (Nat.totient P - 1) = 243 ^ Nat.totient P := by
      rw [← pow_succ']; congr 1; omega
    have ht : 243 ^ Nat.totient P % P = 1 % P := Nat.ModEq.pow_totient hcop
    rw [e, ht]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨v0, hv0P, hv03⟩ : ∃ v0, v0 ≡ (P - 1) * m [MOD P] ∧ v0 ≡ 1 [MOD 3] :=
    ⟨_, (Nat.chineseRemainder hP3 ((P - 1) * m) 1).2⟩
  obtain ⟨v, hv⟩ : ∃ v, v = v0 + 3 * P * (N + 20) := ⟨_, rfl⟩
  have hvP : v ≡ (P - 1) * m [MOD P] := by
    have : v ≡ v0 [MOD P] := by
      show v % P = v0 % P
      rw [hv, show 3 * P * (N + 20) = P * (3 * (N + 20)) by ring, Nat.add_mul_mod_self_left]
    exact this.trans hv0P
  have hv3 : v % 3 = 1 := by
    have : v ≡ v0 [MOD 3] := by
      show v % 3 = v0 % 3
      rw [hv, show 3 * P * (N + 20) = 3 * (P * (N + 20)) by ring, Nat.add_mul_mod_self_left]
    exact this.trans hv03
  have key : (243 * ((P - 1) * m) + 1) % P = 0 := by
    have hB : 243 * m = P * (243 * m / P) + 1 := by
      have := Nat.div_add_mod (243 * m) P; omega
    have hA : (P - 1) * m * 243 + 243 * m = P * (243 * m) := by
      have hP1 : 1 ≤ P := by omega
      calc (P - 1) * m * 243 + 243 * m = ((P - 1) + 1) * (243 * m) := by ring
        _ = P * (243 * m) := by rw [Nat.sub_add_cancel hP1]
    have hle : 243 * m / P ≤ 243 * m := Nat.div_le_self _ _
    have hD : 243 * ((P - 1) * m) + 1 = P * (243 * m - 243 * m / P) := by
      rw [Nat.mul_sub, show 243 * ((P - 1) * m) = (P - 1) * m * 243 by ring]
      have h2 : P * (243 * m / P) ≤ P * (243 * m) := Nat.mul_le_mul_left _ hle
      omega
    rw [hD, Nat.mul_mod_right]
  have hdiv : P ∣ 243 * v + 1 := by
    have e1 : (243 * v + 1) % P = (243 * ((P - 1) * m) + 1) % P :=
      Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 243 hvP)
    exact Nat.dvd_of_mod_eq_zero (by rw [e1, key])
  obtain ⟨z, hz⟩ := hdiv
  have hvN : N + 20 ≤ v := by
    have : N + 20 ≤ 3 * P * (N + 20) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp at hz
    · exact h
  have hv32 : v % 32 = 5 := by
    obtain ⟨q, hq⟩ := h32
    have : 243 * v + 1 = 32 * (q * z) := by rw [hz, hq]; ring
    omega
  obtain ⟨B, hBdef⟩ : ∃ B, B = if 16 * v ≤ 288 * (16 * v / 288) + 91 then
      288 * (16 * v / 288) + 91 else 288 * (16 * v / 288) + 379 := ⟨_, rfl⟩
  have hB288 : B % 288 = 91 := by rw [hBdef]; split_ifs <;> omega
  have hB91 : B % 144 = 91 := by omega
  have hBlo : 16 * v ≤ B := by rw [hBdef]; split_ifs <;> omega
  have hBhi : B < 16 * v + 288 := by rw [hBdef]; split_ifs <;> omega
  have hrow : ∃ i, B = 91 + 144 * i ∧ ¬ 2 ^ 23 ∣ 272 + 432 * i := by
    refine ⟨(B - 91) / 144, by omega, ?_⟩
    intro h
    have h32' : 32 ∣ 272 + 432 * ((B - 91) / 144) := Nat.dvd_trans (by norm_num) h
    omega
  have hx : 3 * (81 * v) - 1 = 2 ^ k * z - 2 := by rw [← hP, ← hz]; omega
  have hxB : B < 3 * (81 * v) - 1 := by omega
  have hhalf : 2 * (2 ^ (k - 1) * z) = 243 * v + 1 := by
    rw [hz, ← hhalfP]; ring
  refine ⟨v, z, B, by omega, by omega, ?_, hv3, by rw [← hP]; exact hz, hzpos, hB91, hB288, hrow, hBlo,
    by omega, by omega, by omega, by rw [show (3:ℕ) ^ 2 = 9 by norm_num]; omega, by omega,
    by omega, by omega, hx, hxB, ?_, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by omega)
  · intro j hj hjk; rw [hx]; exact middle_iterate k z j hzpos hj hjk
  · intro j hj hjk; rw [hx]; exact middle_mono k z j hzpos hj hjk
  · intro j hjk F hF
    have hge : B < shortcutStep^[j] (3 * (81 * v) - 1) := by
      rcases Nat.eq_zero_or_pos j with h0 | hj
      · subst h0; simpa using hxB
      · have := middle_floor k z j hzpos hj hjk
        rw [hx]; omega
    calc B < shortcutStep^[j] (3 * (81 * v) - 1) := hge
      _ ≤ F * shortcutStep^[j] (3 * (81 * v) - 1) := Nat.le_mul_of_pos_left _ hF

/-- The requested instance: `k = 100 n`, `n ≥ 16`, parent at least `2^(300 n)`; the middle arm
fails the fee `196609` (and every fee `≥ 1`) at every clock `j ≤ 100 n`. -/
theorem family_hundred (n : ℕ) (hn : 16 ≤ n) :
    ∃ v z B : ℕ, 2 ^ (300 * n) ≤ B ∧ Odd v ∧ v % 3 = 1 ∧ 243 * v + 1 = 2 ^ (100 * n) * z ∧
      B % 144 = 91 ∧ (∃ i, B = 91 + 144 * i ∧ ¬ 2 ^ 23 ∣ 272 + 432 * i) ∧
      16 * v ≤ B ∧ B < 32 * v ∧ B / 8 < 4 * v ∧ 4 * v ≤ B / 4 ∧
      (3 ^ 2 * v) % 4 = 1 ∧ (9 * (81 * v) - 1) % 8 = 4 ∧ (81 * v) % 8 = 5 ∧
      (81 * (81 * v) + 58283) % 32 = 16 ∧
      (∀ j, j ≤ 100 * n → B < 196609 * shortcutStep^[j] (3 * (81 * v) - 1)) ∧
      (∀ j, j ≤ 100 * n → B < shortcutStep^[j] (3 * (81 * v) - 1)) := by
  obtain ⟨v, z, B, -, hNB, hodd, h3, hz, -, h91, -, hrow, hlo, hhi, hb1, hb2, hph, hw, hc8, hch, -, -,
    -, -, hpay⟩ := family (100 * n) (2 ^ (300 * n)) (by omega)
  exact ⟨v, z, B, hNB, hodd, h3, hz, h91, hrow, hlo, hhi, hb1, hb2, hph, hw, hc8, hch,
    fun j hj => hpay j hj 196609 (by norm_num),
    fun j hj => by simpa using hpay j hj 1 le_rfl⟩

end CollatzConjecture.Row303MiddleArmTower
