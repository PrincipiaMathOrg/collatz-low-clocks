import Collatz.Community.Ledger.RepunitAffineWord
import Collatz.Community.Ledger.RepunitBuyerPath

/-!
# RepunitClockChain

Repunit buyer clocks: unequal-clock transfer, earlier exclusion and the row-314 horizon (bundled landing).
Sections: RepunitUnequalClock, RepunitEarlierExclusion, Row314RepunitHorizonUnequal.
Each section keeps its own namespace `CollatzConjecture.<Section>`.
-/

/-! ## Part RepunitUnequalClock -/
/-! Fixed-valuation repunit obstruction at unequal physical clocks (`lean-0f65fceda2d5`,
source `n-16bf817f88`, separation from `n-41751d7ec0`).

`Z_u = 3^u - 1`. Assume `1 ≤ h ≤ 2788`, `h + 3 ≤ J`, `4J + 2 ≤ n` and
`2^J ∣ 9·3^n + 2^(h+2) - 3`, and a contact `T^i(Z_n) = T^j(Z_(n-d))` with `d < n` and
`i, j ≤ J`. The affine error of a prefix is at most `6^J`, so the leading terms `3^(n+a)` and
`3^(m+b)` force `i = j` (`same_clock`). At clock `J` the buyer has error `2^(h+2) - 3`
(`RepunitBuyerPath.buyer_path`). Hence the helper has exactly `d + 2` odd inputs and the same
error (`final_eq`). `RepunitEarlierExclusion` derives the contradictions. -/

namespace CollatzConjecture.RepunitUnequalClock
open Function CollatzConjecture.RepunitAffineWord

local notation "T" => shortcutStep

lemma repunit_formula (k u : ℕ) :
    2 ^ k * T^[k] (3 ^ u - 1) + 3 ^ shortcutOddCount k (3 ^ u - 1) =
      3 ^ (u + shortcutOddCount k (3 ^ u - 1)) + corr k (3 ^ u - 1) := by
  rw [formula, pow_add, mul_comm (3 ^ u), Nat.mul_sub_one]
  have : 3 ^ shortcutOddCount k (3 ^ u - 1) ≤ 3 ^ shortcutOddCount k (3 ^ u - 1) * 3 ^ u :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

lemma cancel_mul {D p q e1 e2 : ℕ} (h : D * p + e1 = D * q + e2) (h1 : e1 < D) (h2 : e2 < D) :
    p = q := by
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hpq)
    rw [Nat.mul_succ] at this; omega
  · exact hpq
  · have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hpq)
    rw [Nat.mul_succ] at this; omega

lemma two_odd {a b u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  have key : ∀ {a b u v : ℕ}, Odd u → 2 ^ a * u = 2 ^ b * v → a ≤ b → a = b := by
    intro a b u v hu h hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases d with
    | zero => rfl
    | succ d =>
      exfalso
      rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc] at h2
      obtain ⟨r, hr⟩ := hu
      generalize 2 ^ d * v = w at h2
      omega
  rcases le_total a b with hab | hab
  · exact key hu h hab
  · exact (key hv h.symm hab).symm

lemma six_le (J : ℕ) : 6 ^ J ≤ 3 ^ J * 3 ^ J := by
  rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) J

/-- Leading-term separation: a contact at clocks `i, j ≤ J` with `3J + 2 ≤ n` has `i = j`. -/
theorem same_clock {n m i j J : ℕ} (hi : i ≤ J) (hj : j ≤ J) (hn : 3 * J + 2 ≤ n) (hJ : 1 ≤ J)
    (h : T^[i] (3 ^ n - 1) = T^[j] (3 ^ m - 1)) : i = j := by
  have Fn := repunit_formula i n
  have Fm := repunit_formula j m
  have ha := count_le i (3 ^ n - 1)
  have hb := count_le j (3 ^ m - 1)
  have ca := corr_le i (3 ^ n - 1)
  have cb := corr_le j (3 ^ m - 1)
  rw [h] at Fn
  generalize T^[j] (3 ^ m - 1) = V at Fn Fm
  generalize shortcutOddCount i (3 ^ n - 1) = a at Fn ha ca
  generalize shortcutOddCount j (3 ^ m - 1) = b at Fm hb cb
  generalize corr i (3 ^ n - 1) = c at Fn ca
  generalize corr j (3 ^ m - 1) = c2 at Fm cb
  -- scale both to the common denominator `2^J`
  have Fn2 := congrArg (fun x => 2 ^ (J - i) * x) Fn
  have Fm2 := congrArg (fun x => 2 ^ (J - j) * x) Fm
  simp only [mul_add] at Fn2 Fm2
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi] at Fn2
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj] at Fm2
  -- error bounds
  have y1 : 2 ^ (J - i) * c ≤ 6 ^ J := by
    calc 2 ^ (J - i) * c ≤ 6 ^ (J - i) * 6 ^ i :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) ca
      _ = 6 ^ J := by rw [← pow_add, Nat.sub_add_cancel hi]
  have y2 : 2 ^ (J - j) * c2 ≤ 6 ^ J := by
    calc 2 ^ (J - j) * c2 ≤ 6 ^ (J - j) * 6 ^ j :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) cb
      _ = 6 ^ J := by rw [← pow_add, Nat.sub_add_cancel hj]
  have x1 : 2 ^ (J - i) * 3 ^ a ≤ 6 ^ J := by
    calc 2 ^ (J - i) * 3 ^ a ≤ 6 ^ (J - i) * 6 ^ i :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _)
            ((Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left (by norm_num) _))
      _ = 6 ^ J := by rw [← pow_add, Nat.sub_add_cancel hi]
  have x2 : 2 ^ (J - j) * 3 ^ b ≤ 6 ^ J := by
    calc 2 ^ (J - j) * 3 ^ b ≤ 6 ^ (J - j) * 6 ^ j :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _)
            ((Nat.pow_le_pow_right (by norm_num) hb).trans (Nat.pow_le_pow_left (by norm_num) _))
      _ = 6 ^ J := by rw [← pow_add, Nat.sub_add_cancel hj]
  have s6 := six_le J
  by_cases hcase : m + b + J + 1 ≤ n
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, n = J + 1 + t := ⟨n - J - 1, by omega⟩
    have hP : 3 * (3 ^ J * 3 ^ t) ≤ 2 ^ (J - i) * 3 ^ (J + 1 + t + a) := by
      rw [show J + 1 + t + a = (J + 1 + t) + a by ring, pow_add, pow_add, pow_add, pow_one]
      calc 3 * (3 ^ J * 3 ^ t) = 3 ^ J * 3 * 3 ^ t := by ring
        _ ≤ 3 ^ J * 3 * 3 ^ t * 3 ^ a := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    have hQ : 2 ^ (J - j) * 3 ^ (m + b) ≤ 2 ^ J * 3 ^ t :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h23 : 2 ^ J * 3 ^ t < 3 ^ J * 3 ^ t :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by norm_num) (by omega)) (by positivity)
    have h33 : 3 ^ J * 3 ^ J ≤ 3 ^ J * 3 ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    generalize 2 ^ J * V = W at Fn2 Fm2
    generalize 2 ^ (J - i) * 3 ^ (J + 1 + t + a) = P at Fn2 hP
    generalize 2 ^ (J - j) * 3 ^ (m + b) = Q at Fm2 hQ
    generalize 3 ^ J * 3 ^ t = R at hP h23 h33
    generalize 2 ^ J * 3 ^ t = S at hQ h23
    generalize 3 ^ J * 3 ^ J = Y at h33 s6
    omega
  · obtain ⟨s, hs⟩ : ∃ s, n = J + s := ⟨n - J, by omega⟩
    have hP : 2 ^ (J - i) * 3 ^ (n + a) = 3 ^ s * (2 ^ (J - i) * 3 ^ (a + J)) := by
      rw [hs, show J + s + a = s + (a + J) by ring, pow_add]; ring
    have hQ : 2 ^ (J - j) * 3 ^ (m + b) = 3 ^ s * (2 ^ (J - j) * 3 ^ (m + b - s)) := by
      rw [show m + b = s + (m + b - s) by omega, pow_add, Nat.add_sub_cancel_left]; ring
    have hbig : 2 * 6 ^ J < 3 ^ s := by
      have : 3 ^ J * 3 ^ J * 9 ≤ 3 ^ s := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 0 < 6 ^ J := by positivity
      generalize 3 ^ J * 3 ^ J = Y at this s6
      omega
    rw [hP] at Fn2
    rw [hQ] at Fm2
    have key : 3 ^ s * (2 ^ (J - i) * 3 ^ (a + J)) + (2 ^ (J - i) * c + 2 ^ (J - j) * 3 ^ b) =
        3 ^ s * (2 ^ (J - j) * 3 ^ (m + b - s)) + (2 ^ (J - j) * c2 + 2 ^ (J - i) * 3 ^ a) := by
      omega
    have e := cancel_mul key (by omega) (by omega)
    have := two_odd (Odd.pow (by decide)) (Odd.pow (by decide)) e
    omega

/-- Endpoint equation at clock `J`: a contact forces `d + 2` odd inputs on the helper and
helper error `corr - 3^(d+2) = 2^(h+2) - 3`. -/
theorem final_eq {h J n d i j : ℕ} (hh : 1 ≤ h) (hJ : h + 3 ≤ J) (hn : 4 * J + 2 ≤ n)
    (hc : 2 ^ J ∣ 9 * 3 ^ n + 2 ^ (h + 2) - 3) (hdn : d < n) (hi : i ≤ J) (hj : j ≤ J)
    (heq : T^[i] (3 ^ n - 1) = T^[j] (3 ^ (n - d) - 1)) :
    shortcutOddCount J (3 ^ (n - d) - 1) = d + 2 ∧
      corr J (3 ^ (n - d) - 1) + 3 = 2 ^ (h + 2) + 3 ^ (d + 2) := by
  have hij := same_clock hi hj (by omega) (by omega) heq
  subst hij
  have hJJ : T^[J] (3 ^ n - 1) = T^[J] (3 ^ (n - d) - 1) := by
    rw [show J = (J - i) + i by omega, iterate_add_apply, iterate_add_apply, heq]
  obtain ⟨hB, -⟩ := RepunitBuyerPath.buyer_path hh hJ hc
  have Fm := repunit_formula J (n - d)
  have cb := corr_le J (3 ^ (n - d) - 1)
  have hb := count_le J (3 ^ (n - d) - 1)
  rw [← hJJ] at Fm
  generalize T^[J] (3 ^ n - 1) = V at Fm hB
  generalize shortcutOddCount J (3 ^ (n - d) - 1) = b at Fm hb ⊢
  generalize corr J (3 ^ (n - d) - 1) = c at Fm cb ⊢
  rw [hB] at Fm
  have h8 : 8 ≤ 2 ^ (h + 2) := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJh : 2 ^ (h + 2) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h23 : 2 ^ J ≤ 3 ^ J := Nat.pow_le_pow_left (by norm_num) J
  have h3b : 3 ^ b ≤ 3 ^ J := Nat.pow_le_pow_right (by norm_num) hb
  have h6 : 6 ^ J ≤ 3 ^ n := (six_le J).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3n : 3 ^ J ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp : n - d + b = n + 2 := by
    rcases lt_trichotomy (n - d + b) (n + 2) with hlt | heq2 | hgt
    · exfalso
      have : 3 ^ (n - d + b) ≤ 3 * 3 ^ n := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 3 ^ (n - d + b) = O at Fm this
      generalize 3 ^ b = Y at Fm h3b
      generalize 6 ^ J = G at cb h6
      generalize 3 ^ n = Z at Fm this h6 h3n
      generalize 2 ^ (h + 2) = E at Fm h8
      omega
    · exact heq2
    · exfalso
      have : 27 * 3 ^ n ≤ 3 ^ (n - d + b) := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add, add_comm]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 3 ^ (n - d + b) = O at Fm this
      generalize 3 ^ b = Y at Fm h3b
      generalize 3 ^ n = Z at Fm this h3n
      generalize 3 ^ J = S at h3b h3n h23
      generalize 2 ^ J = F at hJh h23
      generalize 2 ^ (h + 2) = E at Fm h8 hJh
      omega
  have hb2 : b = d + 2 := by omega
  subst hb2
  rw [hexp, show 3 ^ (n + 2) = 9 * 3 ^ n by rw [pow_add]; norm_num; ring] at Fm
  refine ⟨rfl, ?_⟩
  generalize 3 ^ (d + 2) = Y at Fm ⊢
  generalize 3 ^ n = Z at Fm
  generalize 2 ^ (h + 2) = E at Fm h8 ⊢
  omega

end CollatzConjecture.RepunitUnequalClock

/-! ## Part RepunitEarlierExclusion -/
/-! No earlier repunit contact for the fixed-valuation buyers (`lean-0f65fceda2d5`,
source `n-16bf817f88`, "Fixed-h obstruction at unequal actual clocks").

Hypotheses: `1 ≤ h`, `h + 3 ≤ J`, `4J + 2 ≤ n` and `2^J ∣ 9·3^n + 2^(h+2) - 3`. Write
`Z_u = 3^u - 1` and `T` for the shortcut map.

* `no_contact`: for `h ≤ 2788`, a phase-eligible protected unit power has `d ≥ 1757` and
  `d ≡ 5 mod 6`. Then `T^i(Z_n) ≠ T^j(Z_(n-d))` for all `i, j ≤ J`. The helper's exponent is
  even, so it starts with three even inputs and has `d + 2 ≥ 1759` odd ones. Its error is then
  at least `7·3^1759 - 8·2^1759 > 2^2790 - 3`.
* `no_earlier_small`: for `h ≤ 4`, no earlier exponent `1 ≤ d < n` meets the buyer at any
  clocks `i, j ≤ J`. Odd `d` gives error at least `125`. Even `d` gives at least `49`, and at
  `h = 4` the single remaining word value is excluded exactly. -/

namespace CollatzConjecture.RepunitEarlierExclusion
open Function CollatzConjecture.RepunitAffineWord CollatzConjecture.RepunitUnequalClock

local notation "T" => shortcutStep

/-- `7·3^b` beats `2^2790 + 8·2^b` from `b = 1759` on. -/
lemma big (b : ℕ) (hb : 1759 ≤ b) : 2 ^ 2790 + 8 * 2 ^ b < 7 * 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide +kernel
  | succ b _ ih =>
    rw [pow_succ 2 b, pow_succ 3 b]
    generalize (2 : ℕ) ^ 2790 = W at ih ⊢
    generalize 2 ^ b = X at ih ⊢
    generalize 3 ^ b = Y at ih ⊢
    omega

lemma grow {A B K : ℕ} (b₀ : ℕ) (hK : 2 ≤ K) (h0 : A + K * 2 ^ b₀ < B * 3 ^ b₀) :
    ∀ b, b₀ ≤ b → A + K * 2 ^ b < B * 3 ^ b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact h0
  | succ b _ ih =>
    rw [pow_succ 2 b, pow_succ 3 b]
    rw [show B * (3 ^ b * 3) = 3 * (B * 3 ^ b) by ring, show K * (2 ^ b * 2) = 2 * (K * 2 ^ b) by ring]
    generalize B * 3 ^ b = P at ih ⊢
    generalize K * 2 ^ b = Q at ih ⊢
    omega

lemma eight_dvd {m : ℕ} (hm : m % 2 = 0) : 2 ^ 3 ∣ 3 ^ m - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
  rw [pow_mul]
  norm_num
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp
    (by show 1 % 8 = 9 ^ t % 8; rw [Nat.pow_mod]; norm_num)

lemma three_odd_mod (t : ℕ) : 3 ^ (2 * t + 1) % 8 = 3 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

lemma odd_exp {h n w : ℕ} (hh : 1 ≤ h) (hw : 3 ^ (n + 1) - 1 = 2 ^ (h + 2) * w) : n % 2 = 1 := by
  by_contra hne
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
  have h3 := three_odd_mod t
  obtain ⟨e, he⟩ : 2 ^ 3 ∣ 2 ^ (h + 2) := Nat.pow_dvd_pow 2 (by omega)
  rw [he, mul_assoc] at hw
  generalize 3 ^ (2 * t + 1) = X at h3 hw
  generalize e * w = Q at hw
  norm_num at hw
  omega

/-- The protected-phase obstruction for `1 ≤ h ≤ 2788`. -/
theorem no_contact {h J n d i j : ℕ} (hh : 1 ≤ h) (h2788 : h ≤ 2788) (hJ : h + 3 ≤ J)
    (hn : 4 * J + 2 ≤ n) (hc : 2 ^ J ∣ 9 * 3 ^ n + 2 ^ (h + 2) - 3)
    (hd : 1757 ≤ d) (hd6 : d % 6 = 5) (hdn : d < n) (hi : i ≤ J) (hj : j ≤ J) :
    T^[i] (3 ^ n - 1) ≠ T^[j] (3 ^ (n - d) - 1) := by
  intro heq
  obtain ⟨hb, hcorr⟩ := final_eq hh hJ hn hc hdn hi hj heq
  obtain ⟨-, w, hw, -⟩ := RepunitBuyerPath.buyer_path hh hJ hc
  have hnodd := odd_exp hh hw
  have low := corr_lower_pow (by omega : 3 ≤ J) (eight_dvd (m := n - d) (by omega))
  rw [hb] at low
  have hbig := big (d + 2) (by omega)
  have h2790 : 2 ^ (h + 2) ≤ 2 ^ 2790 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at low
  generalize corr J (3 ^ (n - d) - 1) = c at low hcorr
  generalize (2 : ℕ) ^ 2790 = W at hbig h2790
  generalize 3 ^ (d + 2) = Y at low hbig hcorr
  generalize 2 ^ (d + 2) = X at low hbig
  generalize 2 ^ (h + 2) = E at hcorr h2790
  omega

/-- The `h = 4`, `d = 2` word value is impossible: an odd start with four odd inputs never
has correction `71`. -/
lemma not_71 (k w : ℕ) (hw : ¬ Even w) (ho : shortcutOddCount k w = 4) : corr k w ≠ 71 := by
  intro hc
  cases k with
  | zero => exact absurd ho (by change 0 ≠ 4; omega)
  | succ k =>
    rw [corr_succ, if_neg hw] at hc
    rw [count_succ, if_neg hw] at ho
    have o1 : shortcutOddCount k (T w) = 3 := by omega
    rw [o1] at hc
    generalize T w = y at hc o1
    cases k with
    | zero => exact absurd o1 (by change 0 ≠ 3; omega)
    | succ k =>
      rw [corr_succ] at hc; rw [count_succ] at o1
      by_cases hy : Even y
      · rw [if_pos hy] at hc o1
        generalize T y = y2 at hc o1
        cases k with
        | zero => exact absurd o1 (by change 0 + 0 ≠ 3; omega)
        | succ k =>
          rw [corr_succ] at hc; rw [count_succ] at o1
          by_cases hy2 : Even y2
          · rw [if_pos hy2] at hc; omega
          · rw [if_neg hy2] at hc o1
            have o3 : shortcutOddCount k (T y2) = 2 := by omega
            rw [o3] at hc
            generalize T y2 = y3 at hc o3
            cases k with
            | zero => exact absurd o3 (by change 0 ≠ 2; omega)
            | succ k =>
              rw [corr_succ] at hc; rw [count_succ] at o3
              by_cases hy3 : Even y3
              · rw [if_pos hy3] at hc; norm_num at hc; omega
              · rw [if_neg hy3] at hc o3
                have o4 : shortcutOddCount k (T y3) = 1 := by omega
                rw [o4] at hc; norm_num at hc; omega
      · rw [if_neg hy] at hc o1
        have o2 : shortcutOddCount k (T y) = 2 := by omega
        rw [o2] at hc; norm_num at hc; omega

/-- For `h ≤ 4` no earlier exponent at all meets the buyer at clocks `≤ J`. -/
theorem no_earlier_small {h J n d i j : ℕ} (hh : 1 ≤ h) (h4 : h ≤ 4) (hJ : h + 3 ≤ J)
    (hn : 4 * J + 2 ≤ n) (hc : 2 ^ J ∣ 9 * 3 ^ n + 2 ^ (h + 2) - 3)
    (hd : 1 ≤ d) (hdn : d < n) (hi : i ≤ J) (hj : j ≤ J) :
    T^[i] (3 ^ n - 1) ≠ T^[j] (3 ^ (n - d) - 1) := by
  intro heq
  obtain ⟨hb, hcorr⟩ := final_eq hh hJ hn hc hdn hi hj heq
  obtain ⟨-, w, hw, -⟩ := RepunitBuyerPath.buyer_path hh hJ hc
  have hnodd := odd_exp hh hw
  have hE : 2 ^ (h + 2) ≤ 64 := by
    calc 2 ^ (h + 2) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 64 := by norm_num
  rcases Nat.even_or_odd d with ⟨r, hr⟩ | hdo
  · -- even `d`: odd helper exponent, `Z_m = 2 w'` with `w'` odd
    obtain ⟨t, ht⟩ : ∃ t, n - d = 2 * t + 1 := ⟨(n - d) / 2, by omega⟩
    have hm4 := three_odd_mod t
    obtain ⟨w', hw'⟩ : ∃ w', 3 ^ (n - d) - 1 = 2 ^ 1 * w' := ⟨(3 ^ (n - d) - 1) / 2, by
      rw [ht]; generalize 3 ^ (2 * t + 1) = X at hm4 ⊢; omega⟩
    have hw'o : ¬ Even w' := by
      rw [ht] at hw'; generalize 3 ^ (2 * t + 1) = X at hm4 hw'
      rintro ⟨s, hs⟩; omega
    obtain ⟨l, hl⟩ : ∃ l, J = 1 + l := ⟨J - 1, by omega⟩
    obtain ⟨s1, s2⟩ := shift 1 l w'
    rw [← hw', ← hl] at s1 s2
    have lw := corr_lower l w'
    rw [s1] at hcorr
    rw [hb] at s2
    rw [← s2] at lw
    by_cases h2 : d = 2
    · subst h2
      by_cases h4' : h = 4
      · subst h4'; norm_num at hcorr
        exact not_71 l w' hw'o (by omega) (by omega)
      · have : 2 ^ (h + 2) ≤ 32 := by
          calc 2 ^ (h + 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 32 := by norm_num
        norm_num at hcorr lw; omega
    · have hd4 : 4 ≤ d := by omega
      have g := grow (A := 64) (B := 1) (K := 2) 6 le_rfl (by norm_num) (d + 2) (by omega)
      generalize corr l w' = c at hcorr lw
      generalize 3 ^ (d + 2) = Y at hcorr lw g
      generalize 2 ^ (d + 2) = X at lw g
      generalize 2 ^ (h + 2) = E at hcorr hE
      omega
  · -- odd `d`: even helper exponent, three leading even inputs
    have low := corr_lower_pow (by omega : 3 ≤ J) (eight_dvd (m := n - d) (by
      obtain ⟨r, hr⟩ := hdo; omega))
    rw [hb] at low
    have g := grow (A := 64) (B := 7) (K := 8) 3 (by norm_num) (by norm_num) (d + 2) (by omega)
    norm_num at low
    generalize corr J (3 ^ (n - d) - 1) = c at low hcorr
    generalize 3 ^ (d + 2) = Y at low hcorr g
    generalize 2 ^ (d + 2) = X at low g
    generalize 2 ^ (h + 2) = E at hcorr hE
    omega

end CollatzConjecture.RepunitEarlierExclusion

/-! ## Part Row314RepunitHorizonUnequal -/
/-! Dyadic repunit horizon obstruction at unequal actual clocks (`lean-de1e37f179da`,
sources `n-41751d7ec0` "Whole-class horizon obstruction" and the equal-clock module of
`n-3f9ca41b41`).

`Z_u = 3^u - 1`. If `2 ≤ J`, `4J + 2 ≤ n` and `2^J ∣ 3^(n+1) - 1`, then the buyer's first `J`
parity inputs are even, odd and then only evens, so `2^J T^J(Z_n) = 3^(n+1) - 1` (error `-1`,
one odd input). For every earlier exponent `1 ≤ m < n` and all clocks `i, j ≤ J`,
`T^i(Z_n) ≠ T^j(Z_m)`. Leading-term separation (`RepunitUnequalClock.same_clock`) gives
`i = j`. Comparing at `J` gives `m + b = n + 1`, so the helper's correction is `3^b - 1` with
`b ≥ 2` odd inputs. But the helper starts with an even input, which forces the correction to be
at least `2(3^b - 2^b)`. `horizon_2789` is the integer check that `j = 2789` is the least clock
with `2^(j-1) > 6·3^1757`. -/

namespace CollatzConjecture.Row314RepunitHorizonUnequal
open Function CollatzConjecture.RepunitAffineWord CollatzConjecture.RepunitUnequalClock

local notation "T" => shortcutStep

lemma step_double (y : ℕ) : T (2 * y) = y := by
  show (if Even (2 * y) then 2 * y / 2 else (3 * (2 * y) + 1) / 2) = y
  rw [if_pos (even_two_mul y)]; omega

lemma step_odd (y : ℕ) : T (2 * y + 1) = 3 * y + 2 := by
  have h : ¬ Even (2 * y + 1) := Nat.not_even_iff_odd.mpr ⟨y, rfl⟩
  show (if Even (2 * y + 1) then (2 * y + 1) / 2 else (3 * (2 * y + 1) + 1) / 2) = 3 * y + 2
  rw [if_neg h]; omega

lemma div_iter (k y : ℕ) : T^[k] (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, step_double, ih]

/-- The controlled buyer path: `2^J T^J(Z_n) = 3^(n+1) - 1`. -/
theorem buyer_path {J n : ℕ} (hJ : 2 ≤ J) (hc : 2 ^ J ∣ 3 ^ (n + 1) - 1) :
    2 ^ J * T^[J] (3 ^ n - 1) = 3 ^ (n + 1) - 1 := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K + 2 := ⟨J - 2, by omega⟩
  obtain ⟨N, hN⟩ := hc
  have h4 : 4 ∣ 3 ^ (n + 1) - 1 := ⟨2 ^ K * N, by rw [hN, pow_add]; ring⟩
  have hX : 3 ^ n % 4 = 3 := by
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ] at h4
    obtain ⟨e, he⟩ := h4
    generalize 3 ^ n = X at h1 he ⊢
    omega
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ n = 4 * u + 3 := ⟨3 ^ n / 4, by omega⟩
  have hM : 3 * u + 2 = 2 ^ K * N := by
    have h1 : 4 * (3 * u + 2) = 4 * (2 ^ K * N) := by
      rw [show 4 * (3 * u + 2) = 3 ^ (n + 1) - 1 by rw [pow_succ, hu]; omega, hN, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  have path : T^[K + 2] (3 ^ n - 1) = N := by
    rw [show K + 2 = K + 1 + 1 by omega, iterate_add_apply, iterate_add_apply, iterate_one,
      show 3 ^ n - 1 = 2 * (2 * u + 1) by omega, step_double, step_odd, hM, div_iter]
  rw [path, hN]

lemma two_pow_lt (b : ℕ) (hb : 2 ≤ b) : 2 ^ (b + 1) < 3 ^ b + 1 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b _ ih => rw [pow_succ 2 (b + 1), pow_succ 3 b]; omega

/-- No earlier repunit meets the controlled buyer at any clocks `i, j ≤ J`. -/
theorem horizon {J n m i j : ℕ} (hJ : 2 ≤ J) (hn : 4 * J + 2 ≤ n)
    (hc : 2 ^ J ∣ 3 ^ (n + 1) - 1) (hm : 1 ≤ m) (hmn : m < n) (hi : i ≤ J) (hj : j ≤ J) :
    T^[i] (3 ^ n - 1) ≠ T^[j] (3 ^ m - 1) := by
  intro heq
  have hij := same_clock hi hj (by omega) (by omega) heq
  subst hij
  have hJJ : T^[J] (3 ^ n - 1) = T^[J] (3 ^ m - 1) := by
    rw [show J = (J - i) + i by omega, iterate_add_apply, iterate_add_apply, heq]
  have hB := buyer_path hJ hc
  have Fm := repunit_formula J m
  have cb := corr_le J (3 ^ m - 1)
  have hb := count_le J (3 ^ m - 1)
  have h2 : 2 ^ 1 ∣ 3 ^ m - 1 := by
    have := Nat.one_le_pow m 3 (by norm_num)
    have hodd : 3 ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    exact ⟨(3 ^ m - 1) / 2, by omega⟩
  have low := corr_lower_pow (by omega : 1 ≤ J) h2
  rw [← hJJ] at Fm
  generalize T^[J] (3 ^ n - 1) = V at Fm hB
  generalize shortcutOddCount J (3 ^ m - 1) = b at Fm hb low
  generalize corr J (3 ^ m - 1) = c at Fm cb low
  rw [hB] at Fm
  have h3b : 3 ^ b ≤ 3 ^ J := Nat.pow_le_pow_right (by norm_num) hb
  have h6 : 6 ^ J ≤ 3 ^ n := (six_le J).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3n : 3 ^ J ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn1 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
  have hZ : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hexp : m + b = n + 1 := by
    rcases lt_trichotomy (m + b) (n + 1) with hlt | heq2 | hgt
    · exfalso
      have : 3 ^ (m + b) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hb1 : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
      generalize 3 ^ (m + b) = O at Fm this
      generalize 3 ^ b = Y at Fm hb1 h3b
      generalize 6 ^ J = G at cb h6
      generalize 3 ^ (n + 1) = W at Fm hn1
      generalize 3 ^ n = Z at this h6 h3n hn1 hZ
      omega
    · exact heq2
    · exfalso
      have : 9 * 3 ^ n ≤ 3 ^ (m + b) := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, add_comm]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 3 ^ (m + b) = O at Fm this
      generalize 3 ^ b = Y at Fm h3b
      generalize 3 ^ (n + 1) = W at Fm hn1
      generalize 3 ^ n = Z at this h3n hn1 hZ
      generalize 3 ^ J = S at h3b h3n
      omega
  rw [hexp] at Fm
  have hb2 : 2 ≤ b := by omega
  have g := two_pow_lt b hb2
  rw [pow_succ] at g
  norm_num at low
  have hW : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (n + 1) = W at Fm hW
  generalize 3 ^ b = Y at Fm low g
  generalize 2 ^ b = X at low g
  omega

/-- The finite parity horizon: `2789` is the least `j` with `2^(j-1) > 6·3^1757`. -/
theorem horizon_2789 : 2 ^ 2787 ≤ 6 * 3 ^ 1757 ∧ 6 * 3 ^ 1757 < 2 ^ 2788 := by
  constructor <;> decide +kernel

end CollatzConjecture.Row314RepunitHorizonUnequal
