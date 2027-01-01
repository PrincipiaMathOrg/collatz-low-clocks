import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric

/-!
# Sibling clock: uniform far/opposite closure for all `P ≥ 8`

Abstract integer form of paper note `n-b8ef6c67a4`, part
`lean-cdc303bbd64b`.  Setting
`SiblingClockParametric.SiblingClockTuple P h m d p q B w`, `P ≥ 8`,
`wplus = (19 * 2^(P-3) + 229) / 13`,
`wminus = (5 * 2^(P-2) + 55) / 17` (natural division).

* FAR (`q = P`, `p + m < P`): `w ≤ 0` and `-w < wminus`.
* NEAR (`q ≤ p`, so `p = P`), `D = 3^(h+2+d) - 2^(P+m-q)`:
  opposite `w > wplus`, `D > 0` is impossible unconditionally;
  opposite `-w > wminus`, `E = -D > 0` forces `E ∈ {7, 13}`,
  under the explicit hypothesis `(H5)` excluding `2^t - 3^a = 5`
  for `a ≥ 9` (the `SiblingClockEight` contrapositive input of the
  paper proof, carried as a hypothesis here, never an axiom;
  `a ≤ 8` is finite: only `a = 3`, `t = 5`, killed by the product
  bound).

No Step/S claim is made; the clock-to-Step bridge stays unproved.
-/

namespace SiblingFarOppositeUniform

open SiblingClockParametric

/-- `3^a` modulo 8 is `1` or `3`. -/
theorem three_pow_mod8 (a : ℕ) :
    ∃ k : ℤ, (3 : ℤ) ^ a = 8 * k + 1 ∨ (3 : ℤ) ^ a = 8 * k + 3 := by
  induction a with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨3 * k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨3 * k + 1, Or.inl (by rw [pow_succ, hk]; ring)⟩

/-- `2^t` modulo 3 is `1` or `2`. -/
theorem two_pow_mod3 (t : ℕ) :
    ∃ k : ℤ, (2 : ℤ) ^ t = 3 * k + 1 ∨ (2 : ℤ) ^ t = 3 * k + 2 := by
  induction t with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ n ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · exact ⟨2 * k, Or.inr (by rw [pow_succ, hk]; ring)⟩
    · exact ⟨2 * k + 1, Or.inl (by rw [pow_succ, hk]; ring)⟩

/-- `9^k` modulo 4 is `1`. -/
theorem pow9_mod4 (k : ℕ) : ∃ j : ℤ, (9 : ℤ) ^ k = 4 * j + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨9 * j + 2, by rw [pow_succ, hj]; ring⟩

/-- Catalan-type elementary step: `3^a - 2^t = 1` with `a ≥ 2`
forces `a = 2` (parity, then factor `(3^k - 1)(3^k + 1) = 2^t`). -/
theorem gap_one (a t : ℕ) (ha : 2 ≤ a)
    (h : (3 : ℤ) ^ a - (2 : ℤ) ^ t = 1) : a = 2 := by
  have hnat : 3 ^ a = 2 ^ t + 1 := by
    have hcast : ((3 ^ a : ℕ) : ℤ) = ((2 ^ t + 1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  -- `a` is even: odd `a ≥ 3` gives `3^a ≡ 3 (mod 4)`, but
  -- `2^t + 1 ≡ 1 (mod 4)` for `t ≥ 2`, and `t ≤ 1` is too small.
  have haeven : Even a := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := pow9_mod4 k
    have hmod : (3 : ℤ) ^ a = 4 * (3 * j) + 3 := by
      have e1 : (3 : ℤ) ^ (2 * k) = (9 : ℤ) ^ k := by
        rw [pow_mul]
        norm_num
      rw [hk, pow_add, e1, hj]
      ring
    by_cases ht : 2 ≤ t
    · obtain ⟨l, hl⟩ : ∃ l : ℤ, (2 : ℤ) ^ t = 4 * l := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        exact ⟨(2 : ℤ) ^ s, by rw [pow_add]; ring⟩
      omega
    · have h3a : (9 : ℤ) ≤ (3 : ℤ) ^ a := by
        calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
          _ ≤ (3 : ℤ) ^ a :=
              pow_le_pow_right₀ (by norm_num) ha
      have h2t : (2 : ℤ) ^ t ≤ 2 := by
        calc (2 : ℤ) ^ t ≤ (2 : ℤ) ^ 1 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 2 := by norm_num
      linarith
  obtain ⟨k, hk⟩ := haeven
  have hk1 : 1 ≤ k := by omega
  -- Factor in ℕ: `(3^k - 1) * (3^k + 1) = 2^t`.
  have hfac : (3 ^ k - 1) * (3 ^ k + 1) = 2 ^ t := by
    have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    have e : 3 ^ a = (3 ^ k) ^ 2 := by
      rw [hk, pow_add]
      ring
    have hfacZ : (((3 ^ k - 1 : ℕ)) : ℤ) * (((3 ^ k + 1 : ℕ)) : ℤ) =
        ((2 ^ t : ℕ) : ℤ) := by
      rw [Nat.cast_sub h3k]
      push_cast
      have hnatZ : ((3 ^ a : ℕ) : ℤ) = ((2 ^ t + 1 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      have eZ : ((3 ^ a : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) ^ 2 := by
        rw [← Nat.cast_pow, e]
      push_cast at hnatZ
      nlinarith [hnatZ, eZ]
    exact_mod_cast hfacZ
  have hdvd : 3 ^ k - 1 ∣ 2 ^ t := ⟨3 ^ k + 1, hfac.symm⟩
  obtain ⟨r, _hr, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have h3k3 : 3 ≤ 3 ^ k := by
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hr1 : 1 ≤ r := by
    by_contra hr0
    interval_cases r
    simp at hr
    omega
  have hrle : r ≤ 1 := by
    by_contra hr2
    push Not at hr2
    -- `3^k - 1 = 2^r` divisible by 4, and `3^k + 1 = 2^r + 2`;
    -- product `2^t` then has an odd factor `2^(r-1) + 1 > 1` after
    -- removing `2^(r+1)`, contradiction via mod 4 of the cofactor.
    have hdvd2 : 3 ^ k + 1 ∣ 2 ^ t := ⟨3 ^ k - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨s, _hs, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    have hdiff : 2 ^ s = 2 ^ r + 2 := by omega
    have hs2 : 2 ≤ s := by
      by_contra hs1
      interval_cases s <;> omega
    have hmod4 : (2 : ℕ) ^ s % 4 = 0 := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
      rw [pow_add]
      omega
    have hmod4r : (2 : ℕ) ^ r % 4 = 0 := by
      obtain ⟨u, rfl⟩ : ∃ u, r = u + 2 := ⟨r - 2, by omega⟩
      rw [pow_add]
      omega
    omega
  interval_cases r
  simp at hr
  have hk_eq : k = 1 := by
    by_contra hk2
    have h9 : 9 ≤ 3 ^ k := by
      calc (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- Small positive gap `0 < 3^a - 2^t ≤ 5`, `a ≥ 2`: either
`a = 2` or the gap is `3` (killed separately mod 3). -/
theorem gap_pos_small (a t : ℕ) (ha : 2 ≤ a)
    (hpos : 0 < (3 : ℤ) ^ a - (2 : ℤ) ^ t)
    (hle : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≤ 5) :
    a = 2 ∨ (3 : ℤ) ^ a - (2 : ℤ) ^ t = 3 := by
  by_cases ht : 3 ≤ t
  · obtain ⟨k, hk | hk⟩ := three_pow_mod8 a
    · obtain ⟨l, hl⟩ : ∃ l : ℤ, (2 : ℤ) ^ t = 8 * l := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
        exact ⟨(2 : ℤ) ^ s, by rw [pow_add]; ring⟩
      have hD : (3 : ℤ) ^ a - (2 : ℤ) ^ t = 1 := by omega
      exact Or.inl (gap_one a t ha hD)
    · obtain ⟨l, hl⟩ : ∃ l : ℤ, (2 : ℤ) ^ t = 8 * l := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
        exact ⟨(2 : ℤ) ^ s, by rw [pow_add]; ring⟩
      right
      omega
  · interval_cases t
    · -- `3^a ≤ 6`, impossible for `a ≥ 2`
      have h9 : (9 : ℤ) ≤ 3 ^ a := by
        have hnat : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        have hcast : ((3 ^ 2 : ℕ) : ℤ) ≤ ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      norm_num at hpos hle
      linarith
    · have h9 : (9 : ℤ) ≤ 3 ^ a := by
        have hnat : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        have hcast : ((3 ^ 2 : ℕ) : ℤ) ≤ ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      norm_num at hpos hle
      linarith
    · -- `3^a ≤ 9` and `≥ 9`, so `a = 2`
      left
      by_contra ha2
      have h27 : (27 : ℤ) ≤ 3 ^ a := by
        have hnat : 3 ^ 3 ≤ 3 ^ a :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcast : ((3 ^ 3 : ℕ) : ℤ) ≤ ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      norm_num at hpos hle
      linarith

/-- Small positive gap `0 < 2^t - 3^a ≤ 13`, `a ≥ 2`:
the gap is `5`, `7`, or `13`. -/
theorem gap_neg_small (a t : ℕ) (ha : 2 ≤ a)
    (hpos : 0 < (2 : ℤ) ^ t - (3 : ℤ) ^ a)
    (hle : (2 : ℤ) ^ t - (3 : ℤ) ^ a ≤ 13) :
    (2 : ℤ) ^ t - (3 : ℤ) ^ a = 5 ∨
    (2 : ℤ) ^ t - (3 : ℤ) ^ a = 7 ∨
    (2 : ℤ) ^ t - (3 : ℤ) ^ a = 13 := by
  have ht : 4 ≤ t := by
    by_contra ht3
    interval_cases t <;>
      · have h9 : (9 : ℤ) ≤ 3 ^ a := by
          have hnat : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
          have hcast : ((3 ^ 2 : ℕ) : ℤ) ≤ ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
        norm_num at hpos
        linarith
  obtain ⟨k, hk | hk⟩ := three_pow_mod8 a <;>
    · obtain ⟨l, hl⟩ : ∃ l : ℤ, (2 : ℤ) ^ t = 8 * l := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
        exact ⟨(2 : ℤ) ^ s, by rw [pow_add]; ring⟩
      omega

/-- Common bounds extracted from a sibling clock tuple. -/
theorem tuple_bounds (P h m d p q : ℕ) (B w : ℤ)
    (htuple : SiblingClockTuple P h m d p q B w) :
    d ≤ p ∧ max p q = P ∧ -(2 : ℤ) ^ d ≤ B ∧
      B ≤ (2 : ℤ) ^ p * 3 ^ d ∧
      (9 : ℤ) * 3 ^ d ≤ 3 ^ (h + 2 + d) ∧
      (3 ^ (h + 2 + d) * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p := by
  obtain ⟨hdp, hmax, hB1, hB2, heq⟩ := htuple
  have h3d : (0 : ℤ) < 3 ^ d := pow_pos (by norm_num) d
  have h2pd : (2 : ℤ) ^ (p - d) ≤ 2 ^ p := by
    have hnat : 2 ^ (p - d) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((2 ^ (p - d) : ℕ) : ℤ) ≤ ((2 ^ p : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hB : B ≤ (2 : ℤ) ^ p * 3 ^ d := by
    have h1 : (3 : ℤ) ^ d * (2 ^ (p - d) - 1) ≤ 3 ^ d * 2 ^ p := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt h3d)
      linarith [h2pd, pow_pos (show (0 : ℤ) < 2 by norm_num) p]
    have h2p : (0 : ℤ) < 2 ^ p := pow_pos (by norm_num) p
    nlinarith [hB2, h1, h2p]
  have hS : (9 : ℤ) * 3 ^ d ≤ 3 ^ (h + 2 + d) := by
    have e : (3 : ℤ) ^ (h + 2 + d) = 9 * 3 ^ h * 3 ^ d := by
      rw [pow_add, pow_add]
      ring
    rw [e]
    have hh : (1 : ℤ) ≤ 3 ^ h := one_le_pow₀ (by norm_num)
    nlinarith [h3d, hh, mul_pos h3d (show (0 : ℤ) < 9 by norm_num)]
  exact ⟨hdp, hmax, hB1, hB, hS, heq⟩

set_option maxHeartbeats 1600000 in
/-- FAR case: `q = P`, `p + m < P` gives `w ≤ 0` and
`-w < wminus = (5 * 2^(P-2) + 55) / 17`. -/
theorem far (P h m d p : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p P B w)
    (hfar : p + m < P) :
    w ≤ 0 ∧ -w < (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  obtain ⟨hdp, _hmax, hB1, hB, hS, heq⟩ := tuple_bounds P h m d p P B w htuple
  set Q : ℤ := 2 ^ P with hQdef
  set R : ℤ := 3 ^ d with hRdef
  set S : ℤ := 3 ^ (h + 2 + d) with hSdef
  have hQpos : 0 < Q := pow_pos (by norm_num) P
  have hQ256 : 256 ≤ Q := by
    have hnat : 2 ^ 8 ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP
    have hcast : ((2 ^ 8 : ℕ) : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have h2dR : (2 : ℤ) ^ d ≤ R := by
    have hnat : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
    have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((3 ^ d : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have h2p : 2 * (2 : ℤ) ^ p ≤ Q := by
    have hnat : 2 ^ (p + 1) ≤ 2 ^ P :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((2 ^ (p + 1) : ℕ) : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [pow_succ] at hcast
    linarith
  have h2pm : 2 * (2 : ℤ) ^ (p + m) ≤ Q := by
    have hnat : 2 ^ (p + m + 1) ≤ 2 ^ P :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((2 ^ (p + m + 1) : ℕ) : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [pow_succ] at hcast
    linarith
  -- Clock equation rearranged: `w * F = -2^p - B * Q`,
  -- `F = S * Q - 2^(p+m) > 0`.
  have hpow : (2 : ℤ) ^ (p + m) = 2 ^ p * 2 ^ m := by rw [pow_add]
  have hF_eq : w * (S * Q - (2 : ℤ) ^ (p + m)) = -(2 : ℤ) ^ p - B * Q := by
    rw [hpow]
    linear_combination heq
  have hSQ : 9 * R * Q ≤ S * Q :=
    mul_le_mul_of_nonneg_right hS (le_of_lt hQpos)
  have hFpos : 0 < S * Q - (2 : ℤ) ^ (p + m) := by
    nlinarith [hSQ, h2pm, hQpos, hR1, mul_pos hQpos hR1]
  constructor
  · by_contra hw
    push Not at hw
    have hw1 : 1 ≤ w := hw
    have h1 : S * Q - (2 : ℤ) ^ (p + m) ≤ w * (S * Q - (2 : ℤ) ^ (p + m)) := by
      nlinarith [hFpos, hw1]
    have h2 : -(2 : ℤ) ^ p - B * Q ≤ R * Q := by
      have hBQ : -B * Q ≤ R * Q := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hQpos)
        linarith [hB1, h2dR]
      have h2ppos : (0 : ℤ) < 2 ^ p := pow_pos (by norm_num) p
      nlinarith [hBQ, h2ppos]
    nlinarith [hF_eq, h1, h2, hSQ, h2pm, hQpos, hR1, mul_pos hQpos hR1]
  · -- `68 * (-w) < 5 * Q`, then compare with `wminus`.
    have h68 : 68 * (-w) < 5 * Q := by
      by_cases hw0 : -w ≤ 0
      · nlinarith [hQpos]
      · push Not at hw0
        have hmul : (68 * (-w)) * (S * Q - (2 : ℤ) ^ (p + m)) <
            (5 * Q) * (S * Q - (2 : ℤ) ^ (p + m)) := by
          have h2B : 2 * B ≤ Q * R := by
            nlinarith [hB, h2p, hR1, mul_nonneg (sub_nonneg.mpr h2p) (by linarith : (0:ℤ) ≤ R)]
          have hBQ : 136 * (B * Q) ≤ 68 * Q ^ 2 * R := by
            nlinarith [h2B, hQpos, mul_pos hQpos hQpos]
          have hF2 : 10 * Q * (S * Q - (2 : ℤ) ^ (p + m)) ≥
              90 * Q ^ 2 * R - 5 * Q ^ 2 := by
            nlinarith [hSQ, h2pm, hQpos, mul_pos hQpos hQpos]
          have hnum : 136 * (-(w * (S * Q - (2 : ℤ) ^ (p + m)))) <
              10 * Q * (S * Q - (2 : ℤ) ^ (p + m)) := by
            rw [hF_eq]
            nlinarith [hBQ, hF2, h2p, hQ256, hR1, hQpos,
              sq_nonneg Q, mul_pos hQpos hQpos]
          nlinarith [hnum]
        exact lt_of_mul_lt_mul_right hmul (le_of_lt hFpos)
    -- `17 * wminus > 5 * 2^(P-2)` and `Q = 4 * 2^(P-2)`.
    have hQY : Q = 4 * (2 : ℤ) ^ (P - 2) := by
      have hpow : (2 : ℤ) ^ P = (2 : ℤ) ^ (P - 2) * (2 : ℤ) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hQdef, hpow]
      ring
    have hwm : 5 * (2 : ℕ) ^ (P - 2) < 17 * ((5 * 2 ^ (P - 2) + 55) / 17) := by
      set Y : ℕ := (2 : ℕ) ^ (P - 2) with hYdef
      omega
    have hwmz : 5 * (2 : ℤ) ^ (P - 2) <
        17 * (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
      have hcast : ((5 * (2 : ℕ) ^ (P - 2) : ℕ) : ℤ) <
          ((17 * ((5 * 2 ^ (P - 2) + 55) / 17) : ℕ) : ℤ) := by
        exact_mod_cast hwm
      push_cast at hcast
      exact hcast
    nlinarith [h68, hQY, hwmz]

/-- NEAR setup: `q ≤ p` forces `p = P` and
`w * D + B = -u`, `u = 2^(P-q)`, `D = 3^(h+2+d) - 2^(P+m-q)`,
with product bound `-u - B ≤ 2^P - 1`. -/
theorem near_eq (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (hnear : q ≤ p) :
    p = P ∧
    w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)) + B =
      -((2 : ℤ) ^ (P - q)) ∧
    -((2 : ℤ) ^ (P - q)) - B ≤ (2 : ℤ) ^ P - 1 := by
  obtain ⟨hdp, hmax, hB1, _hB, _hS, heq⟩ := tuple_bounds P h m d p q B w htuple
  have hpP : p = P := by omega
  rw [hpP] at heq
  refine ⟨hpP, ?_, ?_⟩
  · have hPq : (2 : ℤ) ^ P = (2 : ℤ) ^ (P - q) * 2 ^ q := by
      rw [← pow_add]
      congr 1
      omega
    have ht2 : (2 : ℤ) ^ (P + m - q) = (2 : ℤ) ^ m * (2 : ℤ) ^ (P - q) := by
      rw [← pow_add]
      congr 1
      omega
    have hzero :
        (w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)) + B +
          (2 : ℤ) ^ (P - q)) * 2 ^ q = 0 := by
      rw [ht2]
      linear_combination heq + (w * (2 : ℤ) ^ m - 1) * hPq
    have hq0 : (2 : ℤ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
    have := (mul_eq_zero.mp hzero).resolve_right hq0
    linarith
  · have h2dP : (2 : ℤ) ^ d ≤ 2 ^ P := by
      have hnat : 2 ^ d ≤ 2 ^ P :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hu1 : (1 : ℤ) ≤ 2 ^ (P - q) := one_le_pow₀ (by norm_num)
    linarith [hB1, h2dP, hu1]

/-- NEAR opposite, positive side: `w > wplus` and `D > 0`
is impossible, unconditionally. -/
theorem near_opposite_pos (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (hnear : q ≤ p)
    (hopp : (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) < w)
    (hDpos : 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)) :
    False := by
  obtain ⟨_hpP, hEq, hprod⟩ := near_eq P h m d p q B w hP htuple hnear
  set D : ℤ := (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) with hDdef
  have hwD : w * D ≤ (2 : ℤ) ^ P - 1 := by linarith [hEq, hprod]
  -- Size bound `D ≤ 5`.
  have hD5 : D ≤ 5 := by
    by_contra hD6
    push Not at hD6
    have hsize : 6 * ((((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1) >
        (2 : ℤ) ^ P - 1 := by
      have hQY : (2 : ℤ) ^ P = 8 * (2 : ℤ) ^ (P - 3) := by
        obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
        rw [show n + 8 - 3 = n + 5 by omega, pow_add, pow_add]
        ring
      have hnat : (2 : ℕ) ^ P - 1 <
          6 * ((19 * 2 ^ (P - 3) + 229) / 13 + 1) := by
        have hY : (2 : ℕ) ^ P = 8 * 2 ^ (P - 3) := by
          obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
          rw [show n + 8 - 3 = n + 5 by omega, pow_add, pow_add]
          ring
        omega
      have hcast : (((2 : ℕ) ^ P - 1 : ℕ) : ℤ) <
          ((6 * ((19 * 2 ^ (P - 3) + 229) / 13 + 1) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (Nat.one_le_two_pow)] at hcast
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one] at hcast
      exact hcast
    have hwpos : 0 < w := by
      have hwp : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
        positivity
      linarith
    have hmul : 6 * ((((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1) ≤ w * D := by
      have h1 : (6 : ℤ) ≤ D := hD6
      have h2 : (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1 ≤ w := by
        linarith [hopp]
      have h3 : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1 := by
        positivity
      calc 6 * ((((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1)
          = ((((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1) * 6 := by ring
        _ ≤ w * D := mul_le_mul h2 h1 (by norm_num) (le_of_lt hwpos)
    linarith [hwD, hsize, hmul]
  -- Classification: `a = 2` (so `d = 0`) or `D = 3` (mod 3 kill).
  have ha2 : 2 ≤ h + 2 + d := by omega
  rcases gap_pos_small (h + 2 + d) (P + m - q) ha2 hDpos hD5 with ha | hD3
  · have hd0 : d = 0 := by omega
    obtain ⟨hdp, _hmax, hB1, _hB, _hS, _heq⟩ :=
      tuple_bounds P h m d p q B w htuple
    rw [hd0] at hB1
    norm_num at hB1
    have hu1 : (1 : ℤ) ≤ 2 ^ (P - q) := one_le_pow₀ (by norm_num)
    have hwpos : 0 < w := by
      have hwp : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
        positivity
      linarith
    have hprodpos : 0 < w * D := mul_pos hwpos hDpos
    linarith [hEq, hB1, hu1, hprodpos]
  · -- `D = 3`: `3^a` divisible by 3, `2^t` not.
    obtain ⟨k, hk | hk⟩ := two_pow_mod3 (P + m - q)
    · have h3dvd : ∃ j : ℤ, (3 : ℤ) ^ (h + 2 + d) = 3 * j := by
        refine ⟨(3 : ℤ) ^ (h + 1 + d), ?_⟩
        rw [show h + 2 + d = (h + 1 + d) + 1 by omega, pow_succ]
        ring
      obtain ⟨j, hj⟩ := h3dvd
      omega
    · have h3dvd : ∃ j : ℤ, (3 : ℤ) ^ (h + 2 + d) = 3 * j := by
        refine ⟨(3 : ℤ) ^ (h + 1 + d), ?_⟩
        rw [show h + 2 + d = (h + 1 + d) + 1 by omega, pow_succ]
        ring
      obtain ⟨j, hj⟩ := h3dvd
      omega

/-- NEAR opposite, negative side: `-w > wminus` and `E = -D > 0`
forces `E ∈ {7, 13}`, under explicit `(H5)`. -/
theorem near_opposite_neg (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (hnear : q ≤ p)
    (hopp : (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) < -w)
    (hEpos : 0 < (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d))
    (H5 : ∀ a t : ℕ, 9 ≤ a → (2 : ℤ) ^ t - (3 : ℤ) ^ a ≠ 5) :
    (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) = 7 ∨
    (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) = 13 := by
  obtain ⟨_hpP, hEq, hprod⟩ := near_eq P h m d p q B w hP htuple hnear
  set E : ℤ := (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) with hEdef
  have hprodE : E * (-w) ≤ (2 : ℤ) ^ P - 1 := by
    have : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)) = E * (-w) := by
      ring
    linarith [hEq, hprod, this]
  -- Size bound `E ≤ 13`.
  have hE13 : E ≤ 13 := by
    by_contra hE14
    push Not at hE14
    have hsize : 14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) >
        (2 : ℤ) ^ P - 1 := by
      have hnat : (2 : ℕ) ^ P - 1 <
          14 * ((5 * 2 ^ (P - 2) + 55) / 17 + 1) := by
        have hY : (2 : ℕ) ^ P = 4 * 2 ^ (P - 2) := by
          obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
          rw [show n + 8 - 2 = n + 6 by omega, pow_add, pow_add]
          ring
        omega
      have hcast : (((2 : ℕ) ^ P - 1 : ℕ) : ℤ) <
          ((14 * ((5 * 2 ^ (P - 2) + 55) / 17 + 1) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (Nat.one_le_two_pow)] at hcast
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one] at hcast
      exact hcast
    have hwpos : 0 < -w := by
      have hwm : (0 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
        positivity
      linarith
    have hmul : 14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) ≤
        E * (-w) := by
      have h1 : (14 : ℤ) ≤ E := hE14
      have h2 : (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1 ≤ -w := by
        linarith [hopp]
      calc 14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1)
          = ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) * 14 := by ring
        _ ≤ (-w) * E :=
            mul_le_mul h2 h1 (by norm_num) (le_of_lt hwpos)
        _ = E * (-w) := by ring
    linarith [hprodE, hsize, hmul]
  have ha2 : 2 ≤ h + 2 + d := by omega
  rcases gap_neg_small (h + 2 + d) (P + m - q) ha2 hEpos hE13 with
    hE5 | hE7 | hE13'
  · -- `E = 5`: `(H5)` for `a ≥ 9`; finite `a ≤ 8` only `a = 3, t = 5`.
    exfalso
    by_cases ha9 : 9 ≤ h + 2 + d
    · exact H5 (h + 2 + d) (P + m - q) ha9 hE5
    · have ht12 : P + m - q ≤ 12 := by
        by_contra ht13
        push Not at ht13
        have h2t : (8192 : ℤ) ≤ 2 ^ (P + m - q) := by
          have hnat : 2 ^ 13 ≤ 2 ^ (P + m - q) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hcast : ((2 ^ 13 : ℕ) : ℤ) ≤ ((2 ^ (P + m - q) : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          linarith
        have h3a : (3 : ℤ) ^ (h + 2 + d) ≤ 6561 := by
          have hnat : 3 ^ (h + 2 + d) ≤ 3 ^ 8 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hcast : ((3 ^ (h + 2 + d) : ℕ) : ℤ) ≤ ((3 ^ 8 : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          linarith
        linarith [hE5, h2t, h3a]
      have hcase : h + 2 + d = 3 ∧ P + m - q = 5 := by
        set a := h + 2 + d with ha_def
        set t := P + m - q with ht_def
        interval_cases a <;> interval_cases t <;> norm_num at hE5 <;> norm_num
      obtain ⟨ha3, _ht5⟩ := hcase
      have hd1 : d ≤ 1 := by omega
      obtain ⟨_hdp, _hmax, hB1, _hB, _hS, _heq⟩ :=
        tuple_bounds P h m d p q B w htuple
      have h2d : (2 : ℤ) ^ d ≤ 2 := by
        have hnat : 2 ^ d ≤ 2 ^ 1 :=
          Nat.pow_le_pow_right (by norm_num) hd1
        have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((2 ^ 1 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hu1 : (1 : ℤ) ≤ 2 ^ (P - q) := one_le_pow₀ (by norm_num)
      have hwm22 : (22 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
        have hnat : 22 ≤ (5 * 2 ^ (P - 2) + 55) / 17 := by
          have hY : 64 ≤ (2 : ℕ) ^ (P - 2) := by
            calc (64 : ℕ) = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ (P - 2) :=
                  Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      have hw23 : 23 ≤ -w := by linarith [hopp, hwm22]
      have hEeq : E = 5 := by
        rw [hEdef]
        exact hE5
      have hprod115 : (115 : ℤ) ≤ E * (-w) := by
        rw [hEeq]
        nlinarith [hw23]
      have hprodle : E * (-w) ≤ 1 := by
        have : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)) =
            E * (-w) := by ring
        linarith [hEq, hB1, h2d, hu1, this]
      linarith
  · exact Or.inl hE7
  · exact Or.inr hE13'

end SiblingFarOppositeUniform
