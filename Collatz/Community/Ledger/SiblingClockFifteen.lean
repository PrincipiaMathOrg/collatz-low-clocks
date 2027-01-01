import Mathlib
import Collatz.Community.Ledger.SiblingClockEleven
import Collatz.Community.Ledger.SiblingClockParametric

/-!
# Sibling e=0 abstract clock at `P = 15`: exact range `-2412 ≤ w ≤ 6004`, modulo exotic gaps

Part `lean-a0181ba3ee47`. Setting `SiblingClockParametric.SiblingClockTuple 15 h m d p q B w`
(paper n-b554810ad9), conditional on the exotic-difference exclusions as explicit
bound+congruence hypotheses: (H1) no `a ≥ 17, t` with `0 < 2^t - 3^a ≤ 796`,
`(2^t - 3^a) % 8 ∈ {5, 7}`, `3 ∤ 2^t - 3^a`; (H2) no `a ≥ 17, t` with
`0 < 3^a - 2^t ≤ 1982`, `(3^a - 2^t) % 8 ∈ {1, 3}`, `3 ∤ 3^a - 2^t`;
(H3) no `a ≥ 17, t` with `2^t - 3^a ∈ {7, 13}` (opposite-sign remainder; for
`a ≤ 16` it is killed by `d ≤ 14`). No Step / S-membership claim. Both ends
attained by `SiblingClockParametric.attain` at `P = 15` (`w+ = 6004`, `w- = 2412`).

Proof adapts `SiblingClockFourteen`: `a = 2` by `case_two8`; far `q > p + m` by
`far8` split at `d ≤ 1 / 2 / 3 / 7 / ≥ 8`; near `q ≤ p = 15` gives
`w D + B = -2^(15-q)`, `D = 3^a - 2^t`, `N = 3^d (2^(15-d) - 1) ≤ 4782969 = 3^14`.
Same-sign: `|w| |D| = u + B ≤ N`, so `w ≥ 6005` forces `E = -D ≤ 796` and
`w ≤ -2413` forces `D ≤ 1982`; at `a ≥ 17` the mod-8/mod-3 shape is automatic
and H1/H2 apply; `a ≤ 16` dies by `2414 D ≤ 3^a + N - 32768` /
`6004 E ≤ 3^a + N - 32768` and `two_pow_gap8` (bottlenecks `D = 17` at `a = 4`,
`E = 13` at `a = 5`). Opposite: `w ≥ 6005, D > 0` forces `D ≤ 5`, impossible;
`w ≤ -2413, D < 0` forces `E ≤ 13`, classified to `E ∈ {5, 7, 13}`, with
`E = 5, 7` impossible at `a ≥ 3` and `E = 13` killed for `a ≤ 16` by `d ≤ 14`,
leaving exactly H3.
-/

namespace SiblingClockFifteen

open SiblingSharpClockFive SiblingClockSix SiblingClockSeven SiblingClockEight
  SiblingClockParametric

private lemma N_facts15 (d : ℕ) (hd : d ≤ 15) :
    (3:ℤ)^d * (2^(15-d) - 1) ≤ 4782969 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 49149) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 73719) ∧ (d ≤ 3 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 110565) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 165807) ∧ (d ≤ 5 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 248589) ∧
    (d ≤ 6 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 372519) ∧ (d ≤ 7 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 557685) ∧
    (d ≤ 8 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 833247) ∧ (d ≤ 9 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 1240029) ∧
    (d ≤ 10 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 1830519) ∧
    (d ≤ 11 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 2657205) ∧
    (d ≤ 12 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 3720087) ∧
    (d ≤ 13 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 4782969) ∧
    (d ≤ 14 → (3:ℤ)^d * (2^(15-d) - 1) ≤ 4782969) ∧
    (2:ℤ)^d ≤ 32768 ∧ (d ≤ 1 → (2:ℤ)^d ≤ 2) ∧ (d ≤ 14 → (2:ℤ)^d ≤ 16384) := by
  interval_cases d <;> norm_num

private lemma N_mono15 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 15) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(15-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(15-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- Mod-8/mod-3 shape of `E = 2^t - 3^a` at `a ≥ 1`, `t ≥ 6`. -/
private lemma gap_shape_E (a t : ℕ) (ha : 1 ≤ a) (ht : 6 ≤ t) :
    (((2:ℤ)^t - 3^a) % 8 = 5 ∨ ((2:ℤ)^t - 3^a) % 8 = 7) ∧ ¬ (3:ℤ) ∣ (2:ℤ)^t - 3^a := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 6 := ⟨t - 6, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+6) = 2^t' * 64 := by rw [pow_add]; norm_num
  rw [e1] at hk ⊢
  rw [e2] at hj ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  omega

/-- Mod-8/mod-3 shape of `D = 3^a - 2^t` at `a ≥ 1`, `t ≥ 6`. -/
private lemma gap_shape_D (a t : ℕ) (ha : 1 ≤ a) (ht : 6 ≤ t) :
    (((3:ℤ)^a - 2^t) % 8 = 1 ∨ ((3:ℤ)^a - 2^t) % 8 = 3) ∧ ¬ (3:ℤ) ∣ (3:ℤ)^a - 2^t := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 6 := ⟨t - 6, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+6) = 2^t' * 64 := by rw [pow_add]; norm_num
  rw [e1] at hk ⊢
  rw [e2] at hj ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  omega


private lemma near15 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd15 : d ≤ 15)
    (hq15 : q ≤ 15) (hqt : 15 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 32768 ≤ 3^d * (2^(15-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(15-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hex1 : 0 < w → ¬ (17 ≤ a ∧ 0 < (2:ℤ)^t - 3^a ∧ (2:ℤ)^t - 3^a ≤ 796 ∧
      (((2:ℤ)^t - 3^a) % 8 = 5 ∨ ((2:ℤ)^t - 3^a) % 8 = 7) ∧ ¬ (3:ℤ) ∣ (2:ℤ)^t - 3^a))
    (hex2 : w < 0 → ¬ (17 ≤ a ∧ 0 < (3:ℤ)^a - 2^t ∧ (3:ℤ)^a - 2^t ≤ 1982 ∧
      (((3:ℤ)^a - 2^t) % 8 = 1 ∨ ((3:ℤ)^a - 2^t) % 8 = 3) ∧ ¬ (3:ℤ) ∣ (3:ℤ)^a - 2^t))
    (hex3 : w < 0 → ¬ (17 ≤ a ∧ ((2:ℤ)^t - 3^a = 7 ∨ (2:ℤ)^t - 3^a = 13))) :
    -2412 ≤ w ∧ w ≤ 6004 := by
  have hu1 : (1:ℤ) ≤ 2^(15-q) := one_le_pow₀ (by norm_num)
  have hu32768 : (2:ℤ)^(15-q) ≤ 32768 := by
    calc (2:ℤ)^(15-q) ≤ 2^15 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 32768 := by norm_num
  have hut : (2:ℤ)^(15-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, e1, e2, e3⟩ :=
    N_facts15 d hd15
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(15-q) = u at hu1 hu32768 hut heq
  generalize hN : (3:ℤ)^d * (2^(15-d) - 1) = N at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 hB2
  generalize hE : (2:ℤ)^d = E at e1 e2 e3 hB1 hE1
  obtain ⟨D, hD⟩ : ∃ D, D = (3:ℤ)^a - 2^t := ⟨_, rfl⟩
  rw [← hD] at heq hc
  have ht3 : D < 23 → 3 ≤ t := by
    intro hD23
    by_contra hlt
    have h27 : (27:ℤ) ≤ 3^a := by
      calc (27:ℤ) = 3^3 := by norm_num
        _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
    have : (2:ℤ)^t ≤ 4 := by
      calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  have ht6 : 32 < (2:ℤ)^t → 6 ≤ t := by
    intro h32
    by_contra hlt
    have : (2:ℤ)^t ≤ 32 := by
      calc (2:ℤ)^t ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 32 := by norm_num
    linarith
  have p4 : (2:ℤ)^4 = 16 := by norm_num
  have p5 : (2:ℤ)^(4+1) = 32 := by norm_num
  have p6 : (2:ℤ)^6 = 64 := by norm_num
  have p7 : (2:ℤ)^(6+1) = 128 := by norm_num
  have p8 : (2:ℤ)^(7+1) = 256 := by norm_num
  have p9 : (2:ℤ)^9 = 512 := by norm_num
  have p10 : (2:ℤ)^(9+1) = 1024 := by norm_num
  have p11 : (2:ℤ)^11 = 2048 := by norm_num
  have p12 : (2:ℤ)^(11+1) = 4096 := by norm_num
  have p13 : (2:ℤ)^(12+1) = 8192 := by norm_num
  have p14 : (2:ℤ)^14 = 16384 := by norm_num
  have p15 : (2:ℤ)^(14+1) = 32768 := by norm_num
  have p16 : (2:ℤ)^(15+1) = 65536 := by norm_num
  have p17 : (2:ℤ)^17 = 131072 := by norm_num
  have p18 : (2:ℤ)^(17+1) = 262144 := by norm_num
  have p19 : (2:ℤ)^19 = 524288 := by norm_num
  have p20 : (2:ℤ)^(19+1) = 1048576 := by norm_num
  have p21 : (2:ℤ)^(20+1) = 2097152 := by norm_num
  have p22 : (2:ℤ)^22 = 4194304 := by norm_num
  have p23 : (2:ℤ)^(22+1) = 8388608 := by norm_num
  have p24 : (2:ℤ)^(23+1) = 16777216 := by norm_num
  have p25 : (2:ℤ)^25 = 33554432 := by norm_num
  have p25' : (2:ℤ)^(24+1) = 33554432 := by norm_num
  have p26 : (2:ℤ)^(25+1) = 67108864 := by norm_num
  have p26' : (2:ℤ)^26 = 67108864 := by norm_num
  have hlin : -(w * D) ≤ 3^a - D + N - 32768 := by linarith
  have hsame : -(w * D) ≤ N := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have hw : w ≤ -2413 := by linarith
    have hwn : w < 0 := by omega
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · -- opposite: E = -D ≤ 13
      have k1 : 2413 * (-D) ≤ w * D := by
        have := mul_le_mul_of_nonneg_right (show (2413:ℤ) ≤ -w by linarith)
          (show (0:ℤ) ≤ -D by linarith)
        linarith [this]
      have hprod : w * D ≤ E - 1 := by linarith
      have hD13 : -D ≤ 13 := by linarith
      rcases le_or_gt 13 (-D) with h13 | h13
      · have hE13 : (2:ℤ)^t - 3^a = 13 := by linarith
        rcases le_or_gt 17 a with ha17 | ha17
        · exact hex3 hwn ⟨ha17, Or.inr hE13⟩
        · have := e3 (by omega)
          linarith
      · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
        · linarith
        · rcases le_or_gt 4 a with ha4 | ha4
          · exact two_pow_ne_three_pow_add_five a t ha4 (by linarith)
          · have := e2 (by omega)
            linarith
        · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
        · linarith
    · -- same-sign D > 0
      have k1 : 2413 * D ≤ -(w * D) := by
        have := mul_le_mul_of_nonneg_right (show (2413:ℤ) ≤ -w by linarith) hDp.le
        linarith [this]
      rcases le_or_gt 17 a with ha17 | ha17
      · have h3a : (129140163:ℤ) ≤ 3^a := by
          calc (129140163:ℤ) = 3^17 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha17
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hD1982 : D ≤ 1982 := by linarith
        obtain ⟨hmod, hndvd⟩ := gap_shape_D a t (by omega) ht6'
        exact hex2 hwn ⟨ha17, by linarith, by linarith, hmod, hndvd⟩
      · have k2 : 2414 * D ≤ 3^a + N - 32768 := by linarith
        rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap8 t 4 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap8 t 6 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap8 t 7 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap8 t 9 (by linarith) (by linarith)
        · have := n6 (by omega)
          have c3 : (3:ℤ)^7 = 2187 := by norm_num
          exact two_pow_gap8 t 11 (by linarith) (by linarith)
        · have := n7 (by omega)
          have c3 : (3:ℤ)^8 = 6561 := by norm_num
          exact two_pow_gap8 t 12 (by linarith) (by linarith)
        · have := n8 (by omega)
          have c3 : (3:ℤ)^9 = 19683 := by norm_num
          exact two_pow_gap8 t 14 (by linarith) (by linarith)
        · have := n9 (by omega)
          have c3 : (3:ℤ)^10 = 59049 := by norm_num
          exact two_pow_gap8 t 15 (by linarith) (by linarith)
        · have := n10 (by omega)
          have c3 : (3:ℤ)^11 = 177147 := by norm_num
          exact two_pow_gap8 t 17 (by linarith) (by linarith)
        · have := n11 (by omega)
          have c3 : (3:ℤ)^12 = 531441 := by norm_num
          exact two_pow_gap8 t 19 (by linarith) (by linarith)
        · have := n12 (by omega)
          have c3 : (3:ℤ)^13 = 1594323 := by norm_num
          exact two_pow_gap8 t 20 (by linarith) (by linarith)
        · have := n13 (by omega)
          have c3 : (3:ℤ)^14 = 4782969 := by norm_num
          exact two_pow_gap8 t 22 (by linarith) (by linarith)
        · have := n14 (by omega)
          have c3 : (3:ℤ)^15 = 14348907 := by norm_num
          exact two_pow_gap8 t 23 (by linarith) (by linarith)
        · have := n15 (by omega)
          have c3 : (3:ℤ)^16 = 43046721 := by norm_num
          exact two_pow_gap8 t 25 (by linarith) (by linarith)
  · by_contra hcon
    have hw : 6005 ≤ w := by linarith
    have hwpos : 0 < w := by omega
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · -- same-sign E = -D > 0
      have k1 : 6005 * (-D) ≤ -(w * D) := by
        have := mul_le_mul_of_nonneg_right hw (show (0:ℤ) ≤ -D by linarith)
        linarith [this]
      rcases le_or_gt 17 a with ha17 | ha17
      · have h3a : (129140163:ℤ) ≤ 3^a := by
          calc (129140163:ℤ) = 3^17 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha17
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hE796 : -D ≤ 796 := by linarith
        obtain ⟨hmod, hndvd⟩ := gap_shape_E a t (by omega) ht6'
        exact hex1 hwpos ⟨ha17, by linarith, by linarith, hmod, hndvd⟩
      · have k2 : 6004 * (-D) ≤ 3^a + N - 32768 := by linarith
        rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap8 t 4 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap8 t 6 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap8 t 7 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap8 t 9 (by linarith) (by linarith)
        · have := n6 (by omega)
          have c3 : (3:ℤ)^7 = 2187 := by norm_num
          exact two_pow_gap8 t 11 (by linarith) (by linarith)
        · have := n7 (by omega)
          have c3 : (3:ℤ)^8 = 6561 := by norm_num
          exact two_pow_gap8 t 12 (by linarith) (by linarith)
        · have := n8 (by omega)
          have c3 : (3:ℤ)^9 = 19683 := by norm_num
          exact two_pow_gap8 t 14 (by linarith) (by linarith)
        · have := n9 (by omega)
          have c3 : (3:ℤ)^10 = 59049 := by norm_num
          exact two_pow_gap8 t 15 (by linarith) (by linarith)
        · have := n10 (by omega)
          have c3 : (3:ℤ)^11 = 177147 := by norm_num
          exact two_pow_gap8 t 17 (by linarith) (by linarith)
        · have := n11 (by omega)
          have c3 : (3:ℤ)^12 = 531441 := by norm_num
          exact two_pow_gap8 t 19 (by linarith) (by linarith)
        · have := n12 (by omega)
          have c3 : (3:ℤ)^13 = 1594323 := by norm_num
          exact two_pow_gap8 t 20 (by linarith) (by linarith)
        · have := n13 (by omega)
          have c3 : (3:ℤ)^14 = 4782969 := by norm_num
          exact two_pow_gap8 t 22 (by linarith) (by linarith)
        · have := n14 (by omega)
          have c3 : (3:ℤ)^15 = 14348907 := by norm_num
          exact two_pow_gap8 t 23 (by linarith) (by linarith)
        · have := n15 (by omega)
          have c3 : (3:ℤ)^16 = 43046721 := by norm_num
          exact two_pow_gap8 t 25 (by linarith) (by linarith)
    · -- opposite D > 0, D ≤ 5
      have k1 : 6005 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      have hprod : w * D ≤ E - 1 := by linarith
      have hD5 : D ≤ 5 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
      · linarith
      · linarith
      · linarith


theorem sibling_clock_P15 (h m d p q : ℕ) (B w : ℤ)
    (htup : SiblingClockTuple 15 h m d p q B w)
    (hex1 : ¬ ∃ a t : ℕ, 17 ≤ a ∧ 0 < (2:ℤ)^t - 3^a ∧ (2:ℤ)^t - 3^a ≤ 796 ∧
      (((2:ℤ)^t - 3^a) % 8 = 5 ∨ ((2:ℤ)^t - 3^a) % 8 = 7) ∧ ¬ (3:ℤ) ∣ (2:ℤ)^t - 3^a)
    (hex2 : ¬ ∃ a t : ℕ, 17 ≤ a ∧ 0 < (3:ℤ)^a - 2^t ∧ (3:ℤ)^a - 2^t ≤ 1982 ∧
      (((3:ℤ)^a - 2^t) % 8 = 1 ∨ ((3:ℤ)^a - 2^t) % 8 = 3) ∧ ¬ (3:ℤ) ∣ (3:ℤ)^a - 2^t)
    (hex3 : ¬ ∃ a t : ℕ, 17 ≤ a ∧ ((2:ℤ)^t - 3^a = 7 ∨ (2:ℤ)^t - 3^a = 13)) :
    -2412 ≤ w ∧ w ≤ 6004 := by
  unfold SiblingClockTuple at htup
  obtain ⟨hdp, hP, hB1, hB2, heq⟩ := htup
  have hp15 : p ≤ 15 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp32768 : (2:ℤ)^p ≤ 32768 := by
    calc (2:ℤ)^p ≤ 2^15 := pow_le_pow_right₀ (by norm_num) hp15
      _ = 32768 := by norm_num
  have hX0 : 0 ≤ B + 2^p := by
    have : (2:ℤ)^d ≤ 2^p := pow_le_pow_right₀ (by norm_num) hdp
    linarith
  have hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m) := by
    intro hEq
    obtain ⟨k, hk⟩ := two_pow_res3 (p+m)
    have e3 : (3:ℤ)^(h+2+d) = 3 * 3^(h+1+d) := by
      rw [show h+2+d = (h+1+d)+1 by omega, pow_succ]; ring
    rw [e3] at hEq
    have hEq2 : 3 * ((3:ℤ)^(h+1+d) * 2^q) = 2^(p+m) := by linear_combination hEq
    generalize (3:ℤ)^(h+1+d) * 2^q = X at hEq2
    omega
  have hid : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) = 2^p * (2^q - 1) - 2^q * (B + 2^p) := by
    rw [pow_add (2:ℤ) p m]; linear_combination heq
  rcases (show (h = 0 ∧ d = 0) ∨ 3 ≤ h + 2 + d by omega) with ⟨rfl, rfl⟩ | ha3
  · have h9 : (3:ℤ)^(0+2+0) = 9 := by norm_num
    have hB : B = -1 := by
      have e1 : -(2:ℤ)^0 = -1 := by norm_num
      have e2 : (3:ℤ)^0 * (2^(p-0) - 1) = 2^p - 1 := by simp
      rw [e1] at hB1
      rw [e2] at hB2
      linarith
    rw [h9, hB] at hid
    rw [h9] at hne
    obtain ⟨r1, r2⟩ := case_two8 m p q w (by linear_combination hid) hne
    clear hex1 hex2 hex3
    constructor
    · linarith
    · rcases r2 with r2 | r2 <;> linarith
  · have hd15 : d ≤ 15 := le_trans hdp hp15
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, e1, e2, e3⟩ :=
      N_facts15 d hd15
    have hNm := N_mono15 d p hdp hp15
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      have hk : (2:ℤ)^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = -2^p := by
        rw [e] at hid; linear_combination hid
      have hqp : q ≤ p := by
        by_contra hqp
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (not_le.mp hqp)
        have e2' : (2:ℤ)^q = 2^p * (2 * 2^j) := by rw [hj]; ring
        rw [e2'] at hk
        have hk2 : 2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B)) = -1 := by
          have : 2^p * (2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B))) = 2^p * (-1) := by
            linear_combination hk
          exact mul_left_cancel₀ h2p.ne' this
        omega
      have hp15' : p = 15 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp15'
      have e15 : (2:ℤ)^15 = 2^q * 2^(15-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(15-q) := by
        rw [e15] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(15-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 32768 ≤ 3^d * (2^(15-d) - 1) := by
        have : (2:ℤ)^15 = 32768 := by norm_num
        rw [this] at hB2; exact hB2
      exact near15 (h+2+d) t d q w B ha3 (by omega) hd15 hqp (by omega) hB1 hB2' hk' hc
        (fun _ g => hex1 ⟨h+2+d, t, g⟩) (fun _ g => hex2 ⟨h+2+d, t, g⟩)
        (fun _ g => hex3 ⟨h+2+d, t, g⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(15-d) - 1))) ≤
          w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
        have := mul_le_mul_of_nonneg_left hNm h2q.le
        have := mul_le_mul_of_nonneg_left hB2 h2q.le
        have := mul_nonneg h2p.le (show (0:ℤ) ≤ 2^q - 1 by linarith)
        rw [hid]; linarith
      have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by
        have := mul_nonneg h2q.le hX0
        rw [hid]; nlinarith
      have hw1 := le_abs_self w
      have hw2 := neg_abs_le w
      rcases le_or_gt d 1 with hd1 | hd1
      · have hN := n2 hd1
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 49150 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp32768 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far8 (h+2+d) p m q w 49150 27 hlt (by norm_num) h27 hb
        constructor <;> linarith [abs_nonneg w]
      · rcases le_or_gt d 2 with hd2 | hd2
        · have hN := n3 hd2
          have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 73720 := by
            have k1 := mul_le_mul_of_nonneg_left hN h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp32768 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h81 : (81:ℤ) ≤ 3^(h+2+d) := by
            calc (81:ℤ) = 3^4 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 73720 81 hlt (by norm_num) h81 hb
          constructor <;> linarith [abs_nonneg w]
        · rcases le_or_gt d 3 with hd3 | hd3
          · have hN := n4 hd3
            have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 110566 := by
              have k1 := mul_le_mul_of_nonneg_left hN h2q.le
              have k2 := mul_le_mul_of_nonneg_left hp32768 h2q.le
              rw [← abs_mul, abs_lt]
              constructor <;> linarith
            have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
              calc (243:ℤ) = 3^5 := by norm_num
                _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
            have := far8 (h+2+d) p m q w 110566 243 hlt (by norm_num) h243 hb
            constructor <;> linarith [abs_nonneg w]
          · rcases le_or_gt d 7 with hd7 | hd7
            · have hN := n8 hd7
              have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 557686 := by
                have k1 := mul_le_mul_of_nonneg_left hN h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp32768 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h729 : (729:ℤ) ≤ 3^(h+2+d) := by
                calc (729:ℤ) = 3^6 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 557686 729 hlt (by norm_num) h729 hb
              constructor <;> linarith [abs_nonneg w]
            · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 4782970 := by
                have k1 := mul_le_mul_of_nonneg_left n1 h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp32768 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h59049 : (59049:ℤ) ≤ 3^(h+2+d) := by
                calc (59049:ℤ) = 3^10 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 4782970 59049 hlt (by norm_num) h59049 hb
              constructor <;> linarith [abs_nonneg w]

end SiblingClockFifteen
