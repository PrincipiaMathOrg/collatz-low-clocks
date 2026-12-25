import Mathlib
import Collatz.Community.Ledger.SiblingClockNine

/-!
# Sibling e=0 abstract clock at `P = 11`: exact range `-153 ≤ w ≤ 391`, modulo exotic gaps

Part `lean-7617c7f54b72`. Same abstract hypotheses as
`SiblingClockNine.sibling_clock_P9` with `max p q = 11`, `a = h + 2 + d`,
`t = p + m - q`, excluding by hypothesis the three exotic configurations in the
statement (same-sign gaps at `a ≥ 10`, opposite `E ∈ {7, 13}` at `a ≥ 11`).
No Step / S-membership claim. Both ends attained:
`(p,q,d,h,m,B,w) = (11,3,3,0,0,4827,391)` and `(11,5,2,0,0,2537,-153)`.

Proof adapts `SiblingClockNine`: `a = 2` by `case_two8`; far `q > p + m` by
`far8` split at `d ≤ 1 / 2 / 3 / ≥ 4`; near `q ≤ p = 11` gives
`w D + B = -2^(11-q)`, `D = 3^a - 2^t`, `N = 3^d (2^(11-d) - 1) ≤ 59049`.
`w ≤ -154, D < 0` forces `E = -D ≤ 13`; `w ≥ 392, D > 0` forces `D ≤ 5`;
same-sign large `a ≥ 10` gaps are classified mod 32 / mod 3 into the exotic
lists (plus impossible `41, 43, 49`); `a ≤ 9` dies by
`391 E ≤ 3^a + N - 2048` / `155 D ≤ 3^a + N - 2048` and `two_pow_gap8`.
-/

namespace SiblingClockEleven

open SiblingSharpClockFive SiblingClockSix SiblingClockSeven SiblingClockEight

/- Mod-32 / mod-3: `13 ≤ 2^t - 3^a ≤ 150` forces the exotic list. -/
set_option maxHeartbeats 1600000 in
theorem gap_neg_13_150 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (2:ℤ)^t - 3^a)
    (hu : (2:ℤ)^t - 3^a ≤ 150) :
    (2:ℤ)^t - 3^a = 13 ∨
    (2:ℤ)^t - 3^a = 23 ∨
    (2:ℤ)^t - 3^a = 29 ∨
    (2:ℤ)^t - 3^a = 31 ∨
    (2:ℤ)^t - 3^a = 37 ∨
    (2:ℤ)^t - 3^a = 47 ∨
    (2:ℤ)^t - 3^a = 53 ∨
    (2:ℤ)^t - 3^a = 55 ∨
    (2:ℤ)^t - 3^a = 61 ∨
    (2:ℤ)^t - 3^a = 71 ∨
    (2:ℤ)^t - 3^a = 77 ∨
    (2:ℤ)^t - 3^a = 79 ∨
    (2:ℤ)^t - 3^a = 85 ∨
    (2:ℤ)^t - 3^a = 95 ∨
    (2:ℤ)^t - 3^a = 101 ∨
    (2:ℤ)^t - 3^a = 103 ∨
    (2:ℤ)^t - 3^a = 109 ∨
    (2:ℤ)^t - 3^a = 119 ∨
    (2:ℤ)^t - 3^a = 125 ∨
    (2:ℤ)^t - 3^a = 127 ∨
    (2:ℤ)^t - 3^a = 133 ∨
    (2:ℤ)^t - 3^a = 143 ∨
    (2:ℤ)^t - 3^a = 149 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨D, hD⟩ : ∃ D, D = Y * 32 - X * 3 := ⟨_, rfl⟩
  rw [← hD] at hl hu ⊢
  have r32 : D % 32 = 31 ∨ D % 32 = 29 ∨ D % 32 = 23 ∨ D % 32 = 5 ∨ D % 32 = 15 ∨
      D % 32 = 13 ∨ D % 32 = 7 ∨ D % 32 = 21 := by omega
  have r3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  clear hk hj hD
  interval_cases D <;> omega

/- Mod-32 / mod-3: `13 ≤ 3^a - 2^t ≤ 383` forces the exotic list plus `41, 43, 49`. -/
set_option maxHeartbeats 3200000 in
theorem gap_pos_13_383 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t ≤ 383) :
    (3:ℤ)^a - 2^t = 17 ∨
    (3:ℤ)^a - 2^t = 19 ∨
    (3:ℤ)^a - 2^t = 25 ∨
    (3:ℤ)^a - 2^t = 35 ∨
    (3:ℤ)^a - 2^t = 41 ∨
    (3:ℤ)^a - 2^t = 43 ∨
    (3:ℤ)^a - 2^t = 49 ∨
    (3:ℤ)^a - 2^t = 59 ∨
    (3:ℤ)^a - 2^t = 65 ∨
    (3:ℤ)^a - 2^t = 67 ∨
    (3:ℤ)^a - 2^t = 73 ∨
    (3:ℤ)^a - 2^t = 83 ∨
    (3:ℤ)^a - 2^t = 89 ∨
    (3:ℤ)^a - 2^t = 91 ∨
    (3:ℤ)^a - 2^t = 97 ∨
    (3:ℤ)^a - 2^t = 107 ∨
    (3:ℤ)^a - 2^t = 113 ∨
    (3:ℤ)^a - 2^t = 115 ∨
    (3:ℤ)^a - 2^t = 121 ∨
    (3:ℤ)^a - 2^t = 131 ∨
    (3:ℤ)^a - 2^t = 137 ∨
    (3:ℤ)^a - 2^t = 139 ∨
    (3:ℤ)^a - 2^t = 145 ∨
    (3:ℤ)^a - 2^t = 155 ∨
    (3:ℤ)^a - 2^t = 161 ∨
    (3:ℤ)^a - 2^t = 163 ∨
    (3:ℤ)^a - 2^t = 169 ∨
    (3:ℤ)^a - 2^t = 179 ∨
    (3:ℤ)^a - 2^t = 185 ∨
    (3:ℤ)^a - 2^t = 187 ∨
    (3:ℤ)^a - 2^t = 193 ∨
    (3:ℤ)^a - 2^t = 203 ∨
    (3:ℤ)^a - 2^t = 209 ∨
    (3:ℤ)^a - 2^t = 211 ∨
    (3:ℤ)^a - 2^t = 217 ∨
    (3:ℤ)^a - 2^t = 227 ∨
    (3:ℤ)^a - 2^t = 233 ∨
    (3:ℤ)^a - 2^t = 235 ∨
    (3:ℤ)^a - 2^t = 241 ∨
    (3:ℤ)^a - 2^t = 251 ∨
    (3:ℤ)^a - 2^t = 257 ∨
    (3:ℤ)^a - 2^t = 259 ∨
    (3:ℤ)^a - 2^t = 265 ∨
    (3:ℤ)^a - 2^t = 275 ∨
    (3:ℤ)^a - 2^t = 281 ∨
    (3:ℤ)^a - 2^t = 283 ∨
    (3:ℤ)^a - 2^t = 289 ∨
    (3:ℤ)^a - 2^t = 299 ∨
    (3:ℤ)^a - 2^t = 305 ∨
    (3:ℤ)^a - 2^t = 307 ∨
    (3:ℤ)^a - 2^t = 313 ∨
    (3:ℤ)^a - 2^t = 323 ∨
    (3:ℤ)^a - 2^t = 329 ∨
    (3:ℤ)^a - 2^t = 331 ∨
    (3:ℤ)^a - 2^t = 337 ∨
    (3:ℤ)^a - 2^t = 347 ∨
    (3:ℤ)^a - 2^t = 353 ∨
    (3:ℤ)^a - 2^t = 355 ∨
    (3:ℤ)^a - 2^t = 361 ∨
    (3:ℤ)^a - 2^t = 371 ∨
    (3:ℤ)^a - 2^t = 377 ∨
    (3:ℤ)^a - 2^t = 379 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨D, hD⟩ : ∃ D, D = X * 3 - Y * 32 := ⟨_, rfl⟩
  rw [← hD] at hl hu ⊢
  have r32 : D % 32 = 1 ∨ D % 32 = 3 ∨ D % 32 = 9 ∨ D % 32 = 27 ∨ D % 32 = 17 ∨
      D % 32 = 19 ∨ D % 32 = 25 ∨ D % 32 = 11 := by omega
  have r3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  clear hk hj hD
  interval_cases D <;> omega

private lemma N_facts11 (d : ℕ) (hd : d ≤ 11) :
    (3:ℤ)^d * (2^(11-d) - 1) ≤ 59049 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 3069) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 4599) ∧ (d ≤ 3 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 6885) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 10287) ∧ (d ≤ 5 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 15309) ∧
    (d ≤ 6 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 22599) ∧ (d ≤ 7 → (3:ℤ)^d * (2^(11-d) - 1) ≤ 32805) ∧
    (2:ℤ)^d ≤ 2048 ∧ (d ≤ 1 → (2:ℤ)^d ≤ 2) ∧ (d ≤ 8 → (2:ℤ)^d ≤ 256) := by
  interval_cases d <;> norm_num

private lemma N_mono11 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 11) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(11-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(11-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

private lemma near11 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd11 : d ≤ 11)
    (hq11 : q ≤ 11) (hqt : 11 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2048 ≤ 3^d * (2^(11-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(11-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hex1 : 0 < w → ¬ (((2:ℤ)^t - 3^a = 5 ∨
      (2:ℤ)^t - 3^a = 7 ∨
      (2:ℤ)^t - 3^a = 13 ∨
      (2:ℤ)^t - 3^a = 23 ∨
      (2:ℤ)^t - 3^a = 29 ∨
      (2:ℤ)^t - 3^a = 31 ∨
      (2:ℤ)^t - 3^a = 37 ∨
      (2:ℤ)^t - 3^a = 47 ∨
      (2:ℤ)^t - 3^a = 53 ∨
      (2:ℤ)^t - 3^a = 55 ∨
      (2:ℤ)^t - 3^a = 61 ∨
      (2:ℤ)^t - 3^a = 71 ∨
      (2:ℤ)^t - 3^a = 77 ∨
      (2:ℤ)^t - 3^a = 79 ∨
      (2:ℤ)^t - 3^a = 85 ∨
      (2:ℤ)^t - 3^a = 95 ∨
      (2:ℤ)^t - 3^a = 101 ∨
      (2:ℤ)^t - 3^a = 103 ∨
      (2:ℤ)^t - 3^a = 109 ∨
      (2:ℤ)^t - 3^a = 119 ∨
      (2:ℤ)^t - 3^a = 125 ∨
      (2:ℤ)^t - 3^a = 127 ∨
      (2:ℤ)^t - 3^a = 133 ∨
      (2:ℤ)^t - 3^a = 143 ∨
      (2:ℤ)^t - 3^a = 149) ∧ 10 ≤ a))
    (hex2 : w < 0 → ¬ (((3:ℤ)^a - 2^t = 11 ∨
      (3:ℤ)^a - 2^t = 17 ∨
      (3:ℤ)^a - 2^t = 19 ∨
      (3:ℤ)^a - 2^t = 25 ∨
      (3:ℤ)^a - 2^t = 35 ∨
      (3:ℤ)^a - 2^t = 59 ∨
      (3:ℤ)^a - 2^t = 65 ∨
      (3:ℤ)^a - 2^t = 67 ∨
      (3:ℤ)^a - 2^t = 73 ∨
      (3:ℤ)^a - 2^t = 83 ∨
      (3:ℤ)^a - 2^t = 89 ∨
      (3:ℤ)^a - 2^t = 91 ∨
      (3:ℤ)^a - 2^t = 97 ∨
      (3:ℤ)^a - 2^t = 107 ∨
      (3:ℤ)^a - 2^t = 113 ∨
      (3:ℤ)^a - 2^t = 115 ∨
      (3:ℤ)^a - 2^t = 121 ∨
      (3:ℤ)^a - 2^t = 131 ∨
      (3:ℤ)^a - 2^t = 137 ∨
      (3:ℤ)^a - 2^t = 139 ∨
      (3:ℤ)^a - 2^t = 145 ∨
      (3:ℤ)^a - 2^t = 155 ∨
      (3:ℤ)^a - 2^t = 161 ∨
      (3:ℤ)^a - 2^t = 163 ∨
      (3:ℤ)^a - 2^t = 169 ∨
      (3:ℤ)^a - 2^t = 179 ∨
      (3:ℤ)^a - 2^t = 185 ∨
      (3:ℤ)^a - 2^t = 187 ∨
      (3:ℤ)^a - 2^t = 193 ∨
      (3:ℤ)^a - 2^t = 203 ∨
      (3:ℤ)^a - 2^t = 209 ∨
      (3:ℤ)^a - 2^t = 211 ∨
      (3:ℤ)^a - 2^t = 217 ∨
      (3:ℤ)^a - 2^t = 227 ∨
      (3:ℤ)^a - 2^t = 233 ∨
      (3:ℤ)^a - 2^t = 235 ∨
      (3:ℤ)^a - 2^t = 241 ∨
      (3:ℤ)^a - 2^t = 251 ∨
      (3:ℤ)^a - 2^t = 257 ∨
      (3:ℤ)^a - 2^t = 259 ∨
      (3:ℤ)^a - 2^t = 265 ∨
      (3:ℤ)^a - 2^t = 275 ∨
      (3:ℤ)^a - 2^t = 281 ∨
      (3:ℤ)^a - 2^t = 283 ∨
      (3:ℤ)^a - 2^t = 289 ∨
      (3:ℤ)^a - 2^t = 299 ∨
      (3:ℤ)^a - 2^t = 305 ∨
      (3:ℤ)^a - 2^t = 307 ∨
      (3:ℤ)^a - 2^t = 313 ∨
      (3:ℤ)^a - 2^t = 323 ∨
      (3:ℤ)^a - 2^t = 329 ∨
      (3:ℤ)^a - 2^t = 331 ∨
      (3:ℤ)^a - 2^t = 337 ∨
      (3:ℤ)^a - 2^t = 347 ∨
      (3:ℤ)^a - 2^t = 353 ∨
      (3:ℤ)^a - 2^t = 355 ∨
      (3:ℤ)^a - 2^t = 361 ∨
      (3:ℤ)^a - 2^t = 371 ∨
      (3:ℤ)^a - 2^t = 377 ∨
      (3:ℤ)^a - 2^t = 379) ∧ 10 ≤ a))
    (hex3 : w < 0 → ¬ (((2:ℤ)^t - 3^a = 7 ∨ (2:ℤ)^t - 3^a = 13) ∧ 11 ≤ a)) :
    -153 ≤ w ∧ w ≤ 391 := by
  have hu1 : (1:ℤ) ≤ 2^(11-q) := one_le_pow₀ (by norm_num)
  have hu2048 : (2:ℤ)^(11-q) ≤ 2048 := by
    calc (2:ℤ)^(11-q) ≤ 2^11 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2048 := by norm_num
  have hut : (2:ℤ)^(11-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, e1, e2, e3⟩ := N_facts11 d hd11
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(11-q) = u at hu1 hu2048 hut heq
  generalize hN : (3:ℤ)^d * (2^(11-d) - 1) = N at n1 n2 n3 n4 n5 n6 n7 n8 hB2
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
  have hlin : -(w * D) ≤ 3^a - D + N - 2048 := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have hw : w ≤ -154 := by linarith
    have hwn : w < 0 := by omega
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 154 * (-D) ≤ w * D := by
        have := mul_le_mul_of_nonneg_right (show (154:ℤ) ≤ -w by linarith)
          (show (0:ℤ) ≤ -D by linarith)
        linarith [this]
      have hD13 : -D ≤ 13 := by linarith
      rcases le_or_gt 13 (-D) with h13 | h13
      · have hE13 : (2:ℤ)^t - 3^a = 13 := by linarith
        rcases le_or_gt 11 a with ha11 | ha11
        · exact hex3 hwn ⟨Or.inr hE13, ha11⟩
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
    · have k1 : 154 * D ≤ -(w * D) := by
        have := mul_le_mul_of_nonneg_right (show (154:ℤ) ≤ -w by linarith) hDp.le
        linarith [this]
      rcases le_or_gt 10 a with ha10 | ha10
      · have h59049 : (59049:ℤ) ≤ 3^a := by
          calc (59049:ℤ) = 3^10 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha10
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hD383 : D ≤ 383 := by linarith
        rcases le_or_gt 13 D with h13 | h13
        · rcases gap_pos_13_383 a t (by omega) (by omega) (by linarith) (by linarith)
              with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact three_pow_ne_two_pow_add_41 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_43 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_49 a t ha ht6' (by linarith)
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
              (by rw [← hD]; exact hc) with g | g | g | g
          · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
          · linarith
          · linarith
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha10⟩
      · have k2 : 155 * D ≤ 3^a + N - 2048 := by linarith
        rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · by_contra hcon
    have hw : 392 ≤ w := by linarith
    have hwpos : 0 < w := by omega
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 392 * (-D) ≤ -(w * D) := by
        have := mul_le_mul_of_nonneg_right hw (show (0:ℤ) ≤ -D by linarith)
        linarith [this]
      rcases le_or_gt 10 a with ha10 | ha10
      · have h59049 : (59049:ℤ) ≤ 3^a := by
          calc (59049:ℤ) = 3^10 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha10
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hD150 : -D ≤ 150 := by linarith
        rcases le_or_gt 13 (-D) with h13 | h13
        · rcases gap_neg_13_150 a t (by omega) (by omega) (by linarith) (by linarith)
              with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g <;>
            exact hex1 hwpos ⟨by rw [g]; norm_num, ha10⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
              (by rw [← hD]; exact hc) with g | g | g | g
          · linarith
          · exact hex1 hwpos ⟨Or.inl (by linarith), ha10⟩
          · exact hex1 hwpos ⟨Or.inr (Or.inl (by linarith)), ha10⟩
          · linarith
      · have k2 : 391 * (-D) ≤ 3^a + N - 2048 := by linarith
        rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · have k1 : 392 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      have hD5 : D ≤ 5 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
      · linarith
      · linarith
      · linarith

theorem sibling_clock_P11 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 11)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m))
    (hex1 : ¬ (0 < w ∧ q ≤ p + m ∧
      ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 5 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 23 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 29 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 31 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 37 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 47 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 53 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 55 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 61 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 71 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 77 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 79 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 85 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 95 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 101 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 103 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 109 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 119 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 125 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 127 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 133 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 143 ∨
      (2:ℤ)^(p+m-q) - 3^(h+2+d) = 149) ∧ 10 ≤ h+2+d))
    (hex2 : ¬ (w < 0 ∧ q ≤ p + m ∧
      ((3:ℤ)^(h+2+d) - 2^(p+m-q) = 11 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 17 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 19 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 25 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 35 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 59 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 65 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 67 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 73 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 83 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 89 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 91 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 97 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 107 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 113 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 115 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 121 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 131 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 137 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 139 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 145 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 155 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 161 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 163 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 169 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 179 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 185 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 187 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 193 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 203 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 209 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 211 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 217 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 227 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 233 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 235 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 241 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 251 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 257 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 259 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 265 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 275 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 281 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 283 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 289 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 299 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 305 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 307 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 313 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 323 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 329 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 331 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 337 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 347 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 353 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 355 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 361 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 371 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 377 ∨
      (3:ℤ)^(h+2+d) - 2^(p+m-q) = 379) ∧ 10 ≤ h+2+d))
    (hex3 : ¬ (w < 0 ∧ q ≤ p + m ∧
      ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13) ∧ 11 ≤ h+2+d)) :
    -153 ≤ w ∧ w ≤ 391 := by
  have hp11 : p ≤ 11 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp2048 : (2:ℤ)^p ≤ 2048 := by
    calc (2:ℤ)^p ≤ 2^11 := pow_le_pow_right₀ (by norm_num) hp11
      _ = 2048 := by norm_num
  have hX0 : 0 ≤ B + 2^p := by
    have : (2:ℤ)^d ≤ 2^p := pow_le_pow_right₀ (by norm_num) hdp
    linarith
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
  · have hd11 : d ≤ 11 := le_trans hdp hp11
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, e1, e2, e3⟩ := N_facts11 d hd11
    have hNm := N_mono11 d p hdp hp11
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have htq : p + m - q = t := by omega
      rw [htq] at hex1 hex2 hex3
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
      have hp11' : p = 11 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp11'
      have e11 : (2:ℤ)^11 = 2^q * 2^(11-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(11-q) := by
        rw [e11] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(11-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 2048 ≤ 3^d * (2^(11-d) - 1) := by
        have : (2:ℤ)^11 = 2048 := by norm_num
        rw [this] at hB2; exact hB2
      exact near11 (h+2+d) t d q w B ha3 (by omega) hd11 hqp (by omega) hB1 hB2' hk' hc
        (fun hw g => hex1 ⟨hw, hle, g.1, g.2⟩) (fun hw g => hex2 ⟨hw, hle, g.1, g.2⟩)
        (fun hw g => hex3 ⟨hw, hle, g.1, g.2⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(11-d) - 1))) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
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
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 3070 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp2048 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far8 (h+2+d) p m q w 3070 27 hlt (by norm_num) h27 hb
        constructor <;> linarith [abs_nonneg w]
      · rcases le_or_gt d 2 with hd2 | hd2
        · have hN := n3 hd2
          have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 4600 := by
            have k1 := mul_le_mul_of_nonneg_left hN h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp2048 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h81 : (81:ℤ) ≤ 3^(h+2+d) := by
            calc (81:ℤ) = 3^4 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 4600 81 hlt (by norm_num) h81 hb
          constructor <;> linarith [abs_nonneg w]
        · rcases le_or_gt d 3 with hd3 | hd3
          · have hN := n4 hd3
            have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 6886 := by
              have k1 := mul_le_mul_of_nonneg_left hN h2q.le
              have k2 := mul_le_mul_of_nonneg_left hp2048 h2q.le
              rw [← abs_mul, abs_lt]
              constructor <;> linarith
            have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
              calc (243:ℤ) = 3^5 := by norm_num
                _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
            have := far8 (h+2+d) p m q w 6886 243 hlt (by norm_num) h243 hb
            constructor <;> linarith [abs_nonneg w]
          · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 59050 := by
              have k1 := mul_le_mul_of_nonneg_left n1 h2q.le
              have k2 := mul_le_mul_of_nonneg_left hp2048 h2q.le
              rw [← abs_mul, abs_lt]
              constructor <;> linarith
            have h729 : (729:ℤ) ≤ 3^(h+2+d) := by
              calc (729:ℤ) = 3^6 := by norm_num
                _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
            have := far8 (h+2+d) p m q w 59050 729 hlt (by norm_num) h729 hb
            constructor <;> linarith [abs_nonneg w]

end SiblingClockEleven
