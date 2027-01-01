import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive
import Collatz.Community.Ledger.SiblingClockSix
import Collatz.Community.Ledger.SiblingClockSeven
import Collatz.Community.Ledger.SiblingClockEight

/-!
# Sibling e=0 abstract clock at `P = 10`: exact range `-78 ≤ w ≤ 204`, modulo named exotic gaps

Part lean-3707c1afb7cd (asked for by @bradley), extending
`SiblingClockNine.sibling_clock_P9`.  Same abstract hypotheses: naturals
`h m d p q`, `d ≤ p`, `a = h + 2 + d`, integers `B w` with `-(2^d) ≤ B`,
`B + 2^p ≤ 3^d (2^(p-d) - 1)`, `(3^a w + B) 2^q = (2^m w - 1) 2^p`,
`3^a 2^q ≠ 2^(p+m)`, here with `max p q = 10`.  No Step / S-membership claim.
With `t = p + m - q`, the exotic configurations
* `w > 0`, `q ≤ p + m`, `2^t - 3^a ∈ {5, 7, 13, 23, 29, 31, 37, 47, 53, 55, 61, 71, 77, 79, 85, 95}`, `a ≥ 9`,
* `w < 0`, `q ≤ p + m`, `3^a - 2^t ∈ {11, 17, 19, 25, 35, 59, 65, 67, 73, 83, 89, 91, 97, 107, 113, 115, 121, 131, 137, 139, 145, 155, 161, 163, 169, 179, 185, 187, 193, 203, 209, 211, 217, 227, 233, 235, 241}`, `a ≥ 9`, and
* `w < 0`, `q ≤ p + m`, `2^t - 3^a = 7`, `a ≥ 10`
are excluded by hypothesis (no Pillai-type exclusion is proved here; in fact
`2^t - 3^a = 7` is already impossible for `a ≥ 3` by
`SiblingSharpClockFive.two_pow_ne_three_pow_add_seven`).
Conclusion: `-78 ≤ w ∧ w ≤ 204`.  Both ends are attained:
`(p,q,d,h,m,B,w) = (10,2,3,0,0,2396,204)` and `(10,4,2,0,0,1262,-78)`.

Proof follows the `P = 9` pattern.  `w (3^a 2^q - 2^(p+m)) = 2^p (2^q - 1) - 2^q (B + 2^p)`.
* `a = 2`: `SiblingClockEight.case_two8` gives `-7 ≤ w`, `7w ≤ 2^p ≤ 1024`.
* `a ≥ 3`, `q > p + m`: `(C - 1) |w| < K` (`SiblingClockEight.far8`) by `d` cases.
* `a ≥ 3`, `q ≤ p + m`: parity forces `q ≤ p = 10` and `w D + B = -u`,
  `D = 3^a - 2^t`, `u = 2^(10-q) ∈ [1, min 1024 2^t]` (`near10`).  New public
  gap facts (mod 32 and 3): `13 ≤ 2^t - 3^a ≤ 96` forces the positive list
  above without `5, 7` (`gap_neg_13_96`); `13 ≤ 3^a - 2^t ≤ 249` forces the
  negative list above without `11` plus `41, 43, 49` (`gap_pos_13_249`);
  `41, 43, 49` are impossible by the `SiblingClockSeven` gap lemmas.
  For `a ≤ 8` the remaining cases die by `u ≤ 2^t` bounds placing `2^t`
  strictly between consecutive powers of two (`SiblingClockEight.two_pow_gap8`).
-/

namespace SiblingClockTen

open SiblingSharpClockFive SiblingClockSix SiblingClockSeven SiblingClockEight

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 2^t - 3^a ≤ 96` forces
`2^t - 3^a ∈ {13, 23, 29, 31, 37, 47, 53, 55, 61, 71, 77, 79, 85, 95}`. -/
theorem gap_neg_13_96 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (2:ℤ)^t - 3^a)
    (hu : (2:ℤ)^t - 3^a ≤ 96) :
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
      (2:ℤ)^t - 3^a = 95 := by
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

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 3^a - 2^t ≤ 249` forces
`3^a - 2^t` into the list below (the exotic list without `11`, plus `41, 43, 49`). -/
theorem gap_pos_13_249 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t ≤ 249) :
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
      (3:ℤ)^a - 2^t = 241 := by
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

/-- `N = 3^d (2^(10-d) - 1)` for `d ≤ 10`. -/
private lemma N_facts10 (d : ℕ) (hd : d ≤ 10) :
    (3:ℤ)^d * (2^(10-d) - 1) ≤ 19683 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 1533) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 2295) ∧ (d ≤ 3 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 3429) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 5103) ∧ (d ≤ 5 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 7533) ∧
    (d ≤ 6 → (3:ℤ)^d * (2^(10-d) - 1) ≤ 10935) ∧
    (2:ℤ)^d ≤ 1024 ∧ (d ≤ 1 → (2:ℤ)^d ≤ 2) := by
  interval_cases d <;> norm_num

/-- `N` is monotone in `p`. -/
private lemma N_mono10 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 10) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(10-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(10-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- The near case `q ≤ p = 10`, `t = 10 + m - q`: `w D + B = -2^(10-q)`, `D = 3^a - 2^t`. -/
private lemma near10 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd10 : d ≤ 10)
    (hq10 : q ≤ 10) (hqt : 10 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 1024 ≤ 3^d * (2^(10-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(10-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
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
        (2:ℤ)^t - 3^a = 95) ∧ 9 ≤ a))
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
        (3:ℤ)^a - 2^t = 241) ∧ 9 ≤ a)) :
    -78 ≤ w ∧ w ≤ 204 := by
  have hu1 : (1:ℤ) ≤ 2^(10-q) := one_le_pow₀ (by norm_num)
  have hu1024 : (2:ℤ)^(10-q) ≤ 1024 := by
    calc (2:ℤ)^(10-q) ≤ 2^10 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hut : (2:ℤ)^(10-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, e1, e2⟩ := N_facts10 d hd10
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(10-q) = u at hu1 hu1024 hut heq
  generalize hN : (3:ℤ)^d * (2^(10-d) - 1) = N at n1 n2 n3 n4 n5 n6 n7 hB2
  generalize hE : (2:ℤ)^d = E at e1 e2 hB1 hE1
  obtain ⟨D, hD⟩ : ∃ D, D = (3:ℤ)^a - 2^t := ⟨_, rfl⟩
  rw [← hD] at heq hc
  have ht3 : D < 23 → 3 ≤ t := by
    intro hD23
    by_contra hlt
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
  have p8 : (2:ℤ)^(7+1) = 256 := by norm_num
  have p10 : (2:ℤ)^(9+1) = 1024 := by norm_num
  have p6 : (2:ℤ)^6 = 64 := by norm_num
  have p7' : (2:ℤ)^(6+1) = 128 := by norm_num
  have p9 : (2:ℤ)^9 = 512 := by norm_num
  have p11 : (2:ℤ)^11 = 2048 := by norm_num
  have p12 : (2:ℤ)^(11+1) = 4096 := by norm_num
  have p13 : (2:ℤ)^(12+1) = 8192 := by norm_num
  refine ⟨?_, ?_⟩
  · -- `w ≤ -79` is impossible
    by_contra hcon
    have hw : w ≤ -79 := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 79 * (-D) ≤ (-w) * (-D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [neg_mul_neg] at k1
      have hD12 : -D ≤ 12 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · linarith
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have := e2 (by omega)
        linarith
      · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
      · linarith
    · have k1 : 79 * D ≤ (-w) * D := mul_le_mul_of_nonneg_right (by linarith) hDp.le
      simp only [neg_mul] at k1
      have hD249 : D ≤ 249 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 1024 := by linarith
      rcases le_or_gt 9 a with ha9 | ha9
      · have h19683 : (19683:ℤ) ≤ 3^a := by
          calc (19683:ℤ) = 3^9 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha9
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hwn : w < 0 := by omega
        rcases le_or_gt 13 D with h13 | h13
        · rcases gap_pos_13_249 a t (by omega) (by omega) (by linarith) (by linarith)
            with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact three_pow_ne_two_pow_add_41 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_43 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_49 a t ha ht6' (by linarith)
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
          · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
          · linarith
          · linarith
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha9⟩
      · -- `a ≤ 8`: `80 D ≤ 3^a + N - 1024`
        have k2 : 80 * D ≤ 3^a + N - 1024 := by linarith
        interval_cases a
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
  · -- `w ≥ 205` is impossible
    by_contra hcon
    have hw : 205 ≤ w := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 205 * (-D) ≤ w * (-D) := mul_le_mul_of_nonneg_right hw (by linarith)
      simp only [mul_neg] at k1
      have hD96 : -D ≤ 96 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 1024 := by linarith
      rcases le_or_gt 9 a with ha9 | ha9
      · rcases le_or_gt 13 (-D) with h13 | h13
        · have h19683 : (19683:ℤ) ≤ 3^a := by
            calc (19683:ℤ) = 3^9 := by norm_num
              _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha9
          have ht6' : 6 ≤ t := ht6 (by linarith)
          rcases gap_neg_13_96 a t (by omega) (by omega) (by linarith) (by linarith)
              with g|g|g|g|g|g|g|g|g|g|g|g|g|g <;>
            exact hex1 (by omega) ⟨by rw [g]; norm_num, ha9⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
              (by rw [← hD]; exact hc) with g | g | g | g
          · linarith
          · have ha3 : a = 3 := by
              by_contra hne3
              exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
            omega
          · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
          · linarith
      · -- `a ≤ 8`: `204 (-D) ≤ 3^a + N - 1024`
        have k2 : 204 * (-D) ≤ 3^a + N - 1024 := by linarith
        interval_cases a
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
    · have k1 : 205 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      rcases le_or_gt 13 D with h13 | h13
      · linarith
      · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
        · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
        · linarith
        · linarith
        · linarith

/-- **Sibling clock at `P = 10`, exact range modulo the named exotic gaps.** -/
theorem sibling_clock_P10 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 10)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m))
    (hex1 : ¬ (0 < w ∧ q ≤ p + m ∧ ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 5 ∨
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
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 95) ∧ 9 ≤ h+2+d))
    (hex2 : ¬ (w < 0 ∧ q ≤ p + m ∧ ((3:ℤ)^(h+2+d) - 2^(p+m-q) = 11 ∨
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
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 241) ∧ 9 ≤ h+2+d))
    (hex3 : ¬ (w < 0 ∧ q ≤ p + m ∧ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∧ 10 ≤ h+2+d)) :
    -78 ≤ w ∧ w ≤ 204 := by
  have hp10 : p ≤ 10 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp1024 : (2:ℤ)^p ≤ 1024 := by
    calc (2:ℤ)^p ≤ 2^10 := pow_le_pow_right₀ (by norm_num) hp10
      _ = 1024 := by norm_num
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
    generalize (2:ℤ)^p = T at r2 hp1024 h2p
    constructor <;> rcases r2 with r2 | r2 <;> omega
  · have hd10 : d ≤ 10 := le_trans hdp hp10
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, e1, e2⟩ := N_facts10 d hd10
    have hNm := N_mono10 d p hdp hp10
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
      have hp10' : p = 10 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp10'
      have e10 : (2:ℤ)^10 = 2^q * 2^(10-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(10-q) := by
        rw [e10] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(10-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 1024 ≤ 3^d * (2^(10-d) - 1) := by
        have : (2:ℤ)^10 = 1024 := by norm_num
        rw [this] at hB2; exact hB2
      exact near10 (h+2+d) t d q w B ha3 (by omega) hd10 hqp (by omega) hB1 hB2' hk' hc
        (fun hw g => hex1 ⟨hw, hle, g.1, g.2⟩) (fun hw g => hex2 ⟨hw, hle, g.1, g.2⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(10-d) - 1))) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
        have := mul_le_mul_of_nonneg_left hNm h2q.le
        have := mul_le_mul_of_nonneg_left hB2 h2q.le
        have := mul_nonneg h2p.le (show (0:ℤ) ≤ 2^q - 1 by linarith)
        rw [hid]; linarith
      have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by
        have := mul_nonneg h2q.le hX0
        rw [hid]; nlinarith
      rcases le_or_gt d 1 with hd1 | hd1
      · have hN := n2 hd1
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 1534 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp1024 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far8 (h+2+d) p m q w 1534 27 hlt (by norm_num) h27 hb
        constructor <;> linarith [neg_abs_le w, le_abs_self w]
      · rcases le_or_gt d 2 with hd2 | hd2
        · have hN := n3 hd2
          have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 2296 := by
            have k1 := mul_le_mul_of_nonneg_left hN h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp1024 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h81 : (81:ℤ) ≤ 3^(h+2+d) := by
            calc (81:ℤ) = 3^4 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 2296 81 hlt (by norm_num) h81 hb
          constructor <;> linarith [neg_abs_le w, le_abs_self w]
        · rcases le_or_gt d 3 with hd3 | hd3
          · have hN := n4 hd3
            have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 3430 := by
              have k1 := mul_le_mul_of_nonneg_left hN h2q.le
              have k2 := mul_le_mul_of_nonneg_left hp1024 h2q.le
              rw [← abs_mul, abs_lt]
              constructor <;> linarith
            have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
              calc (243:ℤ) = 3^5 := by norm_num
                _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
            have := far8 (h+2+d) p m q w 3430 243 hlt (by norm_num) h243 hb
            constructor <;> linarith [neg_abs_le w, le_abs_self w]
          · rcases le_or_gt d 4 with hd4 | hd4
            · have hN := n5 hd4
              have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 5104 := by
                have k1 := mul_le_mul_of_nonneg_left hN h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp1024 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h729 : (729:ℤ) ≤ 3^(h+2+d) := by
                calc (729:ℤ) = 3^6 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 5104 729 hlt (by norm_num) h729 hb
              constructor <;> linarith [neg_abs_le w, le_abs_self w]
            · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 19684 := by
                have k1 := mul_le_mul_of_nonneg_left n1 h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp1024 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h2187 : (2187:ℤ) ≤ 3^(h+2+d) := by
                calc (2187:ℤ) = 3^7 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 19684 2187 hlt (by norm_num) h2187 hb
              constructor <;> linarith [neg_abs_le w, le_abs_self w]

end SiblingClockTen
