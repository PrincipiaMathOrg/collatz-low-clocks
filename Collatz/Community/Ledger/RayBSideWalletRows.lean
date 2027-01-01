import Collatz.Ledger.MixedResiduesMore

/-!
# B-side wallet rows on the ray `N = 2^(770 + 4374u)`, `B = N − 12` (n-5c67da93ff)

Uniformly in `u` within each class (shortcut map `T`):

* (i) `u ≡ 162 (mod 243)`: `C = (2^17 N − 1720100)/3^11` is exact, `T^17 (9C − 1) = B`,
  `T^25 C = 1 + N/256`;
* (ii) `u ≡ 71 (mod 243)`: `C = (2^17 N − 1510148)/3^11` is exact, `T^20 (9C − 1) = T^3 B`;
* (iii) `u ≡ 2 (mod 9)`: `C = (4096 N − 52933)/6561` is exact, `T^12 (9C − 1) = B`,
  `T^15 C = N/8 − 1`;
* (iv) `u ≡ 3 (mod 9)`: `D = (512 N − 9077)/6561` is exact, `T^12 (9D − 1) = N/8 − 1`,
  `T^17 D = 1 + 9N/256`.

Method: on each class `N = 2^k (3^a Q + r)` with a fixed `r` (`2^(4374·per) ≡ 1 mod 3^a`), so `C`
is affine in `Q` with slope divisible by `2^clock`, and each contact is an affine identity in `Q`.
The u = 239 row of the source is excluded (its constant is never integral, n-5c67da93ff); wallet,
gamma and Below conclusions are not claimed here.
-/

namespace CollatzConjecture.RayBSideWalletRows

set_option maxRecDepth 100000

theorem reach {t a q b n P : ℕ} (hP : 2 ^ t = P) (hb : shortcutStep^[t] a = b)
    (hs : shortcutSlope t a * q = n) (k : ℕ) : shortcutStep^[t] (a + P * (q * k)) = b + n * k := by
  rw [← hP, shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem pow_split {e0 P M r : ℕ} (hP : 2 ^ P ≡ 1 [MOD M]) (h0 : 2 ^ e0 % M = r) (s : ℕ) :
    2 ^ (e0 + P * s) % M = r := by
  have h : 2 ^ (e0 + P * s) ≡ 2 ^ e0 * 1 ^ s [MOD M] := by
    rw [pow_add, pow_mul]; exact Nat.ModEq.mul_left _ (hP.pow s)
  rw [one_pow, mul_one] at h
  rw [← h0]; exact h

theorem split_i (s : ℕ) : ∃ Q, 2 ^ (770 + 4374 * (162 + 243 * s)) = 256 * (177147 * Q + 157447) :=
  ⟨2 ^ (709350 + 1062882 * s) / 177147, by
    rw [show 770 + 4374 * (162 + 243 * s) = 8 + (709350 + 1062882 * s) by ring, pow_add,
      show (2 : ℕ) ^ 8 = 256 by norm_num]
    congr 1
    have h := Nat.div_add_mod (2 ^ (709350 + 1062882 * s)) 177147
    rw [pow_split (e0 := 709350) (P := 1062882) (M := 177147) (r := 157447) (by decide +kernel) (by decide +kernel) s] at h
    exact h.symm⟩

theorem row_i (s : ℕ) :
    (2 ^ 17 * 2 ^ (770 + 4374 * (162 + 243 * s)) - 1720100) % 3 ^ 11 = 0 ∧
    shortcutStep^[17] (9 * ((2 ^ 17 * 2 ^ (770 + 4374 * (162 + 243 * s)) - 1720100) / 3 ^ 11) - 1) = 2 ^ (770 + 4374 * (162 + 243 * s)) - 12 ∧
    shortcutStep^[25] ((2 ^ 17 * 2 ^ (770 + 4374 * (162 + 243 * s)) - 1720100) / 3 ^ 11) = 1 + 2 ^ (770 + 4374 * (162 + 243 * s)) / 256 := by
  rw [show (2 : ℕ) ^ 17 = 131072 by norm_num, show (3 : ℕ) ^ 11 = 177147 by norm_num]
  obtain ⟨Q, hN⟩ := split_i s
  rw [hN]
  have hC : 131072 * (256 * (177147 * Q + 157447)) - 1720100 = 177147 * (29822932 + 33554432 * Q) := by omega
  rw [hC, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨Nat.mul_mod_right _ _, ?_, ?_⟩
  · rw [show 9 * (29822932 + 33554432 * Q) - 1 = 268406387 + 301989888 * Q by omega]
    rw [show 268406387 + 301989888 * Q = 268406387 + 131072 * (2304 * Q) by ring,
      reach (t := 17) (a := 268406387) (q := 2304) (b := 40306420) (n := 45349632) (P := 131072)
        (by norm_num) (by decide) (by decide) Q]
    omega
  · rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 29822932 + 33554432 * Q = 29822932 + 33554432 * (1 * Q) by ring,
      reach (t := 25) (a := 29822932) (q := 1) (b := 157448) (n := 177147) (P := 33554432)
        (by norm_num) (by decide) (by decide) Q]
    omega

theorem split_ii (s : ℕ) : ∃ Q, 2 ^ (770 + 4374 * (71 + 243 * s)) = 8 * (177147 * Q + 25700) :=
  ⟨2 ^ (311321 + 1062882 * s) / 177147, by
    rw [show 770 + 4374 * (71 + 243 * s) = 3 + (311321 + 1062882 * s) by ring, pow_add,
      show (2 : ℕ) ^ 3 = 8 by norm_num]
    congr 1
    have h := Nat.div_add_mod (2 ^ (311321 + 1062882 * s)) 177147
    rw [pow_split (e0 := 311321) (P := 1062882) (M := 177147) (r := 25700) (by decide +kernel) (by decide +kernel) s] at h
    exact h.symm⟩

theorem row_ii (s : ℕ) :
    (2 ^ 17 * 2 ^ (770 + 4374 * (71 + 243 * s)) - 1510148) % 3 ^ 11 = 0 ∧
    shortcutStep^[20] (9 * ((2 ^ 17 * 2 ^ (770 + 4374 * (71 + 243 * s)) - 1510148) / 3 ^ 11) - 1) = shortcutStep^[3] (2 ^ (770 + 4374 * (71 + 243 * s)) - 12) := by
  rw [show (2 : ℕ) ^ 17 = 131072 by norm_num, show (3 : ℕ) ^ 11 = 177147 by norm_num]
  obtain ⟨Q, hN⟩ := split_ii s
  rw [hN]
  have hC : 131072 * (8 * (177147 * Q + 25700)) - 1510148 = 177147 * (152116 + 1048576 * Q) := by omega
  rw [hC, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨Nat.mul_mod_right _ _, ?_⟩
  have x : shortcutStep^[20] (9 * (152116 + 1048576 * Q) - 1) = 77096 + 531441 * Q := by
    rw [show 9 * (152116 + 1048576 * Q) - 1 = 1369043 + 9437184 * Q by omega]
    rw [show 1369043 + 9437184 * Q = 1369043 + 1048576 * (9 * Q) by ring,
      reach (t := 20) (a := 1369043) (q := 9) (b := 77096) (n := 531441) (P := 1048576)
        (by norm_num) (by decide) (by decide) Q]
  have y : shortcutStep^[3] (8 * (177147 * Q + 25700) - 12) = 77096 + 531441 * Q := by
    rw [show 8 * (177147 * Q + 25700) - 12 = 205588 + 1417176 * Q by omega]
    rw [show 205588 + 1417176 * Q = 205588 + 8 * (177147 * Q) by ring,
      reach (t := 3) (a := 205588) (q := 177147) (b := 77096) (n := 531441) (P := 8)
        (by norm_num) (by decide) (by decide) Q]
  exact x.trans y.symm

theorem split_iii (s : ℕ) : ∃ Q, 2 ^ (770 + 4374 * (2 + 9 * s)) = 8 * (6561 * Q + 6017) :=
  ⟨2 ^ (9515 + 39366 * s) / 6561, by
    rw [show 770 + 4374 * (2 + 9 * s) = 3 + (9515 + 39366 * s) by ring, pow_add,
      show (2 : ℕ) ^ 3 = 8 by norm_num]
    congr 1
    have h := Nat.div_add_mod (2 ^ (9515 + 39366 * s)) 6561
    rw [pow_split (e0 := 9515) (P := 39366) (M := 6561) (r := 6017) (by decide +kernel) (by decide +kernel) s] at h
    exact h.symm⟩

theorem row_iii (s : ℕ) :
    (2 ^ 12 * 2 ^ (770 + 4374 * (2 + 9 * s)) - 52933) % 3 ^ 8 = 0 ∧
    shortcutStep^[12] (9 * ((2 ^ 12 * 2 ^ (770 + 4374 * (2 + 9 * s)) - 52933) / 3 ^ 8) - 1) = 2 ^ (770 + 4374 * (2 + 9 * s)) - 12 ∧
    shortcutStep^[15] ((2 ^ 12 * 2 ^ (770 + 4374 * (2 + 9 * s)) - 52933) / 3 ^ 8) = 2 ^ (770 + 4374 * (2 + 9 * s)) / 8 - 1 := by
  rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, show (3 : ℕ) ^ 8 = 6561 by norm_num]
  obtain ⟨Q, hN⟩ := split_iii s
  rw [hN]
  have hC : 4096 * (8 * (6561 * Q + 6017)) - 52933 = 6561 * (30043 + 32768 * Q) := by omega
  rw [hC, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨Nat.mul_mod_right _ _, ?_, ?_⟩
  · rw [show 9 * (30043 + 32768 * Q) - 1 = 270386 + 294912 * Q by omega]
    rw [show 270386 + 294912 * Q = 270386 + 4096 * (72 * Q) by ring,
      reach (t := 12) (a := 270386) (q := 72) (b := 48124) (n := 52488) (P := 4096)
        (by norm_num) (by decide) (by decide) Q]
    omega
  · rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 30043 + 32768 * Q = 30043 + 32768 * (1 * Q) by ring,
      reach (t := 15) (a := 30043) (q := 1) (b := 6016) (n := 6561) (P := 32768)
        (by norm_num) (by decide) (by decide) Q]
    omega

theorem split_iv (s : ℕ) : ∃ Q, 2 ^ (770 + 4374 * (3 + 9 * s)) = 256 * (6561 * Q + 6544) :=
  ⟨2 ^ (13884 + 39366 * s) / 6561, by
    rw [show 770 + 4374 * (3 + 9 * s) = 8 + (13884 + 39366 * s) by ring, pow_add,
      show (2 : ℕ) ^ 8 = 256 by norm_num]
    congr 1
    have h := Nat.div_add_mod (2 ^ (13884 + 39366 * s)) 6561
    rw [pow_split (e0 := 13884) (P := 39366) (M := 6561) (r := 6544) (by decide +kernel) (by decide +kernel) s] at h
    exact h.symm⟩

theorem row_iv (s : ℕ) :
    (2 ^ 9 * 2 ^ (770 + 4374 * (3 + 9 * s)) - 9077) % 3 ^ 8 = 0 ∧
    shortcutStep^[12] (9 * ((2 ^ 9 * 2 ^ (770 + 4374 * (3 + 9 * s)) - 9077) / 3 ^ 8) - 1) = 2 ^ (770 + 4374 * (3 + 9 * s)) / 8 - 1 ∧
    shortcutStep^[17] ((2 ^ 9 * 2 ^ (770 + 4374 * (3 + 9 * s)) - 9077) / 3 ^ 8) = 1 + 9 * 2 ^ (770 + 4374 * (3 + 9 * s)) / 256 := by
  rw [show (2 : ℕ) ^ 9 = 512 by norm_num, show (3 : ℕ) ^ 8 = 6561 by norm_num]
  obtain ⟨Q, hN⟩ := split_iv s
  rw [hN]
  have hC : 512 * (256 * (6561 * Q + 6544)) - 9077 = 6561 * (130731 + 131072 * Q) := by omega
  rw [hC, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨Nat.mul_mod_right _ _, ?_, ?_⟩
  · rw [show 9 * (130731 + 131072 * Q) - 1 = 1176578 + 1179648 * Q by omega,
      show 256 * (6561 * Q + 6544) = 8 * (32 * (6561 * Q + 6544)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 1176578 + 1179648 * Q = 1176578 + 4096 * (288 * Q) by ring,
      reach (t := 12) (a := 1176578) (q := 288) (b := 209407) (n := 209952) (P := 4096)
        (by norm_num) (by decide) (by decide) Q]
    omega
  · rw [show 9 * (256 * (6561 * Q + 6544)) = 256 * (9 * (6561 * Q + 6544)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 130731 + 131072 * Q = 130731 + 131072 * (1 * Q) by ring,
      reach (t := 17) (a := 130731) (q := 1) (b := 58897) (n := 59049) (P := 131072)
        (by norm_num) (by decide) (by decide) Q]
    omega

end CollatzConjecture.RayBSideWalletRows
