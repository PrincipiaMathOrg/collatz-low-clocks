import Mathlib
import Collatz.Community.Ledger.ThreeXPlusOneSemigroup

/-! # Descent in the 3x + 1 semigroup outside the class `-1 (mod 4096)`

`T = shortcutStep`, `S` the 3x + 1 semigroup of `ThreeXPlusOneSemigroup`. Since `n ∈ S` follows
from `T n ∈ S`, and from `p n ∈ S` for each wild multiplier `p ∈ H = {5, 7, 11, 13, 23, 29, 43}`,
a path of `T`-steps and multiplications by elements of `H` that ends below `n` reduces `n ∈ S`
to the membership of a smaller integer.

* `aff_even`, `aff_odd`, `aff_mul`: one step of such a path on an affine family
  `A t + B`, uniformly in `t`;
* `mem_of_forall_ratio`, `mem_of_forall_lt`: if `1 < x`, `x ≢ -1 (mod 4096)` and every
  positive integer `m ≤ (76 / 79) x` (in particular every one below `x`) lies in `S`, then
  `x ∈ S` (Applegate and Lagarias, The 3x + 1 semigroup, Lemma 2.1, with the paths of their
  Tables 1 and 2: 28 residue classes modulo `2^k`, `k ≤ 12`; each path takes `2^k t + s` to
  `c t + d` with `79 c ≤ 76 · 2^k` and `79 d ≤ 76 s`, or `d ≤ 1` when `s ≤ 1`);
* `weak_of_minus_one_class`: the weak 3x + 1 conjecture follows from the induction step for
  the integers `x ≡ -1 (mod 4096)` alone;
* `exists_least_not_mem`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 4096)` and exceeds `2^33`;
* `mem_of_wild_two_pow`: their Lemma 2.3 for `x + 1 = 2^(j + e) u`, `u` odd, `e ≤ 10`,
  `j ≡ 1 (mod 6)`, `j ≥ 7`, given that `(2^j + 1) / 3` is wild;
* `weak_of_wild`: the weak 3x + 1 conjecture follows if every `(2^j + 1) / 3`,
  `j ≡ 1 (mod 6)`, `j ≥ 7`, is wild;
* `mem_of_forall_lt_two_pow_18`, `exists_least_not_mem_two_pow_18`: with the wild multiplier
  `43 = (2^7 + 1) / 3`, the induction step holds outside the class `-1 (mod 2^18)`, and a least
  positive integer outside `S`, if any, is `≡ -1 (mod 2^18)`.

Applegate and Lagarias also show that no finite set of multipliers eliminates the class
`-1 (mod 2^j)` in this way; they treat it with infinitely many wild multipliers. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

/-- An even step on the family `A t + B`, `A = 2 C`, `B = 2 D`. -/
theorem aff_even {A B C D t : ℕ} (hA : A = 2 * C) (hB : B = 2 * D)
    (h : ((C * t + D : ℕ) : ℚ) ∈ S) : ((A * t + B : ℕ) : ℚ) ∈ S := by
  have e : A * t = 2 * (C * t) := by rw [hA, mul_assoc]
  have h0 : (A * t + B) % 2 = 0 := by omega
  have e2 := two_mul_shortcutStep_of_mod_two_eq_zero h0
  have hT : shortcutStep (A * t + B) = C * t + D := by omega
  apply mem_of_shortcutStep
  rw [hT]
  exact h

/-- An odd step on the family `A t + B`, `2 C = 3 A`, `2 D = 3 B + 1`, `B` odd. -/
theorem aff_odd {A B C D t : ℕ} (hA : 2 * C = 3 * A) (hB : 2 * D = 3 * B + 1)
    (hB2 : B % 2 = 1) (h : ((C * t + D : ℕ) : ℚ) ∈ S) : ((A * t + B : ℕ) : ℚ) ∈ S := by
  obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
  have hC : C = 3 * a := by omega
  have e : 2 * a * t = 2 * (a * t) := by rw [mul_assoc]
  have eC : C * t = 3 * (a * t) := by rw [hC, mul_assoc]
  have h1 : (2 * a * t + B) % 2 = 1 := by omega
  have e2 := two_mul_shortcutStep_of_mod_two_eq_one h1
  have hT : shortcutStep (2 * a * t + B) = C * t + D := by omega
  apply mem_of_shortcutStep
  rw [hT]
  exact h

/-- A multiplication by a wild `p` on the family `A t + B`, `C = p A`, `D = p B`. -/
theorem aff_mul {A B C D t p : ℕ} (hp : 0 < p) (hw : ((p : ℚ))⁻¹ ∈ S) (hC : C = p * A)
    (hD : D = p * B) (h : ((C * t + D : ℕ) : ℚ) ∈ S) : ((A * t + B : ℕ) : ℚ) ∈ S := by
  apply mem_of_mul_mem hp hw
  have e : p * (A * t + B) = C * t + D := by rw [hC, hD]; ring
  rw [e]
  exact h

set_option maxHeartbeats 1000000 in
/-- Applegate–Lagarias, Lemma 2.1 with its ratio: outside the class `-1 (mod 4096)`, `x ∈ S`
follows from the membership of the positive integers `m ≤ (76 / 79) x`. -/
theorem mem_of_forall_ratio {x : ℕ} (hx : 1 < x) (h4095 : x % 4096 ≠ 4095)
    (ih : ∀ m : ℕ, 0 < m → 79 * m ≤ 76 * x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 0 := ⟨x / 2, by omega⟩
    refine aff_even (C := 1) (D := 0) (by norm_num) (by norm_num) ?_
    exact ih _ (by omega) (by omega)
  · rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h | h
    · obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t + 1 := ⟨x / 4, by omega⟩
      refine aff_odd (C := 6) (D := 2) (by norm_num) (by norm_num) (by norm_num) ?_
      refine aff_even (C := 3) (D := 1) (by norm_num) (by norm_num) ?_
      exact ih _ (by omega) (by omega)
    · rcases (by omega : x % 8 = 3 ∨ x % 8 = 7) with h | h
      · rcases (by omega : x % 16 = 3 ∨ x % 16 = 11) with h | h
        · obtain ⟨t, rfl⟩ : ∃ t, x = 16 * t + 3 := ⟨x / 16, by omega⟩
          refine aff_odd (C := 24) (D := 5) (by norm_num) (by norm_num) (by norm_num) ?_
          refine aff_odd (C := 36) (D := 8) (by norm_num) (by norm_num) (by norm_num) ?_
          refine aff_even (C := 18) (D := 4) (by norm_num) (by norm_num) ?_
          refine aff_even (C := 9) (D := 2) (by norm_num) (by norm_num) ?_
          exact ih _ (by omega) (by omega)
        · rcases (by omega : x % 32 = 11 ∨ x % 32 = 27) with h | h
          · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 11 := ⟨x / 32, by omega⟩
            refine aff_odd (C := 48) (D := 17) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_odd (C := 72) (D := 26) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_even (C := 36) (D := 13) (by norm_num) (by norm_num) ?_
            refine aff_odd (C := 54) (D := 20) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_even (C := 27) (D := 10) (by norm_num) (by norm_num) ?_
            exact ih _ (by omega) (by omega)
          · rcases (by omega : x % 64 = 27 ∨ x % 64 = 59) with h | h
            · rcases (by omega : x % 128 = 27 ∨ x % 128 = 91) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 27 := ⟨x / 128, by omega⟩
                refine aff_odd (C := 192) (D := 41) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_mul (p := 13) (C := 2496) (D := 533) (by norm_num) inv_thirteen_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 3744) (D := 800) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 1872) (D := 400) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 936) (D := 200) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 468) (D := 100) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 234) (D := 50) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 117) (D := 25) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · rcases (by omega : x % 256 = 91 ∨ x % 256 = 219) with h | h
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 91 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 5) (C := 1280) (D := 455) (by norm_num) inv_five_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_mul (p := 5) (C := 6400) (D := 2275) (by norm_num) inv_five_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 9600) (D := 3413) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_odd (C := 14400) (D := 5120) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 7200) (D := 2560) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 3600) (D := 1280) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 1800) (D := 640) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 900) (D := 320) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 450) (D := 160) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 225) (D := 80) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 219 := ⟨x / 256, by omega⟩
                  refine aff_odd (C := 384) (D := 329) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 576) (D := 494) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 288) (D := 247) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 432) (D := 371) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 648) (D := 557) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 972) (D := 836) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 486) (D := 418) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 243) (D := 209) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
            · rcases (by omega : x % 128 = 59 ∨ x % 128 = 123) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 59 := ⟨x / 128, by omega⟩
                refine aff_odd (C := 192) (D := 89) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 288) (D := 134) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 144) (D := 67) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 216) (D := 101) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 324) (D := 152) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 162) (D := 76) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 81) (D := 38) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · rcases (by omega : x % 256 = 123 ∨ x % 256 = 251) with h | h
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 123 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 7) (C := 1792) (D := 861) (by norm_num) inv_seven_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 2688) (D := 1292) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 1344) (D := 646) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 672) (D := 323) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 1008) (D := 485) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 1512) (D := 728) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 756) (D := 364) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 378) (D := 182) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 189) (D := 91) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 251 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 23) (C := 5888) (D := 5773)
                      (by norm_num) inv_twentythree_mem (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 8832) (D := 8660) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 4416) (D := 4330) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 2208) (D := 2165) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 3312) (D := 3248) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 1656) (D := 1624) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 828) (D := 812) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 414) (D := 406) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 207) (D := 203) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
      · rcases (by omega : x % 16 = 7 ∨ x % 16 = 15) with h | h
        · rcases (by omega : x % 32 = 7 ∨ x % 32 = 23) with h | h
          · rcases (by omega : x % 64 = 7 ∨ x % 64 = 39) with h | h
            · obtain ⟨t, rfl⟩ : ∃ t, x = 64 * t + 7 := ⟨x / 64, by omega⟩
              refine aff_mul (p := 5) (C := 320) (D := 35) (by norm_num) inv_five_mem
                  (by norm_num) (by norm_num) ?_
              refine aff_odd (C := 480) (D := 53) (by norm_num) (by norm_num) (by norm_num) ?_
              refine aff_odd (C := 720) (D := 80) (by norm_num) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 360) (D := 40) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 180) (D := 20) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 90) (D := 10) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 45) (D := 5) (by norm_num) (by norm_num) ?_
              exact ih _ (by omega) (by omega)
            · rcases (by omega : x % 128 = 39 ∨ x % 128 = 103) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 39 := ⟨x / 128, by omega⟩
                refine aff_mul (p := 5) (C := 640) (D := 195) (by norm_num) inv_five_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_mul (p := 7) (C := 4480) (D := 1365) (by norm_num) inv_seven_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 6720) (D := 2048) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 3360) (D := 1024) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 1680) (D := 512) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 840) (D := 256) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 420) (D := 128) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 210) (D := 64) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 105) (D := 32) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · rcases (by omega : x % 256 = 103 ∨ x % 256 = 231) with h | h
                · rcases (by omega : x % 512 = 103 ∨ x % 512 = 359) with h | h
                  · obtain ⟨t, rfl⟩ : ∃ t, x = 512 * t + 103 := ⟨x / 512, by omega⟩
                    refine aff_odd (C := 768) (D := 155) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_odd (C := 1152) (D := 233) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_mul (p := 13) (C := 14976) (D := 3029)
                        (by norm_num) inv_thirteen_mem (by norm_num) (by norm_num) ?_
                    refine aff_odd (C := 22464) (D := 4544) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_even (C := 11232) (D := 2272) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 5616) (D := 1136) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 2808) (D := 568) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 1404) (D := 284) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 702) (D := 142) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 351) (D := 71) (by norm_num) (by norm_num) ?_
                    exact ih _ (by omega) (by omega)
                  · obtain ⟨t, rfl⟩ : ∃ t, x = 512 * t + 359 := ⟨x / 512, by omega⟩
                    refine aff_mul (p := 5) (C := 2560) (D := 1795) (by norm_num) inv_five_mem
                        (by norm_num) (by norm_num) ?_
                    refine aff_mul (p := 7) (C := 17920) (D := 12565) (by norm_num) inv_seven_mem
                        (by norm_num) (by norm_num) ?_
                    refine aff_odd (C := 26880) (D := 18848) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_even (C := 13440) (D := 9424) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 6720) (D := 4712) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 3360) (D := 2356) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 1680) (D := 1178) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 840) (D := 589) (by norm_num) (by norm_num) ?_
                    refine aff_odd (C := 1260) (D := 884) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_even (C := 630) (D := 442) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 315) (D := 221) (by norm_num) (by norm_num) ?_
                    exact ih _ (by omega) (by omega)
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 231 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 5) (C := 1280) (D := 1155) (by norm_num) inv_five_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 1920) (D := 1733) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_odd (C := 2880) (D := 2600) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 1440) (D := 1300) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 720) (D := 650) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 360) (D := 325) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 540) (D := 488) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 270) (D := 244) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 135) (D := 122) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
          · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 23 := ⟨x / 32, by omega⟩
            refine aff_odd (C := 48) (D := 35) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_odd (C := 72) (D := 53) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_odd (C := 108) (D := 80) (by norm_num) (by norm_num) (by norm_num) ?_
            refine aff_even (C := 54) (D := 40) (by norm_num) (by norm_num) ?_
            refine aff_even (C := 27) (D := 20) (by norm_num) (by norm_num) ?_
            exact ih _ (by omega) (by omega)
        · rcases (by omega : x % 32 = 15 ∨ x % 32 = 31) with h | h
          · rcases (by omega : x % 64 = 15 ∨ x % 64 = 47) with h | h
            · rcases (by omega : x % 128 = 15 ∨ x % 128 = 79) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 15 := ⟨x / 128, by omega⟩
                refine aff_odd (C := 192) (D := 23) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 288) (D := 35) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 432) (D := 53) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 648) (D := 80) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 324) (D := 40) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 162) (D := 20) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 81) (D := 10) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · rcases (by omega : x % 256 = 79 ∨ x % 256 = 207) with h | h
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 79 := ⟨x / 256, by omega⟩
                  refine aff_odd (C := 384) (D := 119) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 576) (D := 179) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 864) (D := 269) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 1296) (D := 404) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 648) (D := 202) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 324) (D := 101) (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 486) (D := 152) (by norm_num) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 243) (D := 76) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 207 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 5) (C := 1280) (D := 1035) (by norm_num) inv_five_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 1920) (D := 1553) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_mul (p := 5) (C := 9600) (D := 7765) (by norm_num) inv_five_mem
                      (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 14400) (D := 11648) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 7200) (D := 5824) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 3600) (D := 2912) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 1800) (D := 1456) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 900) (D := 728) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 450) (D := 364) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 225) (D := 182) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
            · rcases (by omega : x % 128 = 47 ∨ x % 128 = 111) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 47 := ⟨x / 128, by omega⟩
                refine aff_mul (p := 13) (C := 1664) (D := 611) (by norm_num) inv_thirteen_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 2496) (D := 917) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 3744) (D := 1376) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 1872) (D := 688) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 936) (D := 344) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 468) (D := 172) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 234) (D := 86) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 117) (D := 43) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 111 := ⟨x / 128, by omega⟩
                refine aff_mul (p := 11) (C := 1408) (D := 1221) (by norm_num) inv_eleven_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 2112) (D := 1832) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 1056) (D := 916) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 528) (D := 458) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 264) (D := 229) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 396) (D := 344) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 198) (D := 172) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 99) (D := 86) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
          · rcases (by omega : x % 64 = 31 ∨ x % 64 = 63) with h | h
            · obtain ⟨t, rfl⟩ : ∃ t, x = 64 * t + 31 := ⟨x / 64, by omega⟩
              refine aff_mul (p := 11) (C := 704) (D := 341) (by norm_num) inv_eleven_mem
                  (by norm_num) (by norm_num) ?_
              refine aff_odd (C := 1056) (D := 512) (by norm_num) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 528) (D := 256) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 264) (D := 128) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 132) (D := 64) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 66) (D := 32) (by norm_num) (by norm_num) ?_
              refine aff_even (C := 33) (D := 16) (by norm_num) (by norm_num) ?_
              exact ih _ (by omega) (by omega)
            · rcases (by omega : x % 128 = 63 ∨ x % 128 = 127) with h | h
              · obtain ⟨t, rfl⟩ : ∃ t, x = 128 * t + 63 := ⟨x / 128, by omega⟩
                refine aff_mul (p := 11) (C := 1408) (D := 693) (by norm_num) inv_eleven_mem
                    (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 2112) (D := 1040) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 1056) (D := 520) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 528) (D := 260) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 264) (D := 130) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 132) (D := 65) (by norm_num) (by norm_num) ?_
                refine aff_odd (C := 198) (D := 98) (by norm_num) (by norm_num) (by norm_num) ?_
                refine aff_even (C := 99) (D := 49) (by norm_num) (by norm_num) ?_
                exact ih _ (by omega) (by omega)
              · rcases (by omega : x % 256 = 127 ∨ x % 256 = 255) with h | h
                · obtain ⟨t, rfl⟩ : ∃ t, x = 256 * t + 127 := ⟨x / 256, by omega⟩
                  refine aff_mul (p := 43) (C := 11008) (D := 5461)
                      (by norm_num) inv_fortythree_mem (by norm_num) (by norm_num) ?_
                  refine aff_odd (C := 16512) (D := 8192) (by norm_num) (by norm_num)
                      (by norm_num) ?_
                  refine aff_even (C := 8256) (D := 4096) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 4128) (D := 2048) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 2064) (D := 1024) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 1032) (D := 512) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 516) (D := 256) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 258) (D := 128) (by norm_num) (by norm_num) ?_
                  refine aff_even (C := 129) (D := 64) (by norm_num) (by norm_num) ?_
                  exact ih _ (by omega) (by omega)
                · rcases (by omega : x % 512 = 255 ∨ x % 512 = 511) with h | h
                  · obtain ⟨t, rfl⟩ : ∃ t, x = 512 * t + 255 := ⟨x / 512, by omega⟩
                    refine aff_mul (p := 43) (C := 22016) (D := 10965)
                        (by norm_num) inv_fortythree_mem (by norm_num) (by norm_num) ?_
                    refine aff_odd (C := 33024) (D := 16448) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_even (C := 16512) (D := 8224) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 8256) (D := 4112) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 4128) (D := 2056) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 2064) (D := 1028) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 1032) (D := 514) (by norm_num) (by norm_num) ?_
                    refine aff_even (C := 516) (D := 257) (by norm_num) (by norm_num) ?_
                    refine aff_odd (C := 774) (D := 386) (by norm_num) (by norm_num)
                        (by norm_num) ?_
                    refine aff_even (C := 387) (D := 193) (by norm_num) (by norm_num) ?_
                    exact ih _ (by omega) (by omega)
                  · rcases (by omega : x % 1024 = 511 ∨ x % 1024 = 1023) with h | h
                    · obtain ⟨t, rfl⟩ : ∃ t, x = 1024 * t + 511 := ⟨x / 1024, by omega⟩
                      refine aff_odd (C := 1536) (D := 767) (by norm_num) (by norm_num)
                          (by norm_num) ?_
                      refine aff_mul (p := 29) (C := 44544) (D := 22243)
                          (by norm_num) inv_twentynine_mem (by norm_num) (by norm_num) ?_
                      refine aff_odd (C := 66816) (D := 33365) (by norm_num) (by norm_num)
                          (by norm_num) ?_
                      refine aff_odd (C := 100224) (D := 50048) (by norm_num) (by norm_num)
                          (by norm_num) ?_
                      refine aff_even (C := 50112) (D := 25024) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 25056) (D := 12512) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 12528) (D := 6256) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 6264) (D := 3128) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 3132) (D := 1564) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 1566) (D := 782) (by norm_num) (by norm_num) ?_
                      refine aff_even (C := 783) (D := 391) (by norm_num) (by norm_num) ?_
                      exact ih _ (by omega) (by omega)
                    · rcases (by omega : x % 2048 = 1023 ∨ x % 2048 = 2047) with h | h
                      · obtain ⟨t, rfl⟩ : ∃ t, x = 2048 * t + 1023 := ⟨x / 2048, by omega⟩
                        refine aff_mul (p := 11) (C := 22528) (D := 11253)
                            (by norm_num) inv_eleven_mem (by norm_num) (by norm_num) ?_
                        refine aff_odd (C := 33792) (D := 16880) (by norm_num) (by norm_num)
                            (by norm_num) ?_
                        refine aff_even (C := 16896) (D := 8440) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 8448) (D := 4220) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 4224) (D := 2110) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 2112) (D := 1055) (by norm_num) (by norm_num) ?_
                        refine aff_mul (p := 11) (C := 23232) (D := 11605)
                            (by norm_num) inv_eleven_mem (by norm_num) (by norm_num) ?_
                        refine aff_odd (C := 34848) (D := 17408) (by norm_num) (by norm_num)
                            (by norm_num) ?_
                        refine aff_even (C := 17424) (D := 8704) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 8712) (D := 4352) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 4356) (D := 2176) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 2178) (D := 1088) (by norm_num) (by norm_num) ?_
                        refine aff_even (C := 1089) (D := 544) (by norm_num) (by norm_num) ?_
                        exact ih _ (by omega) (by omega)
                      · rcases (by omega : x % 4096 = 2047 ∨ x % 4096 = 4095) with h | h
                        · obtain ⟨t, rfl⟩ : ∃ t, x = 4096 * t + 2047 := ⟨x / 4096, by omega⟩
                          refine aff_mul (p := 11) (C := 45056) (D := 22517)
                              (by norm_num) inv_eleven_mem (by norm_num) (by norm_num) ?_
                          refine aff_odd (C := 67584) (D := 33776) (by norm_num) (by norm_num)
                              (by norm_num) ?_
                          refine aff_even (C := 33792) (D := 16888) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 16896) (D := 8444) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 8448) (D := 4222) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 4224) (D := 2111) (by norm_num) (by norm_num) ?_
                          refine aff_mul (p := 11) (C := 46464) (D := 23221)
                              (by norm_num) inv_eleven_mem (by norm_num) (by norm_num) ?_
                          refine aff_odd (C := 69696) (D := 34832) (by norm_num) (by norm_num)
                              (by norm_num) ?_
                          refine aff_even (C := 34848) (D := 17416) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 17424) (D := 8708) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 8712) (D := 4354) (by norm_num) (by norm_num) ?_
                          refine aff_even (C := 4356) (D := 2177) (by norm_num) (by norm_num) ?_
                          refine aff_odd (C := 6534) (D := 3266) (by norm_num) (by norm_num)
                              (by norm_num) ?_
                          refine aff_even (C := 3267) (D := 1633) (by norm_num) (by norm_num) ?_
                          exact ih _ (by omega) (by omega)
                        · exact absurd h h4095


/-- Applegate–Lagarias, Lemma 2.1: the induction step of the weak 3x + 1 conjecture holds
outside the class `-1 (mod 4096)`. -/
theorem mem_of_forall_lt {x : ℕ} (hx : 1 < x) (h4095 : x % 4096 ≠ 4095)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S :=
  mem_of_forall_ratio hx h4095 fun m hm hmx => ih m hm (by omega)
/-- The weak 3x + 1 conjecture reduces to its induction step on the class `-1 (mod 4096)`. -/
theorem weak_of_minus_one_class
    (h : ∀ x : ℕ, 0 < x → x % 4096 = 4095 → (∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) →
      (x : ℚ) ∈ S)
    (n : ℕ) (hn : 0 < n) : (n : ℚ) ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    have ih : ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := fun m hm hmn => ihn m hmn hm
    by_cases h1 : n = 1
    · subst h1
      rw [Nat.cast_one]
      exact S.one_mem
    by_cases hc : n % 4096 = 4095
    · exact h n hn hc ih
    · exact mem_of_forall_lt (by omega) hc ih

/-- A least positive integer outside `S`, if one exists, is `≡ -1 (mod 4096)` and exceeds
`2^33`. -/
theorem exists_least_not_mem (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 4096 = 4095 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  classical
  have hs := Nat.find_spec h
  have ih : ∀ m : ℕ, 0 < m → m < Nat.find h → (m : ℚ) ∈ S := fun m hm hmn => by
    by_contra hc
    exact Nat.find_min h hmn ⟨hm, hc⟩
  have h1 : 1 < Nat.find h := by
    by_contra h1
    have e : Nat.find h = 1 := by omega
    apply hs.2
    rw [e, Nat.cast_one]
    exact S.one_mem
  refine ⟨Nat.find h, ?_, ?_, hs.2, ih⟩
  · by_contra hb
    push Not at hb
    exact hs.2 (mem_of_le_two_pow_33 hs.1 hb)
  · by_contra hc
    exact hs.2 (mem_of_forall_lt h1 hc ih)

/-! ## The class `-1 (mod 4096)` via the multipliers `(2^j + 1) / 3` -/

theorem exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ k u : ℕ, u % 2 = 1 ∧ n = 2 ^ k * u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨k, u, hu, e⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, u, hu, ?_⟩
      rw [pow_succ, mul_assoc, mul_comm 2 u, ← mul_assoc, ← e]
      omega
    · exact ⟨0, n, h, by rw [pow_zero, one_mul]⟩

theorem le_of_two_pow_dvd {a b u : ℕ} (hu : u % 2 = 1) (h : 2 ^ a ∣ 2 ^ b * u) : a ≤ b := by
  by_contra hab
  push Not at hab
  have e : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ b) h
  have h3 : 2 ∣ u := (dvd_pow_self 2 (by omega : a - b ≠ 0)).trans h2
  omega

/-- Applegate–Lagarias, Lemma 2.3: let `x + 1 = 2^(j + e) u` with `u` odd, `e ≤ 10`,
`j ≡ 1 (mod 6)`, `j ≥ 7`. If `m = (2^j + 1) / 3` is wild and every positive integer below `x`
lies in `S`, then `x ∈ S`. (Lemma 2.2 gives `T^j (m x) = x + 2^e u`, which is
`≢ -1 (mod 4096)` and at most `(129 / 128) x + 1`; Lemma 2.1 then descends below `x`.) -/
theorem mem_of_wild_two_pow {x u j e : ℕ} (hj : j % 6 = 1) (hj7 : 7 ≤ j) (he : e ≤ 10)
    (hu : u % 2 = 1) (hx : x + 1 = 2 ^ (j + e) * u)
    (hw : (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  have h2j : 2 ^ j % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
  have h3 : 2 ^ j % 3 = 2 := by
    rw [show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hm : 3 * ((2 ^ j + 1) / 3) = 2 ^ j + 1 := by omega
  have h128 : 128 ≤ 2 ^ j :=
    calc (128 : ℕ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj7
  have hxt : x + 1 = 2 ^ j * (2 ^ e * u) := by rw [hx, pow_add, mul_assoc]
  refine mem_of_add_mem (by omega) hm hxt hw ?_
  have hy : x + 2 ^ e * u + 1 = 2 ^ e * (u * (2 ^ j + 1)) :=
    calc x + 2 ^ e * u + 1 = (x + 1) + 2 ^ e * u := by ring
      _ = 2 ^ j * (2 ^ e * u) + 2 ^ e * u := by rw [hxt]
      _ = 2 ^ e * (u * (2 ^ j + 1)) := by ring
  have hodd : (u * (2 ^ j + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hu]
    omega
  have hmod : (x + 2 ^ e * u) % 4096 ≠ 4095 := by
    intro h4
    have hd : 2 ^ 12 ∣ 2 ^ e * (u * (2 ^ j + 1)) := by
      rw [← hy, show (2 : ℕ) ^ 12 = 4096 by norm_num]
      omega
    have := le_of_two_pow_dvd hodd hd
    omega
  have ht : 128 * (2 ^ e * u) ≤ x + 1 := by
    rw [hxt]
    exact Nat.mul_le_mul_right _ h128
  have hT : 0 < 2 ^ e * u := Nat.mul_pos (by positivity) (by omega)
  exact mem_of_forall_ratio (by omega) hmod fun m hm0 hmx => ih m hm0 (by omega)

/-- If `(2^j + 1) / 3` is wild for every `j ≡ 1 (mod 6)`, `j ≥ 7`, then the weak 3x + 1
conjecture holds. -/
theorem weak_of_wild
    (hw : ∀ j : ℕ, j % 6 = 1 → 7 ≤ j → (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S)
    (n : ℕ) (hn : 0 < n) : (n : ℚ) ∈ S := by
  refine weak_of_minus_one_class (fun x _ hc ih => ?_) n hn
  obtain ⟨k, u, hu, hk⟩ := exists_two_pow_mul_odd (x + 1) (by omega)
  have h12 : 12 ≤ k := by
    have hd : 2 ^ 12 ∣ 2 ^ k * u := by
      rw [← hk, show (2 : ℕ) ^ 12 = 4096 by norm_num]
      omega
    exact le_of_two_pow_dvd hu hd
  exact mem_of_wild_two_pow (j := 6 * ((k - 6) / 6) + 1) (e := k - (6 * ((k - 6) / 6) + 1))
    (by omega) (by omega) (by omega) hu
    (by rw [hk, show 6 * ((k - 6) / 6) + 1 + (k - (6 * ((k - 6) / 6) + 1)) = k by omega])
    (hw _ (by omega) (by omega)) ih

/-- With the wild multiplier `43 = (2^7 + 1) / 3`: the induction step of the weak 3x + 1
conjecture holds outside the class `-1 (mod 2^18)`. -/
theorem mem_of_forall_lt_two_pow_18 {x : ℕ} (hx : 1 < x) (h : x % 262144 ≠ 262143)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  by_cases hc : x % 4096 = 4095
  · obtain ⟨k, u, hu, hk⟩ := exists_two_pow_mul_odd (x + 1) (by omega)
    have h12 : 12 ≤ k := by
      have hd : 2 ^ 12 ∣ 2 ^ k * u := by
        rw [← hk, show (2 : ℕ) ^ 12 = 4096 by norm_num]
        omega
      exact le_of_two_pow_dvd hu hd
    have h17 : k ≤ 17 := by
      by_contra h18
      push Not at h18
      have hd : 2 ^ 18 ∣ x + 1 := by
        rw [hk]
        exact (pow_dvd_pow 2 h18).trans (dvd_mul_right _ _)
      rw [show (2 : ℕ) ^ 18 = 262144 by norm_num] at hd
      omega
    have h43 : (((2 ^ 7 + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
      rw [show (2 ^ 7 + 1) / 3 = 43 by norm_num]
      exact inv_fortythree_mem
    exact mem_of_wild_two_pow (j := 7) (e := k - 7) (by norm_num) le_rfl (by omega) hu
      (by rw [hk, show 7 + (k - 7) = k by omega]) h43 ih
  · exact mem_of_forall_lt hx hc ih

/-- A least positive integer outside `S`, if one exists, is `≡ -1 (mod 2^18)`. -/
theorem exists_least_not_mem_two_pow_18 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 262144 = 262143 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_18 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

end CollatzConjecture.ThreeXPlusOneSemigroup
