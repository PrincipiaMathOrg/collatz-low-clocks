import Collatz.Community.Ledger.Row9013UpperPurchase
import Collatz.Community.Ledger.Row9013UpperWord

/-!
# Row 9013, `t = 46 + 729 z`: the live original-price upper comparison (file 3 of 3)

Part lean-09a91913b4a1, source note n-2af12976fd. `row9013_t46` : for every `z`, with
`X = 2^(1238170 + 3188646 (46 + 729 z))`, `B = 144 X - 134`, `c = (2^22 X - 7176802)/3^11`:
`S c` (through `paperRequests[122]`, source surviving its full `Nat.size` window),
`V c < V B` at the original rank `V = rank Nat.size paperRequests 196609`,
`P (9B-1) ↔ P (9c-1)` for every shortcut-invariant `P` (the 54-letter ordinary word),
and `T^[31] c = 2 + 9 X / 512`.

`2^E mod 3^20` is computed by a square-and-multiply chain `pmc_*` through the
variable-exponent steps `sq_step`/`sq_step1` (so the kernel never evaluates a literal power),
plus Euler's theorem at `φ(3^20) = 2324522934`; CRT with `2^40` gives `X ≡ x0 mod 2^40 3^20`.
-/

namespace CollatzConjecture
namespace Row9013UpperFamily

open TriplingOneFamilySparseRequests TriplingMersenneSupport Row9013UpperPurchase Row9013UpperWord

theorem pow_mod_zero (E k : ℕ) (h : k ≤ E) : 2 ^ E % 2 ^ k = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)

theorem sq_step (h v r : ℕ) (H : 2 ^ h % 3486784401 = v) (hr : v * v % 3486784401 = r) :
    2 ^ (h * 2) % 3486784401 = r := by
  rw [pow_mul, Nat.pow_mod, H, sq]
  exact hr

theorem sq_step1 (h v r : ℕ) (H : 2 ^ h % 3486784401 = v) (hr : v * v * 2 % 3486784401 = r) :
    2 ^ (h * 2 + 1) % 3486784401 = r := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, H, sq, ← Nat.mul_mod]
  exact hr

theorem pmc_1 : 2 ^ 1 % 3486784401 = 2 := by norm_num

theorem pmc_2 : 2 ^ 2 % 3486784401 = 4 := by
  have e : (2 : ℕ) ^ 2 = (2 ^ 1) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_1]

theorem pmc_4 : 2 ^ 4 % 3486784401 = 16 := by
  have e : (2 : ℕ) ^ 4 = (2 ^ 2) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_2]

theorem pmc_8 : 2 ^ 8 % 3486784401 = 256 := by
  have e : (2 : ℕ) ^ 8 = (2 ^ 4) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_4]

theorem pmc_17 : 2 ^ 17 % 3486784401 = 131072 := by
  have e : (2 : ℕ) ^ 17 = (2 ^ 8) ^ 2 * 2 := by rw [← pow_mul, ← pow_succ]
  rw [e, Nat.mul_mod, Nat.pow_mod, pmc_8]

theorem pmc_35 : 2 ^ 35 % 3486784401 = 2978678759 := by
  have e : (2 : ℕ) ^ 35 = (2 ^ 17) ^ 2 * 2 := by rw [← pow_mul, ← pow_succ]
  rw [e, Nat.mul_mod, Nat.pow_mod, pmc_17]

theorem pmc_70 : 2 ^ 70 % 3486784401 = 623750146 := by
  have e : (2 : ℕ) ^ 70 = (2 ^ 35) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_35]

theorem pmc_141 : 2 ^ 141 % 3486784401 = 859185161 := by
  have e : (2 : ℕ) ^ 141 = (2 ^ 70) ^ 2 * 2 := by rw [← pow_mul, ← pow_succ]
  rw [e, Nat.mul_mod, Nat.pow_mod, pmc_70]

theorem pmc_282 : 2 ^ 282 % 3486784401 = 3374624476 := by
  have e : (2 : ℕ) ^ 282 = (2 ^ 141) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_141]

theorem pmc_564 : 2 ^ 564 % 3486784401 = 1373091760 := by
  have e : (2 : ℕ) ^ 564 = (2 ^ 282) ^ 2 := by rw [← pow_mul]
  rw [e, Nat.pow_mod, pmc_282]

theorem pmc_1128 : 2 ^ 1128 % 3486784401 = 2290926016 := by
  have H := sq_step 564 1373091760 2290926016 pmc_564 (by norm_num)
  rwa [show 564 * 2 = 1128 by norm_num] at H

theorem pmc_2257 : 2 ^ 2257 % 3486784401 = 22646135 := by
  have H := sq_step1 1128 2290926016 22646135 pmc_1128 (by norm_num)
  rwa [show 1128 * 2 + 1 = 2257 by norm_num] at H

theorem pmc_4514 : 2 ^ 4514 % 3486784401 = 720385942 := by
  have H := sq_step 2257 22646135 720385942 pmc_2257 (by norm_num)
  rwa [show 2257 * 2 = 4514 by norm_num] at H

theorem pmc_9028 : 2 ^ 9028 % 3486784401 = 429952264 := by
  have H := sq_step 4514 720385942 429952264 pmc_4514 (by norm_num)
  rwa [show 4514 * 2 = 9028 by norm_num] at H

theorem pmc_18056 : 2 ^ 18056 % 3486784401 = 3100945468 := by
  have H := sq_step 9028 429952264 3100945468 pmc_9028 (by norm_num)
  rwa [show 9028 * 2 = 18056 by norm_num] at H

theorem pmc_36112 : 2 ^ 36112 % 3486784401 = 1682386108 := by
  have H := sq_step 18056 3100945468 1682386108 pmc_18056 (by norm_num)
  rwa [show 18056 * 2 = 36112 by norm_num] at H

theorem pmc_72224 : 2 ^ 72224 % 3486784401 = 1082561071 := by
  have H := sq_step 36112 1682386108 1082561071 pmc_36112 (by norm_num)
  rwa [show 36112 * 2 = 72224 by norm_num] at H

theorem pmc_144449 : 2 ^ 144449 % 3486784401 = 2722051940 := by
  have H := sq_step1 72224 1082561071 2722051940 pmc_72224 (by norm_num)
  rwa [show 72224 * 2 + 1 = 144449 by norm_num] at H

theorem pmc_288898 : 2 ^ 288898 % 3486784401 = 1124227006 := by
  have H := sq_step 144449 2722051940 1124227006 pmc_144449 (by norm_num)
  rwa [show 144449 * 2 = 288898 by norm_num] at H

theorem pmc_577796 : 2 ^ 577796 % 3486784401 = 1028305768 := by
  have H := sq_step 288898 1124227006 1028305768 pmc_288898 (by norm_num)
  rwa [show 288898 * 2 = 577796 by norm_num] at H

theorem pmc_1155592 : 2 ^ 1155592 % 3486784401 = 2399840809 := by
  have H := sq_step 577796 1028305768 2399840809 pmc_577796 (by norm_num)
  rwa [show 577796 * 2 = 1155592 by norm_num] at H

theorem pmc_2311185 : 2 ^ 2311185 % 3486784401 = 2833965908 := by
  have H := sq_step1 1155592 2399840809 2833965908 pmc_1155592 (by norm_num)
  rwa [show 1155592 * 2 + 1 = 2311185 by norm_num] at H

theorem pmc_4622371 : 2 ^ 4622371 % 3486784401 = 470595035 := by
  have H := sq_step1 2311185 2833965908 470595035 pmc_2311185 (by norm_num)
  rwa [show 2311185 * 2 + 1 = 4622371 by norm_num] at H

theorem pmc_9244742 : 2 ^ 9244742 % 3486784401 = 3246202408 := by
  have H := sq_step 4622371 470595035 3246202408 pmc_4622371 (by norm_num)
  rwa [show 4622371 * 2 = 9244742 by norm_num] at H

theorem pmc_18489485 : 2 ^ 18489485 % 3486784401 = 81021029 := by
  have H := sq_step1 9244742 3246202408 81021029 pmc_9244742 (by norm_num)
  rwa [show 9244742 * 2 + 1 = 18489485 by norm_num] at H

theorem pmc_36978971 : 2 ^ 36978971 % 3486784401 = 567861575 := by
  have H := sq_step1 18489485 81021029 567861575 pmc_18489485 (by norm_num)
  rwa [show 18489485 * 2 + 1 = 36978971 by norm_num] at H

theorem pmc_73957943 : 2 ^ 73957943 % 3486784401 = 3223239719 := by
  have H := sq_step1 36978971 567861575 3223239719 pmc_36978971 (by norm_num)
  rwa [show 36978971 * 2 + 1 = 73957943 by norm_num] at H

theorem pmc_147915886 : 2 ^ 147915886 % 3486784401 = 2547918196 := by
  have H := sq_step 73957943 3223239719 2547918196 pmc_73957943 (by norm_num)
  rwa [show 73957943 * 2 = 147915886 by norm_num] at H

theorem pm : 2 ^ 147915886 % 3486784401 = 2547918196 := pmc_147915886

theorem euler20 : 2 ^ 2324522934 % 3486784401 = 1 := by
  have h := Nat.ModEq.pow_totient (show Nat.Coprime 2 (3 ^ 20) by norm_num)
  rw [Nat.totient_prime_pow (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

theorem X_mod (z : ℕ) : 2 ^ (1238170 + 3188646 * (46 + 729 * z)) % 3486784401 = 2547918196 := by
  rw [show 1238170 + 3188646 * (46 + 729 * z) = 147915886 + 2324522934 * z by ring, pow_add,
    pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 2324522934), euler20, pm]
  norm_num

theorem row9013_of_X (E : ℕ) (hE : 80 ≤ E) (hX3 : 2 ^ E % 3486784401 = 2547918196)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    S ((4194304 * 2 ^ E - 7176802) / 177147) ∧
      rank Nat.size paperRequests 196609 ((4194304 * 2 ^ E - 7176802) / 177147) <
        rank Nat.size paperRequests 196609 (144 * 2 ^ E - 134) ∧
      (P (9 * (144 * 2 ^ E - 134) - 1) ↔ P (9 * ((4194304 * 2 ^ E - 7176802) / 177147) - 1)) ∧
      shortcutStep^[31] ((4194304 * 2 ^ E - 7176802) / 177147) = 2 + 9 * 2 ^ E / 512 := by
  have hX40 : 2 ^ E % 1099511627776 = 0 := by
    have h := pow_mod_zero E 40 (by omega)
    rwa [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num] at h
  have hXK : 2 ^ E % 3833759992447475122176 = 2198886398240179093504 := by
    have h1 : 2 ^ E ≡ 2198886398240179093504 [MOD 2 ^ 40] := by
      show 2 ^ E % 2 ^ 40 = 2198886398240179093504 % 2 ^ 40
      rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num, hX40] <;> norm_num
    have h2 : 2 ^ E ≡ 2198886398240179093504 [MOD 3 ^ 20] := by
      show 2 ^ E % 3 ^ 20 = 2198886398240179093504 % 3 ^ 20
      rw [show (3 : ℕ) ^ 20 = 3486784401 by norm_num, hX3] <;> norm_num
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (2 ^ 40) (3 ^ 20))).mp ⟨h1, h2⟩
    have h' : 2 ^ E % (2 ^ 40 * 3 ^ 20) = 2198886398240179093504 % (2 ^ 40 * 3 ^ 20) := h
    rw [show (2 : ℕ) ^ 40 * 3 ^ 20 = 3833759992447475122176 by norm_num] at h'
    rw [h'] <;> norm_num
  obtain ⟨R, hX⟩ : ∃ R, 2 ^ E = 3833759992447475122176 * R + 2198886398240179093504 :=
    ⟨2 ^ E / 3833759992447475122176, by have := Nat.div_add_mod (2 ^ E) 3833759992447475122176; omega⟩
  have hR : 1 ≤ R := by
    have h72 : 2 ^ 72 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show (2 : ℕ) ^ 72 = 4722366482869645213696 by norm_num, hX] at h72
    omega
  have hc : (4194304 * 2 ^ E - 7176802) / 177147 = (90771815900706276114432 * R + 52062964745010506147962) := by
    rw [hX]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by omega)
  have h9B : 9 * (144 * 2 ^ E - 134) - 1 = (4968552950211927758340096 * R + 2849756772119272105179977) := by
    rw [hX]
    omega
  have h9c : 9 * (90771815900706276114432 * R + 52062964745010506147962) - 1 = (816946343106356485029888 * R + 468566682705094555331657) := by omega
  have hT : 2 + 9 * 2 ^ E / 512 = (67390312367240773632 * R + 38652299969065648130) := by
    rw [hX]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact c_in_S E R (by omega) hR hX
  · rw [hc, hX]
    exact price_lt E R (by omega) hR hX
  · rw [hc, h9B, h9c]
    exact upper_word hp R hR
  · rw [hc, hT]
    exact cT_31 R hR

/-- The whole family `t = 46 + 729 z` of row 9013. -/
theorem row9013_t46 (z : ℕ) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    S ((4194304 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 7176802) / 177147) ∧
      rank Nat.size paperRequests 196609
          ((4194304 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 7176802) / 177147) <
        rank Nat.size paperRequests 196609 (144 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 134) ∧
      (P (9 * (144 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 134) - 1) ↔
        P (9 * ((4194304 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 7176802) / 177147) - 1)) ∧
      shortcutStep^[31] ((4194304 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) - 7176802) / 177147) =
        2 + 9 * 2 ^ (1238170 + 3188646 * (46 + 729 * z)) / 512 :=
  row9013_of_X _ (by omega) (X_mod z) hp

end Row9013UpperFamily
end CollatzConjecture

#print axioms CollatzConjecture.Row9013UpperFamily.row9013_t46
