import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.StepFailsAtComponentMin

/-!
# Mersenne-tower lift: the rigid unpaid upper arm (T3 of n-df1e4fe9a2)

For `B = 10 + 144 k`, `t = 17 + 243 k = 2^L w` and `3^(L+2) w = 2^e - 1`, the upper arm `9B - 1`
follows a forced path:

`9B-1 ↦(2) 2^(L+2) w - 1 = 4t-1 ↦(L+2 odd) 3^(L+2) w - 1 = 2^e - 2 ↦(1) 2^(e-1) - 1
 ↦(e-1 odd) 3^(e-1) - 1`,

in `L + e + 4` steps, and every value on it exceeds `B` (so none is a label `196609 x ≤ B`).
`arm` needs only `3^(L+2) w = 2^e - 1`, `e ≥ 1`, `2^L w ≡ 17 (mod 243)` and `27 B = 16·2^L w - 2`;
`upper_arm` is the requested statement with `N = L+2` and `e = 2·3^(N-1)·s`. The source
`n = 576 k + 39 = 4B - 1` reaches `9B - 1` in two steps and has `Nat.size n ≤ L + e`.
-/

namespace CollatzConjecture.MersenneTowerUpperArm

open Function

theorem child_one (k : ℕ) : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U; rw [if_neg (by omega)]; omega

theorem child_two (k : ℕ) : shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k := by
  have h2 : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by
    rw [SRayOneGate.shortcutStep_eq_U]
    unfold SRayOneGate.U; rw [if_pos (by omega)]; omega
  rw [iterate_succ_apply', iterate_one, child_one, h2]

theorem halve (X : ℕ) (hX : 1 ≤ X) : shortcutStep (2 * X - 2) = X - 1 := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U; rw [if_pos (by omega)]; omega

/-- The forced upper arm, from `3^(L+2) w = 2^e - 1` alone. -/
theorem arm (L w e B : ℕ) (he : 1 ≤ e) (hw : 3 ^ (L + 2) * w = 2 ^ e - 1)
    (h243 : (2 ^ L * w) % 243 = 17) (hB : 27 * B = 16 * (2 ^ L * w) - 2) :
    shortcutStep^[2] (9 * B - 1) = 2 ^ (L + 2) * w - 1 ∧
    shortcutStep^[L + 2 + 2] (9 * B - 1) = 2 ^ e - 2 ∧
    shortcutStep^[L + 2 + 3] (9 * B - 1) = 2 ^ (e - 1) - 1 ∧
    shortcutStep^[L + e + 4] (9 * B - 1) = 3 ^ (e - 1) - 1 ∧
    ∀ i ≤ L + e + 4, B < shortcutStep^[i] (9 * B - 1) := by
  have hpe : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hX : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
  have hwpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at h243; simp at h243
    · exact h
  have g : 9 * (2 ^ L * w) ≤ 3 ^ (L + 2) * w := by
    have : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
    calc 9 * (2 ^ L * w) = (9 * 2 ^ L) * w := by ring
      _ ≤ (9 * 3 ^ L) * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 9 this)
      _ = 3 ^ (L + 2) * w := by ring
  have h4 : 2 ^ (L + 2) * w = 4 * (2 ^ L * w) := by rw [pow_add]; ring
  generalize ht : 2 ^ L * w = t at h243 hB h4 g
  obtain ⟨k, rfl⟩ : ∃ k, t = 17 + 243 * k := ⟨(t - 17) / 243, by omega⟩
  have hBk : B = 10 + 144 * k := by omega
  subst hBk
  have h9 : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  have s2 : shortcutStep^[2] (9 * (10 + 144 * k) - 1) = 2 ^ (L + 2) * w - 1 := by
    rw [h9, child_two, h4]; omega
  have sN : shortcutStep^[L + 2 + 2] (9 * (10 + 144 * k) - 1) = 2 ^ e - 2 := by
    rw [iterate_add_apply, s2, adaptive_odd_shift _ _ hwpos]; omega
  have sN3 : shortcutStep^[L + 2 + 3] (9 * (10 + 144 * k) - 1) = 2 ^ (e - 1) - 1 := by
    rw [show L + 2 + 3 = 1 + (L + 2 + 2) by ring, iterate_add_apply, sN, iterate_one, hpe]
    exact halve _ hX
  have sE : shortcutStep^[L + e + 4] (9 * (10 + 144 * k) - 1) = 3 ^ (e - 1) - 1 := by
    rw [show L + e + 4 = (e - 1) + (L + 2 + 3) by omega, iterate_add_apply, sN3]
    have := adaptive_odd_shift (e - 1) 1 one_pos
    simpa using this
  refine ⟨s2, sN, sN3, sE, ?_⟩
  intro i hi
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · interval_cases i
    · rw [iterate_zero_apply]; omega
    · rw [iterate_one, h9, child_one]; omega
    · rw [s2, h4]; omega
  · rcases Nat.lt_or_ge i (L + 2 + 3) with h5 | h5
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have hj : j ≤ L + 2 := by omega
      rw [iterate_add_apply, s2]
      have e1 : 2 ^ (L + 2) * w = 2 ^ j * (2 ^ (L + 2 - j) * w) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
      rw [e1, adaptive_odd_shift _ _ (Nat.mul_pos (by positivity) hwpos)]
      have : 2 ^ j * (2 ^ (L + 2 - j) * w) ≤ 3 ^ j * (2 ^ (L + 2 - j) * w) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
      rw [← e1] at this
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (L + 2 + 3) := ⟨i - (L + 2 + 3), by omega⟩
      have hj : j ≤ e - 1 := by omega
      rw [iterate_add_apply, sN3]
      have e1 : (2 : ℕ) ^ (e - 1) = 2 ^ j * 2 ^ (e - 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      rw [e1, adaptive_odd_shift _ _ (by positivity)]
      have : 2 ^ j * 2 ^ (e - 1 - j) ≤ 3 ^ j * 2 ^ (e - 1 - j) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
      rw [← e1] at this
      omega

/-- **The requested statement** (T3 of n-df1e4fe9a2), with `N = L + 2`, `e = 2·3^(N-1)·s`. -/
theorem upper_arm (L s w t B N e : ℕ) (hL : 1 ≤ L) (hs : 1 ≤ s) (hN : N = L + 2)
    (he : e = 2 * 3 ^ (N - 1) * s) (hw : 3 ^ N * w = 2 ^ e - 1) (ht : t = 2 ^ L * w)
    (h243 : t % 243 = 17) (hB : 27 * B = 16 * t - 2) :
    shortcutStep^[2] (9 * B - 1) = 2 ^ N * w - 1 ∧
    shortcutStep^[N + 2] (9 * B - 1) = 2 ^ e - 2 ∧
    shortcutStep^[N + 3] (9 * B - 1) = 2 ^ (e - 1) - 1 ∧
    shortcutStep^[L + e + 4] (9 * B - 1) = 3 ^ (e - 1) - 1 ∧
    (∀ i ≤ L + e + 4, B < 196609 * shortcutStep^[i] (9 * B - 1)) ∧
    576 * ((t - 17) / 243) + 39 = 4 * B - 1 ∧
    shortcutStep^[2] (576 * ((t - 17) / 243) + 39) = 9 * B - 1 ∧
    Nat.size (576 * ((t - 17) / 243) + 39) ≤ L + e := by
  subst hN ht
  have hepos : 1 ≤ e := by
    rw [he]; exact Nat.mul_pos (Nat.mul_pos two_pos (by positivity)) hs
  obtain ⟨a2, aN, aN3, aE, ab⟩ := arm L w e B hepos hw h243 hB
  have hBpos : 0 < B := by omega
  have hn : 576 * ((2 ^ L * w - 17) / 243) + 39 = 4 * B - 1 := by omega
  refine ⟨a2, aN, aN3, aE, fun i hi => ?_, hn, ?_, ?_⟩
  · have := ab i hi
    omega
  · rw [hn]; exact StepFailsAtComponentMin.two_steps B hBpos
  · rw [hn, Nat.size_le, pow_add]
    have h27 : 27 ≤ 3 ^ (L + 2) := by
      calc (27 : ℕ) = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 27 * w < 2 ^ e := by
      have := Nat.mul_le_mul_right w h27
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      omega
    have h2 : 27 * (2 ^ L * w) < 2 ^ L * 2 ^ e := by
      have := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 2 ^ L by positivity)
      calc 27 * (2 ^ L * w) = 2 ^ L * (27 * w) := by ring
        _ < 2 ^ L * 2 ^ e := this
    omega

end CollatzConjecture.MersenneTowerUpperArm
