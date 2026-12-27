import Mathlib
import Collatz.Community.Ledger.TowerCallback
import Collatz.Community.Ledger.TowerFamily21
import Collatz.Community.Ledger.UnequalClockWindow
import Collatz.Community.Ledger.UnequalClockSInfinite
import Collatz.Community.Ledger.TriplingPositivePoleOriginalRequest

/-!
# Small-cofactor (2;1,4) parents lie in S, and StepOnS holds on infinitely many of them

`in_S_small` (cf. Proposition 1 of n-3b6c096405, through row #8677 instead of ray 0): if
`17 + 243k = 2^h w`, `h ≥ 23` and `2^(h-2+size w) ≤ 3^(h-2)`, then `B = 10 + 144k ∈ S`. The
source `x = 2^(h-2) w - 1` climbs for `h-2` odd steps to `3^(h-2) w - 1`, and in the remaining
`≤ size w` steps of its binary horizon it cannot halve below `x`.

`exists_w21_small`: the δ = 21 class of n-375b7a9257 has a member with `w < 2^59` at every
height. `stepOnS21 h` (`h ≥ 103`): there is a parent `B = 10 + 144k` of tower height `h`
with `S B` and `OriginalWalletGraph.Callback B`, the literal `B`-instance of
`OneFamilyChainEndToEnd.StepOnS`. `callback_infinite`: infinitely many such `k`.
-/

namespace CollatzConjecture.TowerCallbackInS


open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockNonempty

theorem in_S_small {h w k : ℕ} (hh : 23 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (small : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 2)) :
    TriplingMersenneSupport.S (10 + 144 * k) := by
  obtain ⟨a, hka, hx⟩ := TriplingPositivePoleOriginalRequest.original_coordinates hh hv.symm
  have hB : 10 + 144 * k = 1330138 + 1179648 * a := by omega
  rw [hB]
  apply TriplingPositivePoleOriginalRequest.original_support
  rw [← hx, ← UnequalClockBothPaid.T_eq]
  intro i hi
  have hwlt : w < 2 ^ Nat.size w := Nat.lt_size_self w
  have hX : 1 ≤ 2 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hxlt : 2 ^ (h - 2) * w - 1 < 2 ^ (h - 2 + Nat.size w) := by
    rw [pow_add]
    have := Nat.mul_lt_mul_of_pos_left hwlt (by positivity : 0 < 2 ^ (h - 2))
    omega
  have hsize : Nat.size (2 ^ (h - 2) * w - 1) ≤ h - 2 + Nat.size w := Nat.size_le.mpr hxlt
  rcases le_or_gt i (h - 2) with hi2 | hi2
  · have e : 2 ^ (h - 2) * w = 2 ^ i * (2 ^ (h - 2 - i) * w) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [e, UnequalClockUpperArm.odd_chain i _ (by positivity)]
    have h23 : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
    have := Nat.mul_le_mul_right (2 ^ (h - 2 - i) * w) h23
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = (h - 2) + j := ⟨i - (h - 2), by omega⟩
    apply UnequalClockWindow.after
    rw [UnequalClockUpperArm.odd_chain (h - 2) w hw]
    have hj : 2 ^ j ≤ 2 ^ Nat.size w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hA : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h1 : 2 ^ j * (2 ^ (h - 2) * w) ≤ 2 ^ Nat.size w * (2 ^ (h - 2) * w) :=
      Nat.mul_le_mul_right _ hj
    have h2 : 2 ^ Nat.size w * (2 ^ (h - 2) * w) = 2 ^ (h - 2 + Nat.size w) * w := by
      rw [pow_add]; ring
    have h3 : 2 ^ (h - 2 + Nat.size w) * w ≤ 3 ^ (h - 2) * w := Nat.mul_le_mul_right w small
    rw [Nat.mul_sub_one]
    have h4 : 2 ^ j ≤ 2 ^ j * (2 ^ (h - 2) * w) := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem exists_w21_small (h : ℕ) :
    ∃ w, 0 < w ∧ w < 2 ^ 59 ∧ 2 ^ h * w % 243 = 17 ∧
      3 ^ (h - 19) * w % 2 ^ 50 = 491007206725627 := by
  obtain ⟨m1, hm1⟩ := inv_exists
    (Nat.Coprime.pow h 5 (by norm_num : Nat.Coprime 2 3)) (by norm_num : 1 < 3 ^ 5)
  obtain ⟨m2, hm2⟩ := inv_exists
    (Nat.Coprime.pow (h - 19) 50 (by norm_num : Nat.Coprime 3 2)) (by norm_num : 1 < 2 ^ 50)
  have co : Nat.Coprime (3 ^ 5) (2 ^ 50) := Nat.Coprime.pow 5 50 (by norm_num)
  let c := Nat.chineseRemainder co (17 * m1) (491007206725627 * m2)
  have hclt : (c : ℕ) < 3 ^ 5 * 2 ^ 50 :=
    Nat.chineseRemainder_lt_mul co _ _ (by positivity) (by positivity)
  refine ⟨c.1 + 3 ^ 5 * 2 ^ 50, by positivity, ?_, ?_, ?_⟩
  · have : (3 : ℕ) ^ 5 * 2 ^ 50 * 2 ≤ 2 ^ 59 := by norm_num
    have hc' : c.1 < 3 ^ 5 * 2 ^ 50 := hclt
    omega
  · have hc : (c.1 + 3 ^ 5 * 2 ^ 50) % 3 ^ 5 = (17 * m1) % 3 ^ 5 := by
      rw [Nat.add_mul_mod_self_left]; exact c.2.1
    have h1 : 2 ^ h * (c.1 + 3 ^ 5 * 2 ^ 50) ≡ 2 ^ h * (17 * m1) [MOD 3 ^ 5] :=
      Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, h1,
      show 2 ^ h * (17 * m1) = 17 * (2 ^ h * m1) by ring, Nat.mul_mod, hm1]
    norm_num
  · have hc : (c.1 + 3 ^ 5 * 2 ^ 50) % 2 ^ 50 = (491007206725627 * m2) % 2 ^ 50 := by
      rw [show 3 ^ 5 * 2 ^ 50 = 2 ^ 50 * 3 ^ 5 by ring, Nat.add_mul_mod_self_left]
      exact c.2.2
    have h1 : 3 ^ (h - 19) * (c.1 + 3 ^ 5 * 2 ^ 50) ≡ 3 ^ (h - 19) * (491007206725627 * m2)
        [MOD 2 ^ 50] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [h1, show 3 ^ (h - 19) * (491007206725627 * m2) =
        491007206725627 * (3 ^ (h - 19) * m2) by ring, Nat.mul_mod, hm2, mul_one, Nat.mod_mod]
    norm_num

theorem pow_gap {n : ℕ} (hn : 101 ≤ n) : 2 ^ (n + 59) ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [show n + 1 + 59 = (n + 59) + 1 by omega, pow_succ 2 (n + 59), pow_succ 3 n]
    omega

/-- **StepOnS at a parent of every tower height `h ≥ 103`.** -/
theorem stepOnS21 (h : ℕ) (hh : 103 ≤ h) :
    ∃ k w, 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ TriplingMersenneSupport.S (10 + 144 * k) ∧
      OriginalWalletGraph.Callback (10 + 144 * k) := by
  obtain ⟨w, hw, hwlt, h243, h2⟩ := exists_w21_small h
  have h17 : 17 ≤ 2 ^ h * w := by
    have : 2 ^ 5 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_mul_of_pos_right (2 ^ h) hw
    omega
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  have hsz : Nat.size w ≤ 59 := Nat.size_le.mpr hwlt
  have small : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 2) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (pow_gap (n := h - 2) (by omega))
  have hS := in_S_small (by omega) hw hk small
  have hpos : 1 ≤ 3 ^ (h - 19) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr : (3 ^ (h - 19) * w - 1) % 2 ^ 50 = 491007206725626 := by
    rw [show (2 : ℕ) ^ 50 = 1125899906842624 by norm_num] at h2 ⊢
    omega
  exact ⟨_, w, hw, hk, hS, TowerCallback.callback21 (by omega) hw hk hr hS⟩

/-- **Infinitely many parents in `S` carry the literal StepOnS callback.** -/
theorem callback_infinite :
    Set.Infinite {k : ℕ | TriplingMersenneSupport.S (10 + 144 * k) ∧
      OriginalWalletGraph.Callback (10 + 144 * k)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro N
  obtain ⟨k, w, hw, hv, hS, hC⟩ := stepOnS21 (N + 103) (by omega)
  refine ⟨k, ⟨hS, hC⟩, ?_⟩
  have h1 : 2 ^ (N + 103) ≤ 2 ^ (N + 103) * w := Nat.le_mul_of_pos_right _ hw
  have h2 : 2 ^ (N + 8) ≤ 2 ^ (N + 103) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := UnequalClockSInfinite.lt_two_pow' N
  have h4 : 2 ^ (N + 8) = 256 * 2 ^ N := by rw [pow_add, mul_comm]; norm_num
  omega

end CollatzConjecture.TowerCallbackInS
