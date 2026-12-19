import Collatz.Community.Ledger.C2CoalescedNoReturn

/-!
# The shorter coalesced `C₂` cylinder `r801` (`J = 801`): coalescence, no return, one clock per start

Part `lean-7f04e3884e32` (notes `n-617aff72dd`, `n-31bab0aa31`). Extends
`Collatz.Community.Ledger.C2ArmCoalescence` and `Collatz.Community.Ledger.C2CoalescedNoReturn`
from the cylinder `r901 mod 2^901` to the shorter cylinder `r801 mod 2^801`.

Proved here (sorry-free, standard axioms):
* `check_r801`: `checkTrace r801 801 r801 (9 * r801 - 1) 0 0 1 1 1 = true` (kernel).
* `coalesce_801`: for every `B ≡ r801 (mod 2^801)`: `B % 4096 = 1370`, the arms `B` and `9B - 1`
  coalesce at clock 801 with `oc 801 B = oc 801 (9B - 1) + 2`, and the strict prefix floors hold
  for every `j ≤ 801`.
* `forwardCheck_false_801`: on live `B ≡ r801 (mod 2^801)` both forward checks are false.
* `no_return_801` (Theorem A): for every live `B ≡ r801 (mod 2^801)` and `1 ≤ d` with
  `d + 2 ≤ Nat.size (4B - 1)`: `T^[d] B % 4096 ≠ 1370` or `2B ≤ T^[d] B`.
* `one_clock_per_start_801` (Theorem B).
-/

namespace CollatzConjecture.C2CoalescedR801

open Function C2LowerArm C2ArmCoalescence C2CoalescedNoReturn
open TriplingOneFamilySparseRequests (drops)

/-- Explicit residue `r801 < 2^801` with `r801 ≡ 1370 (mod 4096)` coalescing `B` and `9B - 1`
at clock 801 (odd counts `a = 508`, `b = 506`). -/
def r801 : ℕ := 0xc31ed22c8cc2e14331d1c71450672957dab4fd5a337566991bffea2867e0af5ffae2a1a9d68f10110fa6217502b2be6740e2ce6b7033f5dfc0a73f21f70df279692689f8b7018416dc89dda072abf83e9610c7a456fcc13c1f4874cc364986d111cdf55a

theorem r801_lt : r801 < 2 ^ 801 := by decide +kernel

theorem r801_mod_4096 : r801 % 4096 = 1370 := by decide +kernel

theorem check_r801 : checkTrace r801 801 r801 (9 * r801 - 1) 0 0 1 1 1 = true := by
  decide +kernel

/-- Coalescence at clock 801 directly inside `B ≡ 1370 (mod 4096)`. -/
theorem coalesce_801 (B : ℕ) (hB : B % 2 ^ 801 = r801) :
    B % 4096 = 1370 ∧
    shortcutStep^[801] B = shortcutStep^[801] (9 * B - 1) ∧
    oc 801 B = oc 801 (9 * B - 1) + 2 ∧
    (∀ j ≤ 801, B < 196609 * shortcutStep^[j] B ∧ 4 * B - 1 < shortcutStep^[j] (9 * B - 1)) := by
  have hmod : B % 4096 = 1370 := by
    have hd : 4096 ∣ 2 ^ 801 :=
      ⟨2 ^ 789, by rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]⟩
    have := Nat.mod_mod_of_dvd B hd
    rw [hB, r801_mod_4096] at this
    exact this.symm
  exact ⟨hmod, coalesce_of_trace (by decide +kernel) check_r801 B hB⟩

/-- Row-0 liveness on the `r801` cylinder forces both forward checks to be false. -/
theorem forwardCheck_false_801 (B : ℕ) (hB : B % 2 ^ 801 = r801)
    (hlive : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false) :
    ResistantTwoBlockNative.forwardCheck B B = false ∧
    ResistantTwoBlockNative.forwardCheck B (9 * B - 1) = false :=
  forwardCheck_false_of_coalesced_live (by decide +kernel) check_r801 B hB
    (coalesce_801 B hB).1 hlive

/-- Soundness of `C2CoalescedNoReturn.checkFloor` (restated publicly). -/
theorem checkFloor_sound' :
    ∀ n d x a pow2 pow3,
      checkFloor n d x pow2 pow3 = true →
      pow2 = 2 ^ d →
      pow3 = 3 ^ a →
      ∀ k < n, 21 ≤ d + k → 2 * 2 ^ (d + k) ≤ 3 ^ (a + oc k x)
  | 0, _, _, _, _, _, _, _, _, k, hk, _ => by omega
  | n + 1, d, x, a, pow2, pow3, h, hp2, hp3, k, hk, h21 => by
    simp only [checkFloor, Bool.and_eq_true] at h
    rcases h with ⟨hok, hrec⟩
    have hp2' : 2 * pow2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
    have hp3' : (if x % 2 = 1 then 3 * pow3 else pow3) =
        3 ^ (if x % 2 = 1 then a + 1 else a) := by
      split_ifs <;> simp [hp3, pow_succ, Nat.mul_comm]
    cases k with
    | zero =>
      simp only [Nat.add_zero] at h21 ⊢
      rw [ite_eq_left h21, decide_eq_true_eq] at hok
      simpa [oc, hp2, hp3] using hok
    | succ k =>
      have hih := checkFloor_sound' n (d + 1) (shortcutStep x)
        (if x % 2 = 1 then a + 1 else a) (2 * pow2)
        (if x % 2 = 1 then 3 * pow3 else pow3) hrec hp2' hp3' k (by omega) (by omega)
      have ha : (if x % 2 = 1 then a + 1 else a) + oc k (shortcutStep x) =
          a + oc (k + 1) x := by
        simp only [oc]; split_ifs <;> omega
      rw [ha, show d + 1 + k = d + (k + 1) by omega] at hih
      exact hih

theorem checkFloor_r801 : checkFloor 801 0 r801 1 1 = true := by
  decide +kernel

/-- Kernel-checked odd-count floor on `r801`: `2^(d+1) ≤ 3^(oc d r801)` for `21 ≤ d ≤ 800`. -/
theorem oc_floor_r801 (d : ℕ) (hlo : 21 ≤ d) (hhi : d ≤ 800) :
    2 * 2 ^ d ≤ 3 ^ oc d r801 := by
  have h := checkFloor_sound' 801 0 r801 0 1 1 checkFloor_r801 rfl rfl d (by omega) (by omega)
  simpa using h

theorem r801_mod_2_32 : r801 % 2 ^ 32 = r32 := by decide +kernel

theorem mod_4096_of_mod_2_32' {B d : ℕ} (h32 : B % 2 ^ 32 = r32) (hd : d ≤ 20) :
    shortcutStep^[d] B % 4096 = shortcutStep^[d] r32 % 4096 := by
  set m := B / 2 ^ 32
  have hdiv : B = r32 + 2 ^ 32 * m := by
    have := Nat.mod_add_div B (2 ^ 32)
    rw [h32] at this
    exact this.symm
  have hpow : (2 : ℕ) ^ 32 = 2 ^ d * 2 ^ (32 - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hsplit : B = r32 + 2 ^ d * (2 ^ (32 - d) * m) := by
    rw [hdiv, hpow]; ring
  rw [hsplit, affine]
  have hdvd : 4096 ∣ 2 ^ (32 - d) := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hmul : 3 ^ oc d r32 * (2 ^ (32 - d) * m) =
      4096 * (3 ^ oc d r32 * c * m) := by
    rw [hc]; ring
  rw [hmul, Nat.add_mul_mod_self_left]

theorem oc_eq_of_mod801 {B d : ℕ} (hB : B % 2 ^ 801 = r801) (hd : d ≤ 800) :
    oc d B = oc d r801 := by
  set m := B / 2 ^ 801
  have hdiv : B = r801 + 2 ^ 801 * m := by
    have := Nat.mod_add_div B (2 ^ 801)
    rw [hB] at this
    exact this.symm
  have hpow : (2 : ℕ) ^ 801 = 2 ^ d * 2 ^ (801 - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hsplit : B = r801 + 2 ^ d * (2 ^ (801 - d) * m) := by
    rw [hdiv, hpow]; ring
  rw [hsplit, oc_shift]

theorem mod_2_32_of_mod801 {B : ℕ} (hB : B % 2 ^ 801 = r801) :
    B % 2 ^ 32 = r32 := by
  have hd : 2 ^ 32 ∣ 2 ^ 801 := pow_dvd_pow 2 (by decide)
  have h := Nat.mod_mod_of_dvd B hd
  rw [hB, r801_mod_2_32] at h
  exact h.symm

/-- **Theorem A (no return below `2B`) on the `r801` coalesced cylinder:**
for every `B ≡ r801 (mod 2^801)` with live row-0 source `4B - 1`, and every `1 ≤ d`
with `d + 2 ≤ Nat.size (4B - 1)`, either `shortcutStep^[d] B % 4096 ≠ 1370` or
`2 * B ≤ shortcutStep^[d] B`. -/
theorem no_return_801 (B : ℕ) (hB : B % 2 ^ 801 = r801)
    (hlive : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false)
    (d : ℕ) (h1 : 1 ≤ d) (hd : d + 2 ≤ Nat.size (4 * B - 1)) :
    shortcutStep^[d] B % 4096 ≠ 1370 ∨ 2 * B ≤ shortcutStep^[d] B := by
  have hmod : B % 4096 = 1370 := (coalesce_801 B hB).1
  have hB1 : 1 ≤ B := by omega
  by_cases h801 : 801 ≤ d
  · right
    have hfl := return_floor (by decide +kernel) check_r801 B hB hmod hlive d h801 hd
    omega
  · by_cases h21 : 21 ≤ d
    · right
      have hd800 : d ≤ 800 := by omega
      have hoc : oc d B = oc d r801 := oc_eq_of_mod801 hB hd800
      have hfl : 2 * 2 ^ d ≤ 3 ^ oc d B := by rw [hoc]; exact oc_floor_r801 d h21 hd800
      have haff := two_pow_mul_iter_ge d B
      have hmul : 2 ^ d * (2 * B) ≤ 2 ^ d * shortcutStep^[d] B := by
        calc 2 ^ d * (2 * B)
            = (2 * 2 ^ d) * B := by ring
          _ ≤ 3 ^ oc d B * B := Nat.mul_le_mul_right B hfl
          _ ≤ 2 ^ d * shortcutStep^[d] B := haff
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    · left
      have hd20 : d ≤ 20 := by omega
      rw [mod_4096_of_mod_2_32' (mod_2_32_of_mod801 hB) hd20]
      exact r32_no_1370 d h1 hd20

private theorem log2_le_succ_of_lt_two_mul' {B B' : ℕ} (hB : 0 < B) (hB' : 0 < B')
    (hlt : B' < 2 * B) : B'.log2 ≤ B.log2 + 1 := by
  have h1 : B < 2 ^ (B.log2 + 1) := (Nat.log2_lt hB.ne').mp (Nat.lt_succ_self _)
  have h2 : B' < 2 ^ (B.log2 + 2) := by
    rw [show B.log2 + 2 = (B.log2 + 1) + 1 by omega, pow_succ]
    omega
  have h3 : B'.log2 < B.log2 + 2 := (Nat.log2_lt hB'.ne').mpr h2
  omega

/-- **Theorem B (one clock per start) on `r801`:** no positive start `y` can reach a live
`B = T^[j] y ≡ r801 (mod 2^801)` with `196609 * y ≤ B` and also hit a later
`B' = T^[j'] y ≡ 1370 (mod 4096)` (`j < j'`) with `B' < 2 * 196609 * y` and
`j' ≤ B'.log2 + 1`. -/
theorem one_clock_per_start_801 (y j j' : ℕ) (hy : 0 < y) (hjj : j < j')
    (hB : shortcutStep^[j] y % 2 ^ 801 = r801)
    (hlive : drops (4 * shortcutStep^[j] y - 1) (Nat.size (4 * shortcutStep^[j] y - 1))
      (4 * shortcutStep^[j] y - 1) = false)
    (hpay : 196609 * y ≤ shortcutStep^[j] y)
    (hmod' : shortcutStep^[j'] y % 4096 = 1370)
    (hwin : shortcutStep^[j'] y < 2 * 196609 * y)
    (hclock : j' ≤ (shortcutStep^[j'] y).log2 + 1) : False := by
  set B := shortcutStep^[j] y with hBdef
  set B' := shortcutStep^[j'] y with hB'def
  have hmod : B % 4096 = 1370 := (coalesce_801 B hB).1
  have hBpos : 0 < B := by omega
  have hB'pos : 0 < B' := by omega
  have hlt : B' < 2 * B := by omega
  have hlog : B'.log2 ≤ B.log2 + 1 := log2_le_succ_of_lt_two_mul' hBpos hB'pos hlt
  have hsz : B.log2 + 3 ≤ Nat.size (4 * B - 1) := size_four_mul_sub_one_ge B hmod
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hBdef, hj0, Function.iterate_zero_apply] at hpay
    omega
  have hd1 : 1 ≤ j' - j := by omega
  have hdle : (j' - j) + 2 ≤ Nat.size (4 * B - 1) := by omega
  have hstep : shortcutStep^[j' - j] B = B' := by
    rw [hBdef, hB'def, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hjj)]
  have hnr := no_return_801 B hB hlive (j' - j) hd1 hdle
  rw [hstep] at hnr
  rcases hnr with hne | hge
  · exact hne hmod'
  · omega

#print axioms coalesce_801
#print axioms forwardCheck_false_801
#print axioms no_return_801
#print axioms one_clock_per_start_801

end CollatzConjecture.C2CoalescedR801
