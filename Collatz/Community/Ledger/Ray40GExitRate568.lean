import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

/-!
# G-exit extension to every even depth `2k ≥ 6926` at rate 568

Part `lean-dd0c53ccdb80`, from notes `n-5b0ec45f6b` and `n-0efa349a5f`.

The fixed-helper G exit was previously formalized at exact depth
`8480 = 2 * 4240` with room `exit n ≤ 3^4240 * w`.  At rate `568`
the room inequality `568 * exit n ≤ 1466816513 + 2^31 * n` and the
threshold `9 * K * 2^1119 * 3^k ≤ 32 * 568 * 4^k` (sharp at
`k = 3463`, reversing at `3462`) give the same conclusion
`Supports old (c v) (c v)`, hence `NewPurchase (buyer v)`, for every
`k ≥ 3463`, i.e. every exact even depth `2k ≥ 6926`, on the named
phase `(3^k * w) % 2^31 = 1466816513`, `terminal v = 1 + 4^k * w`.
-/

namespace CollatzConjecture.Ray40GExitRate568

open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open Ray40OddAbsoluteBudget (c prepaid_fixed)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open private wallet_chart open_fee support_bridge cofinal_chart
  from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_iter from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 30000

def exit (n : ℕ) : ℕ := 2581300 + 3779136 * n

theorem row224 (n : ℕ) : exit n % 576 = 244 := by
  unfold exit
  rw [show 2581300 + 3779136 * n = 244 + 576 * (4481 + 6561 * n) by ring]
  omega

theorem direct_tail (n : ℕ) :
    shortcutStep^[25] (1466816514 + 2147483648 * n) = exit n ∧
    shortcutStep^[25] (4400449541 + 6442450944 * n) = 9 * exit n - 1 := by
  constructor
  · have addr : 1466816514 + 2147483648 * n
        = 1466816514 + 2 ^ 25 * (64 * n) := by ring
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[25] 1466816514 = 2581300 by decide +kernel,
      show shortcutSlope 25 1466816514 = 59049 by decide +kernel]
    unfold exit
    ring
  · have addr : 4400449541 + 6442450944 * n
        = 4400449541 + 2 ^ 25 * (192 * n) := by ring
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[25] 4400449541 = 23231699 by decide +kernel,
      show shortcutSlope 25 4400449541 = 177147 by decide +kernel]
    have value : 9 * exit n = (23231699 + 177147 * (192 * n)) + 1 := by
      unfold exit; ring
    rw [value, Nat.add_sub_cancel]

private theorem unit_data (n : ℕ) : 0 < exit n ∧ exit n % 9 = 1 := by
  have row := row224 n
  unfold exit at *
  omega

/-- Scaled fits-of-scale: room at rate `s` and cost with the same
factor `s` still give the strict wallet bound. -/
private theorem fits_of_scale_scaled {w p4 p3 d wallet rate s : ℕ}
    (hs : 0 < s) (room : s * d ≤ p3 * w)
    (cost : 9 * rate * p3 ≤ 32 * s * p4)
    (chart : 9 * wallet = 27 + 32 * (p4 * w)) : rate * d < wallet := by
  have lift : (9 * s) * (rate * d) < (9 * s) * wallet := calc
    (9 * s) * (rate * d) = (9 * rate) * (s * d) := by ring
    _ ≤ (9 * rate) * (p3 * w) := Nat.mul_le_mul_left _ room
    _ = (9 * rate * p3) * w := by ring
    _ ≤ (32 * s * p4) * w := Nat.mul_le_mul_right _ cost
    _ = s * (32 * (p4 * w)) := by ring
    _ < s * (27 + 32 * (p4 * w)) :=
        (Nat.mul_lt_mul_left hs).mpr (Nat.lt_add_of_pos_left (by decide))
    _ = (9 * s) * wallet := by rw [← chart]; ring
  exact Nat.lt_of_mul_lt_mul_left lift

/-- Sharp threshold at `k = 3463` (depth `6926`), rate `568`. -/
theorem threshold_base :
    9 * (K * 2 ^ 1119) * 3 ^ 3463 ≤ 32 * 568 * 4 ^ 3463 := by
  decide +kernel

/-- The threshold reverses strictly at `k = 3462`: `3463` is sharp. -/
theorem threshold_reverse :
    32 * 568 * 4 ^ 3462 < 9 * (K * 2 ^ 1119) * 3 ^ 3462 := by
  decide +kernel

/-- Persistence to every `k ≥ 3463`: the left side gains a factor
`3` per increment, the right side a factor `4`. -/
theorem threshold_all {k : ℕ} (hk : 3463 ≤ k) :
    9 * (K * 2 ^ 1119) * 3 ^ k ≤ 32 * 568 * 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact threshold_base
  | succ k _ ih =>
    have e1 : 9 * (K * 2 ^ 1119) * 3 ^ (k + 1)
        = 3 * (9 * (K * 2 ^ 1119) * 3 ^ k) := by
      rw [pow_succ]; ring
    have e2 : 32 * 568 * 4 ^ (k + 1) = 4 * (32 * 568 * 4 ^ k) := by
      rw [pow_succ]; ring
    have hpos : 0 < 32 * 568 * 4 ^ k := by positivity
    omega

/-- Rate-568 room on the named phase progression.  Rate `569`
fails on both affine coefficients. -/
theorem room568 (n : ℕ) :
    568 * exit n ≤ 1466816513 + 2147483648 * n := by
  unfold exit
  omega

theorem room569_fails :
    1466816513 < 569 * 2581300 ∧ 2147483648 < 569 * 3779136 := by
  decide

private theorem roof_fits {k v w d : ℕ} (hk : 3463 ≤ k)
    (addr : terminal v = 1 + 4 ^ k * w) (room : 568 * d ≤ 3 ^ k * w) :
    K * 2 ^ 1119 * d < c v :=
  fits_of_scale_scaled (by decide) room (threshold_all hk)
    (wallet_chart addr)

private theorem tail_support {W : ℕ → ℕ} {clock buyer d x y budget : ℕ}
    (low : shortcutStep^[clock] buyer = x)
    (high : shortcutStep^[clock] (9 * buyer - 1) = y)
    (first : shortcutStep^[25] x = d)
    (second : shortcutStep^[25] y = 9 * d - 1)
    (pos : 0 < d) (unit : d % 9 = 1) (fee : W d < budget) :
    Supports W buyer budget := by
  intro P inv below
  have lowPrefix : P buyer ↔ P x := by
    simpa only [low] using labels_of_iter inv buyer clock
  have highPrefix : P (9 * buyer - 1) ↔ P y := by
    simpa only [high] using labels_of_iter inv (9 * buyer - 1) clock
  have lowTail : P x ↔ P d := by
    simpa only [first] using labels_of_iter inv x 25
  have highTail : P y ↔ P (9 * d - 1) := by
    simpa only [second] using labels_of_iter inv y 25
  exact (lowPrefix.trans lowTail).trans
    ((below d pos unit fee).trans (highPrefix.trans highTail).symm)

private theorem shift_start (k w n : ℕ)
    (h : 3 ^ k * w = 1466816513 + 2147483648 * n) :
    1 + 3 ^ k * w = 1466816514 + 2147483648 * n ∧
    2 + 3 ^ (k + 1) * w = 4400449541 + 6442450944 * n := by
  constructor
  · rw [h]; ring
  · rw [pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc, h]; ring

/-- The G exit at every `k ≥ 3463`: the single old-priced exit
comparison supplies support at the fixed odd helper's absolute
wallet on the whole named phase progression. -/
theorem paid_G_exit {k v w : ℕ} (hk : 3463 ≤ k)
    (addr : terminal v = 1 + 4 ^ k * w)
    (phase : (3 ^ k * w) % 2147483648 = 1466816513) :
    Supports old (c v) (c v) := by
  let n := (3 ^ k * w) / 2147483648
  have chart := Nat.mod_add_div (3 ^ k * w) 2147483648
  rw [phase] at chart
  have address : 3 ^ k * w = 1466816513 + 2147483648 * n := chart.symm
  obtain ⟨lowStart, highStart⟩ := shift_start k w n address
  obtain ⟨prefixLo, prefixHi⟩ :=
    Ray40IntervalGeometry.deep_endpoints (by omega : 0 < k) addr
  have low := prefixLo.trans lowStart
  have high := prefixHi.trans highStart
  have small : 568 * exit n ≤ 3 ^ k * w :=
    (room568 n).trans_eq address.symm
  have roof := roof_fits hk addr small
  have fee : old (exit n) < c v := (open_fee (row224 n)).trans_lt roof
  obtain ⟨pos, unit⟩ := unit_data n
  have tails := direct_tail n
  exact (support_bridge v (c v)).mp
    (tail_support low high tails.1 tails.2 pos unit fee)

/-- `NewPurchase` at the fixed helper for every such buyer. -/
theorem newPurchase_of_paid {k v w : ℕ} (hk : 3463 ≤ k)
    (addr : terminal v = 1 + 4 ^ k * w)
    (phase : (3 ^ k * w) % 2147483648 = 1466816513) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  (prepaid_fixed (paid_G_exit hk addr phase)).2.2

/-- Generic CRT seed: an odd `w` simultaneously on the terminal
chart residue mod `3^22` and the named phase mod `2^31`, large
enough for `cofinal_chart`. -/
private theorem crt_w0 (k : ℕ) : ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧
    (4 ^ k * w) % 3 ^ 22 = 8938342107 ∧
    (3 ^ k * w) % 2 ^ 31 = 1466816513 ∧
    8938342108 ≤ 1 + 4 ^ k * w := by
  have hcop1 : Nat.Coprime (4 ^ k) (3 ^ 22) :=
    Nat.Coprime.pow k 22 (by decide : Nat.Coprime 4 3)
  have hcop2 : Nat.Coprime (3 ^ k) (2 ^ 31) :=
    Nat.Coprime.pow k 31 (by decide : Nat.Coprime 3 2)
  have hcop : Nat.Coprime (3 ^ 22) (2 ^ 31) :=
    Nat.Coprime.pow 22 31 (by decide : Nat.Coprime 3 2)
  obtain ⟨x, hx0, hx1⟩ := Nat.chineseRemainder hcop1 0 1
  obtain ⟨u, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx0
  have hu' : 4 ^ k * u ≡ 1 [MOD 3 ^ 22] := hx1
  obtain ⟨y, hy0, hy1⟩ := Nat.chineseRemainder hcop2 0 1
  obtain ⟨v, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hy0
  have hv' : 3 ^ k * v ≡ 1 [MOD 2 ^ 31] := hy1
  obtain ⟨w0, hw0a, hw0b⟩ :=
    Nat.chineseRemainder hcop (8938342107 * u) (1466816513 * v)
  have hA0 : 4 ^ k * w0 ≡ 8938342107 [MOD 3 ^ 22] := by
    calc 4 ^ k * w0 ≡ 4 ^ k * (8938342107 * u) [MOD 3 ^ 22] :=
          hw0a.mul_left _
      _ = 8938342107 * (4 ^ k * u) := by ring
      _ ≡ 8938342107 * 1 [MOD 3 ^ 22] := hu'.mul_left _
      _ = 8938342107 := mul_one _
  have hB0 : 3 ^ k * w0 ≡ 1466816513 [MOD 2 ^ 31] := by
    calc 3 ^ k * w0 ≡ 3 ^ k * (1466816513 * v) [MOD 2 ^ 31] :=
          hw0b.mul_left _
      _ = 1466816513 * (3 ^ k * v) := by ring
      _ ≡ 1466816513 * 1 [MOD 2 ^ 31] := hv'.mul_left _
      _ = 1466816513 := mul_one _
  have hstepA : w0 + 2 ^ 31 * 3 ^ 22 ≡ w0 [MOD 3 ^ 22] := by
    have h0 : (2 ^ 31 * 3 ^ 22) ≡ 0 [MOD 3 ^ 22] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ 31, by ring⟩
    simpa using (Nat.ModEq.refl w0).add h0
  have hstepB : w0 + 2 ^ 31 * 3 ^ 22 ≡ w0 [MOD 2 ^ 31] := by
    have h0 : (2 ^ 31 * 3 ^ 22) ≡ 0 [MOD 2 ^ 31] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨3 ^ 22, rfl⟩
    simpa using (Nat.ModEq.refl w0).add h0
  have hA : 4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) ≡ 8938342107 [MOD 3 ^ 22] :=
    (hstepA.mul_left _).trans hA0
  have hB : 3 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) ≡ 1466816513 [MOD 2 ^ 31] :=
    (hstepB.mul_left _).trans hB0
  have hAmod : (4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22)) % 3 ^ 22
      = 8938342107 := by
    have h : (4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22)) % 3 ^ 22
        = 8938342107 % 3 ^ 22 := hA
    rwa [Nat.mod_eq_of_lt (by norm_num : 8938342107 < 3 ^ 22)] at h
  have hBmod : (3 ^ k * (w0 + 2 ^ 31 * 3 ^ 22)) % 2 ^ 31
      = 1466816513 := by
    have h : (3 ^ k * (w0 + 2 ^ 31 * 3 ^ 22)) % 2 ^ 31
        = 1466816513 % 2 ^ 31 := hB
    rwa [Nat.mod_eq_of_lt (by norm_num : 1466816513 < 2 ^ 31)] at h
  have hodd : (w0 + 2 ^ 31 * 3 ^ 22) % 2 = 1 := by
    have h2 : 3 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) ≡ 1466816513 [MOD 2] :=
      hB.of_dvd (⟨2 ^ 30, by ring⟩ : (2 : ℕ) ∣ 2 ^ 31)
    have h2' : (3 ^ k * (w0 + 2 ^ 31 * 3 ^ 22)) % 2
        = 1466816513 % 2 := h2
    rw [show 1466816513 % 2 = 1 from rfl] at h2'
    have h3k : (3 ^ k) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, h3k, one_mul, Nat.mod_mod] at h2'
    exact h2'
  have hbound : 8938342108 ≤ 1 + 4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) := by
    have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    calc 8938342108 ≤ 2 ^ 31 * 3 ^ 22 := by norm_num
      _ ≤ w0 + 2 ^ 31 * 3 ^ 22 := Nat.le_add_left _ _
      _ = 1 * (w0 + 2 ^ 31 * 3 ^ 22) := (one_mul _).symm
      _ ≤ 4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) := Nat.mul_le_mul h4k le_rfl
      _ ≤ 1 + 4 ^ k * (w0 + 2 ^ 31 * 3 ^ 22) := Nat.le_add_left _ _
  exact ⟨w0 + 2 ^ 31 * 3 ^ 22, by positivity, hodd, hAmod, hBmod, hbound⟩

/-- Cofinal buyers at every exact even depth `2k ≥ 6926`: for each
`k ≥ 3463` and bound `N` there are arbitrarily large buyers on the
named phase with `Supports old (c v) (c v)` and `NewPurchase`. -/
theorem cofinal_G_exit {k : ℕ} (hk : 3463 ≤ k) (N : ℕ) :
    ∃ v w : ℕ, N ≤ v ∧ 0 < w ∧ terminal v = 1 + 4 ^ k * w ∧
      w % 2 = 1 ∧ (3 ^ k * w) % 2147483648 = 1466816513 ∧
      Supports old (c v) (c v) ∧
      Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨w0, w0pos, w0odd, hw0a, hw0b, w0large⟩ := crt_w0 k
  have fits : (1 + 4 ^ k * w0 - 8938342108) % 31381059609 = 0 := by
    have h := Nat.mod_add_div (4 ^ k * w0) (3 ^ 22)
    rw [hw0a] at h
    have e : 1 + 4 ^ k * w0 - 8938342108
        = 31381059609 * ((4 ^ k * w0) / 3 ^ 22) := by
      have h22 : (31381059609 : ℕ) = 3 ^ 22 := by norm_num
      omega
    rw [e, Nat.mul_mod_right]
  have base : (3 ^ k * w0) % 2147483648 = 1466816513 := by
    have h31 : (2147483648 : ℕ) = 2 ^ 31 := by norm_num
    rw [h31]
    exact hw0b
  have flat : (3 ^ k * (2147483648 * 31381059609)) % 2147483648 = 0 := by
    rw [show 3 ^ k * (2147483648 * 31381059609)
        = 2147483648 * (3 ^ k * 31381059609) by ring,
      Nat.mul_mod_right]
  obtain ⟨v, w, large, wp, addr, odd, phase⟩ :=
    cofinal_chart (4 ^ k) (3 ^ k) N 2147483648 w0 2147483648 1466816513
      (by positivity) (by decide) w0pos w0odd (by decide) w0large fits
      base flat
  exact ⟨v, w, large, wp, addr, odd, phase, paid_G_exit hk addr phase,
    newPurchase_of_paid hk addr phase⟩

#print axioms cofinal_G_exit

#print axioms threshold_base
#print axioms threshold_reverse
#print axioms threshold_all
#print axioms room568
#print axioms paid_G_exit
#print axioms newPurchase_of_paid

end CollatzConjecture.Ray40GExitRate568
