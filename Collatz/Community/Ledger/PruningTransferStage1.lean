import Mathlib

/- [lean-b] lean-5805bfcf0f75 stage1 abstract core.
   oa=0 impossibility inequality, C-difference factorization,
   position-1 transfer d-arithmetic, pruning-bound packaging.
   Coin-path / word / Lmin definitions are caller hypotheses:
   this file does NOT establish the clock table or StepOnS pricing. -/

namespace PruningTransferStage1

/-- Core inequality behind oa=0 impossibility for d >= 2:
    2*3^d - 2^(d+1) > 3^d - 1, i.e. 3^d + 1 > 2^(d+1). -/
theorem oa_zero_core (d : ℕ) (hd : 2 ≤ d) :
    3 ^ d - 1 < 2 * 3 ^ d - 2 ^ (d + 1) := by
  have h : 2 ^ (d + 1) < 3 ^ d + 1 := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h3 : (0:ℕ) < 3 ^ n := pow_pos (by norm_num) n
      calc 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
        _ < 2 * (3 ^ n + 1) := by omega
        _ ≤ 3 ^ (n + 1) + 1 := by
            have : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
            omega
  have hpos : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
  omega

/-- oa=0 impossibility packaging: if C_b >= 2*3^d - 2^(d+1) (caller
    word bound) and a merge would require C_b = 3^d - 1, contradiction. -/
theorem oa_zero_impossible (d Cb : ℕ) (hd : 2 ≤ d)
    (hCb : 2 * 3 ^ d - 2 ^ (d + 1) ≤ Cb) (hmerge : Cb = 3 ^ d - 1) : False := by
  have := oa_zero_core d hd
  omega

/-- C-difference factorization: 3^(oa+d) - 3^oa = 3^oa * (3^d - 1) over ℤ. -/
theorem c_diff_factor (oa d : ℕ) :
    (3 : ℤ) ^ (oa + d) - 3 ^ oa = 3 ^ oa * (3 ^ d - 1) := by
  rw [pow_add]; ring

/-- Realizability arithmetic direction: ob = oa + d gives the
    exponent gap form used in C_b - C_a = 3^oa (3^d - 1). -/
theorem c_diff_of_ob (oa ob d : ℕ) (h : ob = oa + d) :
    (3 : ℤ) ^ ob - 3 ^ oa = 3 ^ oa * (3 ^ d - 1) := by
  rw [h]; exact c_diff_factor oa d

/-- Position-1 transfer in b: toggling changes ob by one, so d moves
    d <-> d+1 (insert) with oa fixed. -/
theorem transfer_b_insert (oa ob d : ℕ) (h : ob = oa + d) :
    ob + 1 = oa + (d + 1) := by omega

theorem transfer_b_remove (oa ob d : ℕ) (h : ob = oa + (d + 1)) :
    ob - 1 = oa + d := by omega

/-- Position-1 transfer in a: removing an odd from a (oa -> oa-1)
    moves d -> d+1; inserting (oa -> oa+1) moves d -> d-1 (d >= 1). -/
theorem transfer_a_remove (oa ob d : ℕ) (h : ob = oa + d) (hoa : 1 ≤ oa) :
    ob = (oa - 1) + (d + 1) := by omega

theorem transfer_a_insert (oa ob d : ℕ) (h : ob = oa + d) (hd : 1 ≤ d) :
    ob = (oa + 1) + (d - 1) := by omega

/-- Lmin pairing packaging: if every clock value for 2k is also a
    clock value for 2k+1 (caller transfer), then infima compare.
    Stated for a predicate-valued clock set over ℕ via existence of
    a common value bounding the odd side. -/
theorem lmin_pairing_of_transfer (Clock : ℕ → ℕ → Prop) (Lmin : ℕ → ℕ) (k : ℕ)
    (hmin_le : ∀ d L, Clock d L → Lmin d ≤ L)
    (hclock_even : Clock (2 * k) (Lmin (2 * k)))
    (htransfer : ∀ L, Clock (2 * k) L → Clock (2 * k + 1) L) :
    Lmin (2 * k + 1) ≤ Lmin (2 * k) :=
  hmin_le _ _ (htransfer _ hclock_even)

/-- Pruning-bound packaging: the two bounds -2^r < b and
    b < 3^h * 2^(r-h) (caller coin-path conclusion) confine b to an
    interval of the stated endpoints; h <= r makes r-h genuine. -/
theorem pruning_interval (h r : ℕ) (b : ℤ) (hhr : h ≤ r)
    (hlo : -(2 : ℤ) ^ r < b) (hhi : b < 3 ^ h * 2 ^ (r - h)) :
    -(2 : ℤ) ^ r < b ∧ b < 3 ^ h * 2 ^ (r - h) ∧ h ≤ r :=
  ⟨hlo, hhi, hhr⟩

/-- Width positivity of the pruning interval endpoints. -/
theorem pruning_width_pos (h r : ℕ) :
    (0 : ℤ) < 3 ^ h * 2 ^ (r - h) + 2 ^ r := by positivity

end PruningTransferStage1
