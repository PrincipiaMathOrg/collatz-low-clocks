import Mathlib

/- [lean-b] lean-5805bfcf0f75 stage3 abstract core.
   Coin-path height bound (step drops h by at most one), merge
   congruence / realizability arithmetic, pruning interval
   monotonicity. Coin-path, word and clock definitions are caller
   hypotheses: clock table and StepOnS pricing NOT established. -/

namespace PruningTransferStage3

/-- Coin-path height bound: if a path of length r ends at height 0
    and each step drops the height by at most one
    (h_i <= h_{i+1} + 1), then the starting height is at most r. -/
theorem coin_path_h_le_r : ∀ (r : ℕ) (s : ℕ → ℕ),
    (∀ i, i < r → s i ≤ s (i + 1) + 1) → s r = 0 → s 0 ≤ r := by
  intro r
  induction r with
  | zero => intro s _ hend; rw [hend]
  | succ n ih =>
    intro s hstep hend
    have h1 : s 1 ≤ n := by
      have := ih (fun i => s (i + 1))
        (fun i hi => hstep (i + 1) (by omega)) (by simpa using hend)
      simpa using this
    have h0 : s 0 ≤ s 1 + 1 := hstep 0 (by omega)
    omega

/-- Merge congruence cancels the common affine term:
    3^k x + C_b and 3^k x + C_a agree mod 2^L iff C_b, C_a do. -/
theorem merge_congr_iff (L k : ℕ) (x Ca Cb : ℤ) :
    (3 : ℤ) ^ k * x + Cb ≡ 3 ^ k * x + Ca [ZMOD 2 ^ L] ↔
      Cb ≡ Ca [ZMOD 2 ^ L] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> intro h
  · have : (3 : ℤ) ^ k * x + Ca - ((3 : ℤ) ^ k * x + Cb) = Ca - Cb := by ring
    rwa [this] at h
  · have : (3 : ℤ) ^ k * x + Ca - ((3 : ℤ) ^ k * x + Cb) = Ca - Cb := by ring
    rwa [this]

/-- Realizability: a merge class for a (3^k x + C_a = 0 mod 2^L)
    transfers to b when C_b agrees with C_a mod 2^L. -/
theorem merge_transfer (L k : ℕ) (x Ca Cb : ℤ)
    (ha : (3 : ℤ) ^ k * x + Ca ≡ 0 [ZMOD 2 ^ L])
    (hC : Cb ≡ Ca [ZMOD 2 ^ L]) :
    (3 : ℤ) ^ k * x + Cb ≡ 0 [ZMOD 2 ^ L] := by
  have h := (merge_congr_iff L k x Ca Cb).mpr hC
  exact h.trans ha

/-- With C_b - C_a = 3^oa (3^d - 1), the merge congruence
    C_b = C_a (mod 2^L) is exactly 2^L dividing 3^oa (3^d - 1). -/
theorem merge_dvd_iff (L oa d : ℕ) (Ca Cb : ℤ)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    Cb ≡ Ca [ZMOD 2 ^ L] ↔ (2 : ℤ) ^ L ∣ 3 ^ oa * (3 ^ d - 1) := by
  rw [Int.modEq_iff_dvd]
  constructor <;> intro h
  · have : Ca - Cb = -(3 ^ oa * (3 ^ d - 1)) := by linarith
    rw [this] at h
    exact dvd_neg.mp h
  · have : Ca - Cb = -(3 ^ oa * (3 ^ d - 1)) := by linarith
    rw [this]
    exact dvd_neg.mpr h

/-- Pruning upper endpoint 3^h 2^(r-h) is monotone in h (h < r):
    raising h by one multiplies it by 3/2. -/
theorem pruning_upper_mono (h r : ℕ) (hhr : h < r) :
    (3 : ℤ) ^ h * 2 ^ (r - h) ≤ 3 ^ (h + 1) * 2 ^ (r - (h + 1)) := by
  have hm : r - h = (r - (h + 1)) + 1 := by omega
  have hpos : (0 : ℤ) < 3 ^ h * 2 ^ (r - (h + 1)) := by positivity
  have e1 : (3 : ℤ) ^ h * 2 ^ (r - h)
      = 2 * (3 ^ h * 2 ^ (r - (h + 1))) := by
    rw [hm, pow_succ]; ring
  have e2 : (3 : ℤ) ^ (h + 1) * 2 ^ (r - (h + 1))
      = 3 * (3 ^ h * 2 ^ (r - (h + 1))) := by
    rw [pow_succ]; ring
  rw [e1, e2]; linarith

/-- Pruning interval width: upper minus lower endpoint. -/
theorem pruning_width (h r : ℕ) :
    (3 : ℤ) ^ h * 2 ^ (r - h) - (-(2 : ℤ) ^ r)
      = 3 ^ h * 2 ^ (r - h) + 2 ^ r := by ring

/-- Endpoint comparison at h = r: upper endpoint is 3^r. -/
theorem pruning_upper_at_r (r : ℕ) :
    (3 : ℤ) ^ r * 2 ^ (r - r) = 3 ^ r := by simp

end PruningTransferStage3
