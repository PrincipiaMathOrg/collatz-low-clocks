import Collatz.Community.Ledger.LeastWordTransportCore

/- Uniform shifted-block rational saving at the physical Gap cutoff
   (lean-057bb53570ac), staged core. Exponent composition only:
   B w = 16126576134864274 + 16231265527136256 * w with slope
   2^38 * 3^10, and the trivial count bound C <= 2^j already gives
   C^24600 <= 2^(2008*24600 + 23369*j) for j <= 40127, since
   24600*j <= 2008*24600 + 23369*j iff 1231*j <= 2008*24600.
   NOT established here: the F_L definition or Live => F, odd slopes
   at 38, y <= b/16, Row314GapSidePersistent.physical, the three
   integer inequalities with c = 341801/200000 in situ, the large-j
   terminal bound, or the Source.gap identification. Collatz is
   not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.GapCutoffCore

/-- The shifted-block buyer form. -/
def B (w : ℕ) : ℕ := 16126576134864274 + 16231265527136256 * w

theorem slope_factor : 16231265527136256 = 2 ^ 38 * 3 ^ 10 := by norm_num

theorem B_succ (w : ℕ) : B (w + 1) = B w + 2 ^ 38 * 3 ^ 10 := by
  unfold B; rw [slope_factor]; ring

theorem B_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) : B w₁ ≤ B w₂ := by
  unfold B; omega

/-- Exponent arithmetic: the trivial range. -/
theorem exponent_range {j : ℕ} (hj : j ≤ 40127) :
    24600 * j ≤ 2008 * 24600 + 23369 * j := by omega

theorem exponent_range_iff {j : ℕ} :
    24600 * j ≤ 2008 * 24600 + 23369 * j ↔ 1231 * j ≤ 2008 * 24600 := by
  omega

/-- Trivial count bound composition: `C <= 2^j` and `j <= 40127`
    give the target bound `C^24600 <= 2^(2008*24600 + 23369*j)`. -/
theorem count_bound_small_j {C j : ℕ} (hC : C ≤ 2 ^ j) (hj : j ≤ 40127) :
    C ^ 24600 ≤ 2 ^ (2008 * 24600 + 23369 * j) := by
  calc C ^ 24600 ≤ (2 ^ j) ^ 24600 := Nat.pow_le_pow_left hC 24600
    _ = 2 ^ (24600 * j) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (2008 * 24600 + 23369 * j) :=
        Nat.pow_le_pow_right (by norm_num) (exponent_range hj)

/-- General composition: any count bound `C <= 2^k` with
    `24600 * k <= 2008 * 24600 + 23369 * j` gives the target bound.
    This is the interface the large-j argument must feed. -/
theorem count_bound_of_exponent {C j k : ℕ} (hC : C ≤ 2 ^ k)
    (hk : 24600 * k ≤ 2008 * 24600 + 23369 * j) :
    C ^ 24600 ≤ 2 ^ (2008 * 24600 + 23369 * j) := by
  calc C ^ 24600 ≤ (2 ^ k) ^ 24600 := Nat.pow_le_pow_left hC 24600
    _ = 2 ^ (24600 * k) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (2008 * 24600 + 23369 * j) :=
        Nat.pow_le_pow_right (by norm_num) hk

/-- The rational constant `c = 341801/200000` in lowest terms range. -/
theorem c_bounds : (17 : ℚ) / 10 < 341801 / 200000 ∧
    (341801 : ℚ) / 200000 < 171 / 100 := by
  constructor <;> norm_num

/-- Saving exponent per block: 23369/24600 < 1, i.e. the bound beats
    the trivial `2^(24600*j)` growth rate for large j. -/
theorem saving_rate : 23369 < 24600 ∧ 24600 - 23369 = 1231 := by
  constructor <;> norm_num

end CollatzConjecture.GapCutoffCore
