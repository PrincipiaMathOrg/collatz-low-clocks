import Collatz.Community.Ledger.RivalResidues
import Collatz.Community.Ledger.ShiftedSourceWindow

/-! A necessary condition depending on the binary suffix of the rival only.
At the splitting clock h take q with
  X_h(n) S_h(m) ≤ (X_h(m)+q) S_h(n).
All later tests at h+s are then tests on X_h(m) modulo 2^s. -/
namespace CollatzConjecture.RivalSuffix
open Function CommonContinuation ExactArrival ShiftedGapPower
open ReciprocalGainTransfer EndpointNeighbor PairedTerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

def Fits (q s y : ℕ) : Prop :=
  2^s * (shortcutStep^[s] y + 1) < shortcutSlope s y * (y+q)

def Allow (q n m h : ℕ) : Prop :=
  shortcutStep^[h] n * shortcutSlope h m ≤ shortcutSlope h n * (shortcutStep^[h] m+q)

theorem lift (q s y v : ℕ) : Fits q s (y+2^s*v) ↔ Fits q s y := by
  have hs : shortcutSlope s (y+2^s*v) = shortcutSlope s y := by
    rw [slope_count,odds_periodic _ _ _ _ le_rfl,← slope_count]
  unfold Fits
  rw [hs,shortcutIterate_add_pow,show shortcutStep^[s] y + shortcutSlope s y*v+1 =
    (shortcutStep^[s] y+1)+shortcutSlope s y*v by omega,
    show y+2^s*v+q = (y+q)+2^s*v by omega,mul_add,mul_add (shortcutSlope s y),
    mul_left_comm (2^s) (shortcutSlope s y) v]
  omega

theorem residue (q s y : ℕ) : Fits q s y ↔ Fits q s (y%2^s) := by
  have h := lift q s (y%2^s) (y/2^s)
  rwa [Nat.mod_add_div] at h

theorem project {n m h s q : ℕ} (ha : Allow q n m h)
    (hp : shifted (h+s) m < price h n) : Fits q s (shortcutStep^[h] m) := by
  have ht : 2^(h+s)*(shortcutStep^[h+s] m+1)*shortcutSlope h n <
      2^h*shortcutStep^[h] n*shortcutSlope (h+s) m := by
    rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
    have hr : (2:ℝ)^(h+s)*((shortcutStep^[h+s] m:ℝ)+1)*3^shortcutOddCount h n <
        2^h*(shortcutStep^[h] n:ℝ)*3^shortcutOddCount (h+s) m := by
      rw [← shift_expand,← expand,mul_assoc,mul_assoc (price h n),
        mul_comm ((3:ℝ)^shortcutOddCount h n)]
      exact mul_lt_mul_of_pos_right hp (by positivity)
    exact_mod_cast hr
  rw [shortcutSlope_add,pow_add,show shortcutStep^[h+s] m =
    shortcutStep^[s] (shortcutStep^[h] m) by rw [add_comm h s,iterate_add_apply]] at ht
  unfold Fits
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^h*shortcutSlope h n))
  calc
    _ = 2^h * 2^s * (shortcutStep^[s] (shortcutStep^[h] m)+1)*shortcutSlope h n := by ring
    _ < _ := ht
    _ = 2^h * shortcutSlope s (shortcutStep^[h] m) *
        (shortcutStep^[h] n * shortcutSlope h m) := by ring
    _ ≤ 2^h * shortcutSlope s (shortcutStep^[h] m) *
        (shortcutSlope h n * (shortcutStep^[h] m+q)) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

theorem short {n h m j s q : ℕ} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (hm : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (ha : Allow q n m h) (hs : h+s ≤ 256) :
    Fits q s (shortcutStep^[h] m % 2^s) := by
  rcases classify hn hh hu he hw with a|a|⟨_,hj,hg,_⟩
  · omega
  · omega
  apply (residue _ _ _).mp
  exact project ha (LateArrivalBarrier.sixth (by omega : 0 < n) (by omega : 0 < m)
    (by omega) (by omega) (by omega) he hg hw)

theorem long {n h m j s q : ℕ} (hn : 2^70 ≤ n) (hu : h ≤ 101)
    (hm : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (ha : Allow q n m h) (hs : h+s ≤ 18100266050038334962) :
    Fits q s (shortcutStep^[h] m % 2^s) :=
  (residue _ _ _).mp (project ha ((ShiftedSourceWindow.through101 hn hu hm he hw).2 _ hs))

theorem lift_allow (q r d h v : ℕ) :
    Allow q (r+2^h*v) (r+2^h*v+d) h ↔ Allow q r (r+d) h := by
  have hs (x : ℕ) : shortcutSlope h (x+2^h*v) = shortcutSlope h x := by
    rw [slope_count,odds_periodic _ _ _ _ le_rfl,← slope_count]
  unfold Allow
  rw [add_right_comm r _ d,hs,hs,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[h] (r+d)+shortcutSlope h (r+d)*v+q =
      (shortcutStep^[h] (r+d)+q)+shortcutSlope h (r+d)*v by omega,add_mul,
    mul_add (shortcutSlope h r),mul_right_comm (shortcutSlope h r) v, mul_assoc]
  omega

#print axioms short
#print axioms long
#print axioms lift_allow
end
end CollatzConjecture.RivalSuffix
