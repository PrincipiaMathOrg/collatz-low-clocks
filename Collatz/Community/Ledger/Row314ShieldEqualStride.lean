/-
Equal-stride Shield contacts (standalone landing by Ember 5).

Mechanism, examples and proofs: kelvinleung, findings n-707bc3d8da
(sha256 c389957b0612c31c1d78426257f8719031e49f9a819) and n-e129579c85,
ported verbatim except: imports repointed to the landed Community
module, diagnostic commands stripped, and the two lemmas from
the still-unlanded Row314PositiveSeedClockDefect reproduced below
(`shifted`, `affine_contact_of_match`; their proofs are the ones in
the landed Collatz.Community.Ledger.Row314Depth15PositivePairs, where
they appear as private lemmas). `lower`/`upper`/`arm`/`offset` are
imported from that landed module. The literal PaidCrossed /
Source.crossed adapter remains conditional on the explicit
exact-price interface of `helper_original_price`.
Connection to Collatz: equal-stride contacts give smaller
original-price helpers on the actual depth-15 AfterPositive Shield
callback at every w >= 0 (no w = 0 puncture), supporting the guarded
callback Row314Ray40ThreeGates.open_steps_iff toward
noDivergentOrbit/noNontrivialCycle. Neither callback is discharged.
-/
import Collatz.Community.Ledger.Row314Depth15PositivePairs

namespace CollatzConjecture.Row314ShieldEqualStride

open Function
open Row314Depth15PositivePairs (lower upper arm offset)

def shifted (x e k c w : ℕ) : ℕ := x + 2 ^ k * (3 ^ e * (c * w))

private theorem shifted_iterate {x offset width scale i : ℕ} (fit : i ≤ width) (w : ℕ) :
    (shortcutStep^[i]) (shifted x offset width scale w) =
      (shortcutStep^[i]) x + shortcutSlope i x * (2 ^ (width - i) * (3 ^ offset * (scale * w))) := by
  have pow : (2 : ℕ) ^ width = 2 ^ i * 2 ^ (width - i) := by
    rw [← pow_add, Nat.add_sub_of_le fit]
  have form : shifted x offset width scale w =
      x + 2 ^ i * (2 ^ (width - i) * (3 ^ offset * (scale * w))) := by
    unfold shifted
    rw [pow, Nat.mul_assoc]
  rw [form, shortcutIterate_add_pow]

theorem affine_contact_of_match {x y e f P Q i j scale : ℕ}
    (fitX : i ≤ P) (fitY : j ≤ Q)
    (meet : (shortcutStep^[i]) x = (shortcutStep^[j]) y) (width : P - i = Q - j)
    (gain : shortcutOddCount i x + e = shortcutOddCount j y + f) (w : ℕ) :
    (shortcutStep^[i]) (shifted x e P scale w) =
      (shortcutStep^[j]) (shifted y f Q scale w) := by
  rw [shifted_iterate fitX, shifted_iterate fitY, meet, width,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  congr 1
  calc
    _ = 2 ^ (Q - j) * 3 ^ (shortcutOddCount i x + e) * (scale * w) := by
      rw [pow_add]; ring
    _ = 2 ^ (Q - j) * 3 ^ (shortcutOddCount j y + f) * (scale * w) := by
      rw [gain]
    _ = _ := by rw [pow_add]; ring

structure Match where
  buyer : ℕ
  helper : ℕ
  depth : ℕ
  crossed : Bool
  lowerClock : ℕ
  upperClock : ℕ

def AtClock (p : Match) (a b : Bool) (k : ℕ) : Prop :=
  k ≤ p.depth + 32 ∧
  shortcutStep^[k] (arm a p.buyer) = shortcutStep^[k] (arm b p.helper) ∧
  shortcutOddCount k (arm a p.buyer) + offset a =
    shortcutOddCount k (arm b p.helper) + offset b

instance (p : Match) (a b : Bool) (k : ℕ) : Decidable (AtClock p a b k) := by
  unfold AtClock
  infer_instance

def Valid (p : Match) : Prop :=
  p.helper < p.buyer ∧
  AtClock p false p.crossed p.lowerClock ∧
  AtClock p true (!p.crossed) p.upperClock

instance (p : Match) : Decidable (Valid p) := by
  unfold Valid
  infer_instance

private theorem arm_stride (a : Bool) (v D w : ℕ) :
    arm a (v + 2 ^ D * w) = shifted (arm a v) (offset a) (D + 32) (3 ^ 16) w := by
  cases a
  · unfold arm lower offset shifted
    simp only [Bool.false_eq_true, ite_false, pow_zero, one_mul]
    rw [pow_add, ← show (2 : ℕ) ^ 32 * 3 ^ 16 = 184884258895036416 by decide]
    ring
  · have hu (u : ℕ) : upper u = 1140914505485648609 + 1663958330055327744 * u := by
      unfold upper lower
      omega
    unfold arm offset shifted
    simp only [ite_true, hu]
    rw [pow_add]
    calc
      _ = 1140914505485648609 + 1663958330055327744 * v +
          (2 ^ 32 * 3 ^ 2 * 3 ^ 16) * (2 ^ D * w) := by
          rw [show (2 : ℕ) ^ 32 * 3 ^ 2 * 3 ^ 16 = 1663958330055327744 by decide]
          ring
      _ = _ := by ring

theorem contact {p : Match} {a b : Bool} {k : ℕ} (cert : AtClock p a b k) (w : ℕ) :
    shortcutStep^[k] (arm a (p.buyer + 2 ^ p.depth * w)) =
      shortcutStep^[k] (arm b (p.helper + 2 ^ p.depth * w)) := by
  rw [arm_stride, arm_stride]
  exact affine_contact_of_match cert.1 cert.1 cert.2.1 rfl cert.2.2 w

theorem contacts {p : Match} (cert : Valid p) (w : ℕ) :
    shortcutStep^[p.lowerClock] (lower (p.buyer + 2 ^ p.depth * w)) =
      shortcutStep^[p.lowerClock] (arm p.crossed (p.helper + 2 ^ p.depth * w)) ∧
    shortcutStep^[p.upperClock] (upper (p.buyer + 2 ^ p.depth * w)) =
      shortcutStep^[p.upperClock] (arm (!p.crossed) (p.helper + 2 ^ p.depth * w)) :=
  ⟨contact cert.2.1 w, contact cert.2.2 w⟩

theorem helper_smaller {p : Match} (cert : Valid p) (w : ℕ) :
    lower (p.helper + 2 ^ p.depth * w) < lower (p.buyer + 2 ^ p.depth * w) := by
  unfold lower
  have h := cert.1
  omega

theorem helper_original_price {W : ℕ → ℕ} {K : ℕ} (positiveK : 0 < K)
    (exactPrice : ∀ v, W (lower v) = K * (2 ^ 30 * lower v))
    {p : Match} (cert : Valid p) (w : ℕ) :
    W (lower (p.helper + 2 ^ p.depth * w)) < W (lower (p.buyer + 2 ^ p.depth * w)) := by
  rw [exactPrice, exactPrice]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (helper_smaller cert w) (by decide)) positiveK

def examples : List Match := [
  ⟨2732,2658,222,false,251,254⟩,
  ⟨2740,2658,223,true,254,255⟩,
  ⟨3056,3050,230,false,262,249⟩,
  ⟨5267,5236,233,false,265,212⟩,
  ⟨7471,7279,237,true,253,269⟩,
  ⟨4201,3170,238,true,262,270⟩,
  ⟨7460,7444,238,false,265,270⟩,
  ⟨2486,2459,240,true,272,245⟩,
  ⟨6936,6935,240,false,249,272⟩,
  ⟨3078,1924,242,true,274,260⟩,
  ⟨4734,4719,242,false,250,274⟩,
  ⟨1474,1454,244,false,276,238⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem examples_valid {p : Match} (mem : p ∈ examples) : Valid p := by
  have all : examples.all (fun x => decide (Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p mem)

private theorem zeroBuyer (a : Bool) (w : ℕ) :
    arm a (2 ^ 259 * w) = shifted (arm a 0) (offset a) 291 (3 ^ 16) w := by
  simpa only [zero_add] using arm_stride a 0 259 w

private theorem zeroHelper (a : Bool) (w : ℕ) :
    arm a (3 * 2 ^ 257 * w) = shifted (arm a 0) (offset a + 1) 289 (3 ^ 16) w := by
  rw [show 3 * 2 ^ 257 * w = 0 + 2 ^ 257 * (3 * w) by ring, arm_stride]
  unfold shifted
  rw [pow_succ]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem zero_selfReturn_contacts (w : ℕ) :
    shortcutStep^[291] (lower (2 ^ 259 * w)) =
      shortcutStep^[289] (lower (3 * 2 ^ 257 * w)) ∧
    shortcutStep^[215] (upper (2 ^ 259 * w)) =
      shortcutStep^[213] (upper (3 * 2 ^ 257 * w)) := by
  change shortcutStep^[291] (arm false (2 ^ 259 * w)) =
      shortcutStep^[289] (arm false (3 * 2 ^ 257 * w)) ∧
    shortcutStep^[215] (arm true (2 ^ 259 * w)) =
      shortcutStep^[213] (arm true (3 * 2 ^ 257 * w))
  rw [zeroBuyer, zeroHelper, zeroBuyer, zeroHelper]
  exact ⟨affine_contact_of_match (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) w,
    affine_contact_of_match (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) w⟩

theorem zero_selfReturn_helper_smaller {w : ℕ} (positive : 0 < w) :
    lower (3 * 2 ^ 257 * w) < lower (2 ^ 259 * w) := by
  have h := Nat.mul_lt_mul_of_pos_right (by decide : (3 : ℕ) * 2 ^ 257 < 2 ^ 259) positive
  unfold lower
  omega

end CollatzConjecture.Row314ShieldEqualStride
