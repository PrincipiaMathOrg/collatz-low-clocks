import Collatz.Community.Ledger.AlignedReceiverFamily14242
import Collatz.Community.Ledger.AffineRaySurvivorOccupancy
import Collatz.Community.Ledger.SteepRowPaper

/-!
# A whole block of paid parents in the family (14242,39897,-5) of n-da3d922ac8

For `r = 700` and every `t < 2^39` the parent `B = b + w (z₇₀₀ + 2^700 t)` (note's notation,
`w = 2^316 3^32`) satisfies `Q P B` under the original strict Below at `B`, for every
shortcut-invariant `P`. This discharges the two membership inputs that
`AlignedReceiverFamily14242.paid_on_family` left open on this block:

* `S B`: `B` is the parent of paper row 14242 (zero-based, `⟨891583,497664,528346,294912⟩`,
  chunk 222) at index `k₀ + k₁ t`, and its source survives its full binary horizon.
* row-zero survival of the helper source `4D - 1`.

Survival is proved by slopes (`AffineRaySurvivorOccupancy.survives_of_slope`): on a ray
`x₀ + 2^m q` the first `m` slopes equal those of `x₀` (checked once by the kernel with the
one-pass test `chk`), and the slope after `m` steps already exceeds `2^1107`, the largest
bit length on the block. No numerical claim is assumed.
-/

namespace CollatzConjecture.AlignedReceiverBlock14242
open TriplingOneFamilySparseRequests TriplingMersenneSupport AffineRaySurvivorOccupancy
open AlignedReceiverFamily14242

/-- One pass: `2^i ≤ a` at every step, where `a` is the running slope. -/
def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, j, a => decide (2^j ≤ a)
  | f+1, x, j, a => decide (2^j ≤ a) &&
      chk f (shortcutStep x) (j+1) (a * (if x % 2 = 0 then 1 else 3))

theorem slope_succ (j x : ℕ) : shortcutSlope (j+1) x =
    shortcutSlope j x * (if shortcutStep^[j] x % 2 = 0 then 1 else 3) := by
  rw [slope_add 1 j x]
  congr 1
  show (if Even _ then 1 else 3) * shortcutSlope 0 _ = _
  simp only [shortcutSlope, mul_one, Nat.even_iff]

theorem chk_sound (x0 : ℕ) : ∀ f j, chk f (shortcutStep^[j] x0) j (shortcutSlope j x0) = true →
    ∀ i, j ≤ i → i ≤ j + f → 2^i ≤ shortcutSlope i x0
  | 0, j, h, i, hi, hi' => by
    obtain rfl : i = j := by omega
    simpa [chk] using h
  | f+1, j, h, i, hi, hi' => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact h.1
    · have h2 := h.2
      rw [← Function.iterate_succ_apply' shortcutStep j x0, ← slope_succ] at h2
      exact chk_sound x0 f (j+1) h2 i (by omega) (by omega)

/-- Survival on a ray from the kernel-checked prefix and one slope bound. -/
theorem survives_ray {x0 m L : ℕ} (pre : chk m x0 0 1 = true)
    (big : 2^L ≤ shortcutSlope m x0) {q : ℕ} (hn : x0 + 2^m*q < 2^L) :
    Survives (x0 + 2^m*q) := by
  apply survives_of_slope
  intro j hj
  have hL : Nat.size (x0 + 2^m*q) ≤ L := Nat.size_le.mpr hn
  have sound := chk_sound x0 m 0 (by simpa [shortcutSlope] using pre)
  by_cases hjm : j ≤ m
  · have e : x0 + 2^m*q = x0 + 2^j*(2^(m-j)*q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjm]
    rw [e, slope_mod]
    exact sound j (Nat.zero_le _) (by omega)
  · have e : j = m + (j-m) := by omega
    rw [e, slope_add, slope_mod]
    calc 2^(m + (j-m)) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ shortcutSlope m x0 := big
      _ ≤ shortcutSlope m x0 * shortcutSlope (j-m) (shortcutStep^[m] (x0 + 2^m*q)) :=
        Nat.le_mul_of_pos_right _ (slope_pos _ _)

def z7 : ℕ := 3037142481423237073288260504375141457027782945331718439069331384348358372967376842307816665232577494084323590551179966894621764617932938131006159643181811584522635456106365024522448178467268125835103132963391655
def v0 : ℕ := (z7 - z) / 2^256
theorem z7_eq : z + 2^256*v0 = z7 := by decide +kernel

/-- The block's parents in the note's coordinates. -/
theorem B_block (t : ℕ) : B (v0 + 2^444*t) = b + w*(z7 + 2^700*t) := by
  unfold B B0 B1
  rw [← z7_eq, show (2:ℕ)^700 = 2^444*2^256 by rw [← pow_add]]
  ring

def row14242 : RequestRay := ⟨891583, 497664, 528346, 294912⟩

theorem row14242_mem : row14242 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 222) (by decide +kernel) (by decide +kernel)

def k0 : ℕ := (B0 + B1*v0 - 528346) / 294912
def k1 : ℕ := B1*2^444 / 294912
def N0 : ℕ := 891583 + 497664*k0
def sN : ℕ := 497664*k1 / 2^1012
def a0 : ℕ := 4*(d0 + d1*v0) - 1
def sD : ℕ := 4*d1*2^444 / 2^705

theorem k0_eq : 528346 + 294912*k0 = B0 + B1*v0 := by decide +kernel
theorem k1_eq : 294912*k1 = B1*2^444 := by decide +kernel
theorem sN_eq : 497664*k1 = 2^1012*sN := by decide +kernel
theorem sD_eq : 4*d1*2^444 = 2^705*sD := by decide +kernel
theorem preN : chk 1012 N0 0 1 = true := by decide +kernel
theorem preD : chk 705 a0 0 1 = true := by decide +kernel
theorem bigN : 2^1107 ≤ shortcutSlope 1012 N0 := by decide +kernel
theorem bigD : 2^1107 ≤ shortcutSlope 705 a0 := by decide +kernel
theorem topN : N0 + 2^1012*(sN*(2^39-1)) < 2^1107 := by decide +kernel
theorem topD : a0 + 2^705*(sD*(2^39-1)) < 2^1107 := by decide +kernel

theorem parent_eq (t : ℕ) : parent row14242 (k0 + k1*t) = B (v0 + 2^444*t) := by
  have h0 := k0_eq; have h1 := k1_eq
  show 528346 + 294912*(k0 + k1*t) = B0 + B1*(v0 + 2^444*t)
  calc 528346 + 294912*(k0 + k1*t) = (528346 + 294912*k0) + (294912*k1)*t := by ring
    _ = _ := by rw [h0, h1]; ring

theorem source_eq (t : ℕ) : source row14242 (k0 + k1*t) = N0 + 2^1012*(sN*t) := by
  have h := sN_eq
  show 891583 + 497664*(k0 + k1*t) = _
  calc 891583 + 497664*(k0 + k1*t) = N0 + (497664*k1)*t := by unfold N0; ring
    _ = _ := by rw [h]; ring

/-- Input 1: every parent on the block lies in the paper's sparse set. -/
theorem S_block (t : ℕ) (ht : t < 2^39) : S (B (v0 + 2^444*t)) := by
  rw [← parent_eq]
  apply sparse_of_request row14242_mem (by decide)
  · show (528346 + 294912*(k0 + k1*t)) % 144 = 10
    omega
  · rw [source_eq]
    apply survives_ray preN bigN
    have : sN*t ≤ sN*(2^39-1) := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _) topN

/-- Input 2: the helper's row-zero source survives its full horizon. -/
theorem live_block (t : ℕ) (ht : t < 2^39) :
    drops (4*D (v0 + 2^444*t) - 1) (Nat.size (4*D (v0 + 2^444*t) - 1))
      (4*D (v0 + 2^444*t) - 1) = false := by
  have e : 4*D (v0 + 2^444*t) - 1 = a0 + 2^705*(sD*t) := by
    rw [D_eq]
    have h := sD_eq
    have hd := d0_ge
    have : 4*(d0 + d1*(v0 + 2^444*t)) = 4*(d0 + d1*v0) + (4*d1*2^444)*t := by ring
    unfold a0; rw [this, h, mul_assoc]
    generalize 2^705*(sD*t) = Y
    generalize d1*v0 = X
    omega
  rw [e]
  apply survives_ray preD bigD
  have : sD*t ≤ sD*(2^39-1) := Nat.mul_le_mul_left _ (by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _) topD

/-- **Main result.** On the whole block `t < 2^39` at `r = 700`, the original strict Below at
`B = b + w (z₇₀₀ + 2^700 t)` gives `Q P B` for every shortcut-invariant `P`. -/
theorem paid_block {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (ht : t < 2^39)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (b + w*(z7 + 2^700*t))) :
    Q P (b + w*(z7 + 2^700*t)) := by
  rw [← B_block] at below ⊢
  exact paid_on_family hp _ (S_block t ht) (live_block t ht) below

end CollatzConjecture.AlignedReceiverBlock14242

#print axioms CollatzConjecture.AlignedReceiverBlock14242.paid_block
