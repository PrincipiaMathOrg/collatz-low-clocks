import Collatz.Ledger.AlternatingExit
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# A smaller start from a signed affine identity

Only natural arithmetic is needed. The control equality clears the
denominators in the evaluations at the two formal inputs -c and -1.
The binary residue of the visitor is recovered from this identity.
-/

namespace CollatzConjecture.SignedControlDescent

open Function

/-- At depth h the formal branch at r evaluated at -c equals the
branch at s evaluated at -1. The constants and slopes are those of
the actual shortcut orbits on the residues. -/
def Coincident (h c r s : ℕ) : Prop :=
  2^h * shortcutStep^[h] r + shortcutSlope h s * (s+1) =
  2^h * shortcutStep^[h] s + shortcutSlope h r * (r+c)

private theorem transport {h x r : ℕ} (hr : x % 2^h = r) (c : ℕ) :
    2^h * shortcutStep^[h] x + shortcutSlope h r * (r+c) =
    2^h * shortcutStep^[h] r + shortcutSlope h r * (x+c) := by
  let q := x / 2^h
  have hx : x = r + 2^h*q := by rw [← hr]; exact (Nat.mod_add_div x _).symm
  rw [hx, shortcutIterate_add_pow]
  ring

/-- The formal control fixes the visitor branch. No congruence on the
visitor and no validity of any signed orbit are assumptions. -/
theorem shortcut_hit {h c r s x y : ℕ} (hr : x % 2^h = r) (hs : s < 2^h)
    (hc : Coincident h c r s)
    (hp : shortcutSlope h r * (x+c) = shortcutSlope h s * (y+1)) :
    shortcutStep^[h] x = shortcutStep^[h] y := by
  have H := transport hr c
  unfold Coincident at hc
  rw [hp] at H
  have hid : 2^h * shortcutStep^[h] x + shortcutSlope h s * s =
      2^h * shortcutStep^[h] s + shortcutSlope h s * y := by
    simp only [Nat.mul_add, Nat.mul_one] at H hc
    omega
  have hm : Nat.ModEq (2^h) (shortcutSlope h s * s) (shortcutSlope h s * y) := by
    have he := congrArg (fun z => z % (2^h)) hid
    simpa [Nat.add_mod, Nat.ModEq] using he
  have cop : Nat.Coprime (2^h) (shortcutSlope h s) := by
    rw [shortcutSlope_eq_three_pow]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hmodc : y % 2^h = s % 2^h := (hm.cancel_left_of_coprime cop).symm
  have hres : y % 2^h = s := hmodc.trans (Nat.mod_eq_of_lt hs)
  have hh := transport hres 0
  simp only [Nat.add_zero] at hh
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^h)
  omega

/-- Spend any available number d of ternary digits at the signed
fixed point. Compare the price with the original m at any clock i. -/
theorem meetsSmaller {m i x h c r s d w : ℕ} (hx : collatzStep^[i] m = x)
    (hr : x % 2^h = r) (hs : s < 2^h) (hc : Coincident h c r s)
    (hp : shortcutSlope h r * (x+c) = shortcutSlope h s * (3^d*w))
    (hlo : 1 < 2^d*w) (hhi : 2^d*w ≤ m) :
    MeetsSmaller m := by
  have hw : 0 < w := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlo
  have he : 3^d*w - 1 + 1 = 3^d*w := Nat.sub_add_cancel (show 0 < 3^d*w by positivity)
  have hy := shortcut_hit (y := 3^d*w-1) hr hs hc (by rw [he]; exact hp)
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate h x
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (h+d) (2^d*w-1)
  refine ⟨2^d*w-1, j+i, k, by omega, by omega, ?_⟩
  rw [iterate_add_apply, hx, hj, hk, iterate_add_apply, adaptive_odd_shift d w hw, hy]

/-- All lengths n of the initial alternating run, and arbitrary further
depth h. Either side of the two-sided price window may be attained. -/
theorem alternating {n u h r s a b : ℕ} (hn : 0 < n) (hu : 1 < u)
    (hr : (9^n*u - 5) % 2^h = r) (hs : s < 2^h) (hc : Coincident h 5 r s)
    (ha : shortcutSlope h r = 3^a) (hb : shortcutSlope h s = 3^b)
    (hmin : b ≤ 2*n+a) (hmax : a < b+n) :
    MeetsSmaller (8^n*u-5) := by
  let d := 2*n+a-b
  have he : b+d = 2*n+a := by dsimp only [d]; omega
  have hd : d+1 ≤ 3*n := by omega
  have h9 : 5 ≤ 9^n*u := by
    have h : 9^1 ≤ (9:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    exact le_trans (by norm_num : 5 ≤ 9^1)
      (h.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have h8 : 16 ≤ 8^n*u := by
    exact Nat.mul_le_mul (show 8^1 ≤ (8:ℕ)^n from Nat.pow_le_pow_right (by decide) hn) hu
  have hlo : 1 < 2^d*u := lt_of_lt_of_le hu (Nat.le_mul_of_pos_left _ (by positivity))
  have hhi : 2^d*u ≤ 8^n*u-5 := by
    have h : 2^(d+1)*u ≤ (2:ℕ)^(3*n)*u :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
    rw [pow_succ', mul_assoc, pow_mul, show 2^3 = (8:ℕ) by decide] at h
    omega
  apply meetsSmaller (collatzIterate_alternating_affine n u (by omega)) hr hs hc _ hlo hhi
  rw [ha, hb, Nat.sub_add_cancel h9, ← mul_assoc, ← mul_assoc,
      ← pow_add, he, pow_add, pow_mul, show 3^2 = (9:ℕ) by decide]
  ring

/-- A concrete family with an unrestricted continuation and clocks
whose difference grows with n. The packet digits of the twelve
subsequent triples are 110111111111, with 0 = 110 and 1 = 101. -/
theorem free_continuation {n u : ℕ} (hn : 8 ≤ n) (hu : 1 < u)
    (hr : (9^n*u-5) % 2^36 = 36292179065) :
    MeetsSmaller (8^n*u-5) := by
  apply alternating (h := 36) (s := 68719472745) (a := 24) (b := 17)
    (by omega) hu hr (by decide) _ _ _ (by omega) (by omega)
  · unfold Coincident
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms shortcut_hit
#print axioms meetsSmaller
#print axioms alternating
#print axioms free_continuation

end CollatzConjecture.SignedControlDescent
