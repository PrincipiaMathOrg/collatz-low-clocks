import Mathlib

/-!
m = 0 high-v2 Stopped branch is empty for h ≥ 6.

Ledger chain: this removes the m = 0 branch of the ray-0 e = 0 join split
(n-679014a8d9), so `StoppedWordFSpacing` needs to be applied only to the
q = 0 branch, feeding the open `OneFamilyChainEndToEnd.StepOnS` toward
`noDivergentOrbit`.  The statement below is exactly the part statement;
no concrete identification is claimed here.
-/

namespace M0Stopped

/-- The closing exponential comparison, false at `h = 6` in the other
direction and preserved since `4 > 3`. -/
lemma aux (h : ℕ) (hh : 6 ≤ h) : 243 * 3 ^ h < 2 ^ (2 * h + 6) := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
      calc
        243 * 3 ^ (h + 1) = 3 * (243 * 3 ^ h) := by ring
        _ < 3 * 2 ^ (2 * h + 6) := by linarith
        _ ≤ 4 * 2 ^ (2 * h + 6) := by
              have : 0 < 2 ^ (2 * h + 6) := by positivity
              linarith
        _ = 2 ^ (2 * (h + 1) + 6) := by
              rw [show 2 * (h + 1) + 6 = (2 * h + 6) + 2 by ring, pow_add]
              norm_num
              ring

theorem m0_stopped_impossible (h d s q v w : ℕ) (hh : 6 ≤ h)
    (hgap : 3 ^ (h + 2 + d) < 2 ^ s)
    (hstop : 2 ^ (h + 6 + s + 2 * q) ≤ 3 ^ (h + 4 + d) * 2 ^ v)
    (hv : 2 ^ v ≤ w - 1)
    (hray : 8 * 2 ^ h * w ≤ 243 * 3 ^ h) : False := by
  -- Rewrite both sides of `hstop` to expose the common factor `2 ^ s`.
  have e1 : 2 ^ (h + 6 + s + 2 * q) = 2 ^ (h + 6 + 2 * q) * 2 ^ s := by
    rw [← pow_add]
    congr 1
    ring
  have e2 : 3 ^ (h + 4 + d) = 9 * 3 ^ (h + 2 + d) := by
    rw [show h + 4 + d = 2 + (h + 2 + d) by ring, pow_add]
    norm_num
  rw [e1, e2] at hstop
  have hlt : 2 ^ (h + 6 + 2 * q) * 2 ^ s < (9 * 2 ^ v) * 2 ^ s := by
    calc
      2 ^ (h + 6 + 2 * q) * 2 ^ s ≤ (9 * 3 ^ (h + 2 + d)) * 2 ^ v := hstop
      _ < (9 * 2 ^ s) * 2 ^ v := by
            have hpos : 0 < 9 * 2 ^ v := by positivity
            nlinarith [hgap, hpos]
      _ = (9 * 2 ^ v) * 2 ^ s := by ring
  have hlt2 : 2 ^ (h + 6 + 2 * q) < 9 * 2 ^ v :=
    Nat.lt_of_mul_lt_mul_right hlt
  -- Hence `v ≥ h + 3`: otherwise `9 * 2 ^ v ≤ 9 * 2 ^ (h + 2) < 2 ^ (h + 6)`.
  have hvge : h + 3 ≤ v := by
    by_contra hcon
    push_neg at hcon
    have hvle : v ≤ h + 2 := by omega
    have hmono : 2 ^ v ≤ 2 ^ (h + 2) :=
      Nat.pow_le_pow_right (by norm_num) hvle
    have hq : 2 ^ (h + 6) ≤ 2 ^ (h + 6 + 2 * q) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (h + 6) = 64 * 2 ^ h := by
      rw [pow_add]
      norm_num
      ring
    have e4 : 2 ^ (h + 2) = 4 * 2 ^ h := by
      rw [pow_add]
      norm_num
      ring
    have hpos : 0 < 2 ^ h := by positivity
    nlinarith [hlt2, hmono, hq, hpos]
  -- Then `w > 2 ^ v ≥ 2 ^ (h + 3)`, contradicting the ray bound via `aux`.
  have hw : 2 ^ (h + 3) < w := by
    have hmono : 2 ^ (h + 3) ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by norm_num) hvge
    have hposv : 0 < 2 ^ v := by positivity
    omega
  have hbig : 2 ^ (2 * h + 6) < 8 * 2 ^ h * w := by
    have e5 : 2 ^ (2 * h + 6) = 8 * 2 ^ h * 2 ^ (h + 3) := by
      rw [show 2 * h + 6 = h + (h + 3) + 3 by ring, pow_add, pow_add]
      norm_num
      ring
    rw [e5]
    have hpos : 0 < 8 * 2 ^ h := by positivity
    nlinarith [hw, hpos]
  have := aux h hh
  linarith

end M0Stopped
