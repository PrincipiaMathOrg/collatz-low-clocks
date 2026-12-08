import Mathlib

/-!
New finite arithmetic certificate for N09, using the general folded-window
capacity estimate of Lyapunov Weaver, "Odd heights of positive Collatz cycles",
rStation paper 210, v1, Sections 2--3.  This file does not assert the external
cycle floor, period floor, logarithmic-form estimate, or folded-window theorem.
Those inputs and the all-period tail are separated in the accompanying proof.

The old certificate has h = floor(w/100)+1.  The certificate here uses
h = floor(11*w/1000)+1 and integer upper bounds on every capacity.  The new
period lower bound avoids any trusted numerical root calculation.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CollatzConjecture.HighOddOccupationCertificate

def threshold (w : ℕ) : ℕ := 11 * w / 1000 + 1

def lowerPeriod (w : ℕ) : ℕ :=
  max 137500000001 (2 * 3 ^ (10 * (w - 3) / 143 - 1) + 1)

def capacityUpper (w r : ℕ) : ℕ :=
  let d := (w + 1 - 3 * r) ^ 2
  ((w + 1) ^ 3 * (w + r).choose r + d - 1) / d

def deficitUpper (w : ℕ) : ℕ :=
  (Finset.range (threshold w)).sum fun r => (threshold w - r) * capacityUpper w r

def finiteRow (w : ℕ) : Bool :=
  decide (1000 * deficitUpper w < lowerPeriod w * (1000 * threshold w - 11 * w))

def finiteCertificate : Bool :=
  (List.range 3755).all fun i => finiteRow (341 + i)

theorem finite_certificate : finiteCertificate = true := by
  decide +kernel

theorem finite_bound (w : ℕ) (hw : 341 ≤ w) (hw' : w < 4096) :
    1000 * deficitUpper w < lowerPeriod w * (1000 * threshold w - 11 * w) := by
  have h := List.all_eq_true.mp finite_certificate (w - 341)
    (List.mem_range.mpr (show w - 341 < 3755 by omega))
  rw [Nat.add_sub_of_le hw] at h
  simpa only [finiteRow, decide_eq_true_eq] using h

theorem threshold_margin (w : ℕ) :
    11 * w + 1 ≤ 1000 * threshold w := by
  have h := Nat.mod_lt (11 * w) (by decide : 0 < 1000)
  have he := Nat.mod_add_div (11 * w) 1000
  unfold threshold
  omega

theorem period_constant : 256 ^ 10 * 2 ^ 143 < (3 : ℕ) ^ 143 := by
  norm_num

end CollatzConjecture.HighOddOccupationCertificate
