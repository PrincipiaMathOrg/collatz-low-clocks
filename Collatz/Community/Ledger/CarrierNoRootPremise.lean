import Collatz.Community.Ledger.CarrierDefectSign
import Collatz.Community.Ledger.CarrierMinimumDivisibility

/-!
# Dropping the root premise of `carrier_pos` / `carrier_min`

`CarrierMinimumDivisibility.carrier_pos` and `carrier_min` assume `0 < defect v y` (the entrance
site strictly above `cycleRoot v`).  On a stretch of at least two copies (`2 ≤ k` in
`repWord v k ++ v.take φ`) of a contracting word with letters `≥ 1`,
`CarrierDefectSign.root_le_of_twice` gives `0 ≤ defect v y` for free.  Hence:

* `carrier_nonneg` : `0 ≤ defect (rotation) x` with **no** sign premise;
* `carrier_pos_of_ne`, `carrier_min_of_ne` : the original conclusions under `defect v y ≠ 0`;
* `carrier_pos_or_cycle`, `carrier_min_or_cycle` : the original conclusions, **or** `y` is a
  cycle point of `v` (`AffineWord v y y`).  The second alternative cannot be removed
  (`CarrierMinimumDivisibility.root_hypothesis_necessary`: the trivial cycle).
-/

namespace CollatzConjecture.CarrierNoRootPremise
open CollatzConjecture CollatzConjecture.CarrierMinimumDivisibility

private theorem den_eq' (w : List ℕ) :
    cycleDenominator w = (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length := rfl

/-- Splitting the affine relations of a concatenated word. -/
theorem affineWord_split : ∀ (u : List ℕ) {w : List ℕ} {x z : ℕ},
    AffineWord (u ++ w) x z → ∃ y, AffineWord u x y ∧ AffineWord w y z
  | [], w, x, z, h => ⟨x, AffineWord.nil x, by simpa using h⟩
  | a :: u, w, x, z, h => by
    rw [List.cons_append] at h
    cases h with
    | cons hstep rest =>
      obtain ⟨y, h1, h2⟩ := affineWord_split u rest
      exact ⟨y, AffineWord.cons hstep h1, h2⟩

theorem rep_succ_right (v : List ℕ) (k : ℕ) : repWord v k ++ v = repWord v (k + 1) := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    show (v ++ repWord v k) ++ v = v ++ repWord v (k + 1)
    rw [List.append_assoc, ih]

theorem rep_two_split (v t : List ℕ) (j : ℕ) :
    repWord v (j + 2) ++ t = (v ++ v) ++ (repWord v j ++ t) := by
  show (v ++ (v ++ repWord v j)) ++ t = _
  simp [List.append_assoc]

/-- Two copies of a contracting word force `0 ≤ defect v y` (from `root_le_of_twice`). -/
theorem defect_nonneg_of_twice {v : List ℕ} (hw : ∀ a ∈ v, 1 ≤ a)
    (hc : 3 ^ v.length < 2 ^ v.sum) {y z : ℕ} (h : AffineWord (v ++ v) y z) :
    0 ≤ defect v (y : ℤ) := by
  have r := CarrierDefectSign.root_le_of_twice hw hc h
  rw [defect_eq, den_eq']
  linarith

theorem defect_nonneg_of_repWord {v t : List ℕ} {k : ℕ} (hk : 2 ≤ k) (hw : ∀ a ∈ v, 1 ≤ a)
    (hc : 3 ^ v.length < 2 ^ v.sum) {y x : ℕ} (h : AffineWord (repWord v k ++ t) y x) :
    0 ≤ defect v (y : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [rep_two_split] at h
  obtain ⟨z, hz, _⟩ := affineWord_split (v ++ v) h
  exact defect_nonneg_of_twice hw hc hz

/-- **No sign premise at all**: on a stretch of at least two copies, the carrier defect at any
phase of the last copy is nonnegative. -/
theorem carrier_nonneg {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k)
    (hw : ∀ a ∈ v, 1 ≤ a) (hc : 3 ^ v.length < 2 ^ v.sum)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    0 ≤ defect (v.drop φ ++ v.take φ) (x : ℤ) := by
  have hy := defect_nonneg_of_repWord hk hw hc h1
  have hfull : AffineWord (repWord v (k + 1)) y u := by
    have h := affineWord_append h1 h2
    rwa [List.append_assoc, List.take_append_drop, rep_succ_right] at h
  have hT := defect_transport hfull
  have hQ : (0 : ℤ) < ((2 : ℤ) ^ v.sum) ^ (k + 1) := by positivity
  have hP : (0 : ℤ) ≤ ((3 : ℤ) ^ v.length) ^ (k + 1) := by positivity
  have hu : 0 ≤ defect v (u : ℤ) := by
    have h0 : ((2 : ℤ) ^ v.sum) ^ (k + 1) * 0 ≤ ((2 : ℤ) ^ v.sum) ^ (k + 1) * defect v u := by
      rw [mul_zero, hT]; exact mul_nonneg hP hy
    exact le_of_mul_le_mul_left h0 hQ
  have hR := rotation_identity v φ h2
  have h3 : (0 : ℤ) < (3 : ℤ) ^ (v.drop φ).length := by positivity
  have h2' : (0 : ℤ) ≤ (2 : ℤ) ^ (v.drop φ).sum := by positivity
  have h0 : (3 : ℤ) ^ (v.drop φ).length * 0
      ≤ (3 : ℤ) ^ (v.drop φ).length * defect (v.drop φ ++ v.take φ) (x : ℤ) := by
    rw [mul_zero, ← hR]; exact mul_nonneg h2' hu
  exact le_of_mul_le_mul_left h0 h3

/-- `carrier_pos` with `hroot` replaced by `y` not being exactly the root. -/
theorem carrier_pos_of_ne {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hw : ∀ a ∈ v, 1 ≤ a) (hc : 3 ^ v.length < 2 ^ v.sum) (hne : defect v (y : ℤ) ≠ 0)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    0 < defect (v.drop φ ++ v.take φ) (x : ℤ) :=
  carrier_pos hφ (lt_of_le_of_ne (defect_nonneg_of_repWord hk hw hc h1) hne.symm) h1 h2

/-- `carrier_min` with `hroot` replaced by `y` not being exactly the root. -/
theorem carrier_min_of_ne {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hw : ∀ a ∈ v, 1 ≤ a) (hc : 3 ^ v.length < 2 ^ v.sum) (hy : 0 < y)
    (hne : defect v (y : ℤ) ≠ 0)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 2 ^ v.length < (2 : ℤ) ^ v.sum * (x : ℤ) := by
  have hcz : (3 : ℤ) ^ v.length < (2 : ℤ) ^ v.sum := by exact_mod_cast hc
  exact carrier_min (by omega) hφ hw hcz hy
    (lt_of_le_of_ne (defect_nonneg_of_repWord hk hw hc h1) hne.symm) h1 h2

/-- The defect vanishes exactly when the entrance site closes a cycle of `v`. -/
theorem defect_zero_cycle {v : List ℕ} {k : ℕ} {t : List ℕ} {y x : ℕ} (hk : 1 ≤ k)
    (h : AffineWord (repWord v k ++ t) y x) (hz : defect v (y : ℤ) = 0) :
    AffineWord v y y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : repWord v (j + 1) ++ t = v ++ (repWord v j ++ t) := by
    show (v ++ repWord v j) ++ t = _
    rw [List.append_assoc]
  rw [e] at h
  obtain ⟨a, ha, _⟩ := affineWord_split v h
  have hd := defect_eq_descent ha
  rw [hz] at hd
  have h2 : (2 : ℤ) ^ v.sum ≠ 0 := by positivity
  have hya : (y : ℤ) - (a : ℤ) = 0 := by
    rcases mul_eq_zero.mp hd.symm with h | h
    · exact absurd h h2
    · exact h
  have : y = a := by omega
  rw [← this] at ha
  exact ha

/-- **Dichotomy, no sign premise**: on a stretch of at least two copies, either the carrier
defect at phase `φ` of the last copy is positive, or the entrance site `y` is a cycle point of `v`. -/
theorem carrier_pos_or_cycle {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hw : ∀ a ∈ v, 1 ≤ a) (hc : 3 ^ v.length < 2 ^ v.sum)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    0 < defect (v.drop φ ++ v.take φ) (x : ℤ) ∨ AffineWord v y y := by
  by_cases hz : defect v (y : ℤ) = 0
  · exact Or.inr (defect_zero_cycle (by omega) h1 hz)
  · exact Or.inl (carrier_pos_of_ne hk hφ hw hc hz h1 h2)

/-- **Carrier minimum dichotomy, no sign premise**. -/
theorem carrier_min_or_cycle {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hw : ∀ a ∈ v, 1 ≤ a) (hc : 3 ^ v.length < 2 ^ v.sum) (hy : 0 < y)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 2 ^ v.length < (2 : ℤ) ^ v.sum * (x : ℤ) ∨ AffineWord v y y := by
  by_cases hz : defect v (y : ℤ) = 0
  · exact Or.inr (defect_zero_cycle (by omega) h1 hz)
  · exact Or.inl (carrier_min_of_ne hk hφ hw hc hy hz h1 h2)

end CollatzConjecture.CarrierNoRootPremise
