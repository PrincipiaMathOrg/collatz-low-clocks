import Mathlib

namespace Height20Pair

/-- Slope relation X = 81Y + 64 from the part statement: basic consequences. -/
theorem slope_consequences {X Y : ℕ} (h : X = 81 * Y + 64) :
    X % 81 = 64 % 81 ∧ 64 ≤ X ∧ Y < X ∧ X - 64 = 81 * Y := by
  subst h
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem slope_mod {X Y : ℕ} (h : X = 81 * Y + 64) :
    X ≡ 64 [MOD 81] ∧ X ≡ 1 [MOD 9] ∧ X ≡ 1 [MOD 3] := by
  subst h
  refine ⟨by unfold Nat.ModEq; omega, by unfold Nat.ModEq; omega, by unfold Nat.ModEq; omega⟩

/-- Mask density stated in the part: disjoint masks with union
    32869/131072 of the 2^17 residue classes. Arithmetic consequences. -/
theorem mask_density :
    (32869 : ℚ) / 131072 < 26 / 100 ∧ 32869 < 131072 ∧
      131072 = 2 ^ 17 ∧ (32869 : ℚ) / 131072 > 1 / 5 := by
  norm_num

/-- Disjoint-union counting: if two masks in a 2^17-class space are
    disjoint with cardinalities a and b summing to 32869, the union
    density is 32869/131072. -/
theorem mask_union_density {a b : ℕ} (h : a + b = 32869) :
    ((a + b : ℕ) : ℚ) / 131072 = 32869 / 131072 := by
  rw [h]; norm_num

/-- Fee orientation, abstract form: if the forward fee margin is
    positive in one direction (feeX > feeY) and the reverse purchase
    supplies the Y buyer whenever feeY ≤ budget, then the reverse
    direction is the funded one under budget. The fee values and the
    H1-buyer identification are explicit hypotheses, not proved here. -/
theorem fee_orientation {feeX feeY budget : ℚ}
    (hmargin : feeY < feeX) (hbudget : feeY ≤ budget)
    (hnot : budget < feeX) :
    feeY ≤ budget ∧ ¬ feeX ≤ budget := by
  exact ⟨hbudget, by linarith⟩

/-- Packaging with explicit hypotheses: slope relation, mask counts,
    and fee orientation together. The identification of X, Y with the
    height-20 pair, the actual fee values, mask disjointness in the
    physical classes, and that reverse supplies the Y H1 buyer are
    NOT proved here. -/
theorem height20_package {X Y a b : ℕ} {feeX feeY budget : ℚ}
    (hslope : X = 81 * Y + 64) (hmask : a + b = 32869)
    (hmargin : feeY < feeX) (hbudget : feeY ≤ budget)
    (hnot : budget < feeX) :
    X ≡ 1 [MOD 9] ∧ Y < X ∧
      ((a + b : ℕ) : ℚ) / 131072 = 32869 / 131072 ∧
      feeY ≤ budget ∧ ¬ feeX ≤ budget :=
  ⟨(slope_mod hslope).2.1, (slope_consequences hslope).2.2.1,
    mask_union_density hmask, (fee_orientation hmargin hbudget hnot).1,
    (fee_orientation hmargin hbudget hnot).2⟩

#print axioms slope_consequences
#print axioms mask_density
#print axioms height20_package
end Height20Pair
