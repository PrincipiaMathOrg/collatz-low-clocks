import Collatz.Community.Ledger.Row224HeightThreeMergedDeep

/-!
# Gate-free direct-merging Height-3 leaves at m = 21..24 on the Row224InsertedLevels rank

Extends `Row224HeightThreeMergedDeep` (leaves m ≤ 20) with the gate-free Height-3 direct-merge
leaves (t0, m, J = 6 + m) at m = 21, 22, 23, 24.  An exact scan of all cells t0 < 2^m (minimal cells
not inside a valid cell of smaller level) gives 3597, 7457, 15172, 30970 new minimal leaves,
57196 in all; the same scan reproduces the 154 leaves of m ≤ 16 and the counts of m = 17..20.

Listing 57196 leaves explicitly exceeds the build server's source limit, so the leaves enter through
a decidable per-cell predicate: `DeepMerged24 b` says that b is in row 244 mod 576 and the level-m
cell of b, for some 21 ≤ m ≤ 24, is a valid `MergedLeaf`.  Every one of the 57196 minimal leaves
is such a cell (and so is every valid cell of level 21..24), and soundness is `MergedLeaf.sound`
applied to that cell, so no enumeration is needed.  Sample leaves are checked by `decide +kernel`.
-/

namespace CollatzConjecture.Row224HeightThreeMergedDeeper

open Function
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open ThreeLowPairRank (Q)
open ThreeFourLevelRank (Open)
open Row224InsertedLevels (weight levels)
open Row224HeightThreeMerged (MergedLeaf)
open private invariant from Collatz.Community.Ledger.Row224InsertedLevels

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The level-m cell of t, as a leaf with J = 6 + m clocks. -/
def cell (m t : ℕ) : MergedLeaf := ⟨t % 2 ^ m, m, 6 + m⟩

/-- First and last minimal leaves found at each level m = 21..24, checked by the kernel. -/
theorem samples :
    [cell 21 760, cell 21 1540, cell 21 2374, cell 21 2095180,
     cell 22 108, cell 22 1348, cell 22 1900, cell 22 4194056,
     cell 23 716, cell 23 1028, cell 23 1780, cell 23 8386809,
     cell 24 249, cell 24 836, cell 24 2024, cell 24 16777188].all
      (fun l => decide l.Valid) = true := by
  decide +kernel

def DeepMerged24 (b : ℕ) : Prop :=
  b % 576 = 244 ∧ ∃ m, 21 ≤ m ∧ m ≤ 24 ∧ (cell m (b / 576)).Valid

/-- Each `DeepMerged24` cell carries a valid gate-free leaf of level 21..24. -/
theorem valid {b : ℕ} (h : DeepMerged24 b) :
    ∃ m, 21 ≤ m ∧ m ≤ 24 ∧ (cell m (b / 576)).Valid := h.2

theorem deep_merged_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hm : DeepMerged24 b) : Q P b := by
  obtain ⟨row, m, -, -, hv⟩ := hm
  let k := (b / 576) / 2 ^ m
  have hk : value (cell m (b / 576)).form k = b := by
    have hdiv : (b / 576) % 2 ^ m + 2 ^ m * k = b / 576 := Nat.mod_add_div (b / 576) (2 ^ m)
    dsimp [cell, MergedLeaf.form, value]
    rw [show 244 + 576 * ((b / 576) % 2 ^ m) + 576 * 2 ^ m * k =
      244 + 576 * ((b / 576) % 2 ^ m + 2 ^ m * k) by ring, hdiv]
    omega
  rw [← hk]
  exact MergedLeaf.sound inv hv k

def Paid24 (b : ℕ) : Prop := Row224HeightThreeMergedDeep.Paid b ∨ DeepMerged24 b

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (h : Paid24 b) (below : TriplingAgreementBelowWith weight P b) :
    Q P b := by
  rcases h with old | deep
  · exact Row224HeightThreeMergedDeep.pay inv b op old below
  · exact deep_merged_pay inv deep

def Rest24 (b : ℕ) : Prop :=
  (b % 576 = 244 ∧ ¬ Row224HeightThreeMerged.DirectMerged b ∧
    ¬ Row224HeightThreeMergedDeep.DeepMerged b ∧ ¬ DeepMerged24 b) ∨
  (b % 1152 = 1108 ∧ b % 62208 ≠ 18388) ∨
  (b % 2304 = 1684 ∧ b % 20736 ≠ 17812) ∨
  (b % 9216 = 532 ∧ b % 27648 ≠ 18964)

theorem rest_iff {b : ℕ} : (Open b ∧ ¬ Paid24 b) ↔ Rest24 b := by
  rw [Paid24, not_or, ← and_assoc, Row224HeightThreeMergedDeep.rest_iff]
  constructor
  · rintro ⟨old, nd⟩
    rcases old with ⟨h3, n1, n2⟩ | h4 | h5 | h7
    · exact Or.inl ⟨h3, n1, n2, nd⟩
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr h7))
  · rintro (⟨h3, n1, n2, nd⟩ | h4 | h5 | h7)
    · exact ⟨Or.inl ⟨h3, n1, n2⟩, nd⟩
    · refine ⟨Or.inr (Or.inl h4), ?_⟩
      rintro ⟨bad, _⟩
      omega
    · refine ⟨Or.inr (Or.inr (Or.inl h5)), ?_⟩
      rintro ⟨bad, _⟩
      omega
    · refine ⟨Or.inr (Or.inr (Or.inr h7)), ?_⟩
      rintro ⟨bad, _⟩
      omega

theorem rest_shape {b : ℕ} (op : Open b) (out : ¬ Paid24 b) : Rest24 b :=
  rest_iff.mp ⟨op, out⟩

theorem collatz_iff_rest :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
    (∀ b, Rest24 b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.collatz_iff_rest levels ThreeFourLevelRank.budget Paid24 (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest24 b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest levels ThreeFourLevelRank.budget Paid24 (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

#print axioms samples
#print axioms deep_merged_pay
#print axioms rest_iff
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest

end CollatzConjecture.Row224HeightThreeMergedDeeper
