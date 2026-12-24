import Mathlib
import Collatz.Community.Ledger.Gap46TailPrune

/-!
Gap46 tail-prune monotonicity companion (lean-b9d70349eabd), extending
landed `Gap46TailPrune` (lean-81c996b98c2c): the tail bound
`F Omin j o = sum_{i=j+1}^{45} 2^(i-1) * (2/3)^(max o (Omin i))`
is antitone in the depth `j` and in the cap floor `Omin` (antitone in
`o` is `Gap46TailPrune.F_antitone_o`), splits off its first term, and
vanishes for `j >= 45`.  Hence a node pruned by
`e_t > F Omin j o + 1e-12` stays pruned deeper and at larger odd count.
The bin52/bin51 enumeration, decoder identification and `x < 2^52`
are NOT asserted here; they remain consumer-side certificate
hypotheses exactly as in `Gap46TailPrune`.
-/

namespace Gap46TailPruneMono

open Finset Gap46TailPrune

/-- Empty tail: no future indices remain once `j >= 45`. -/
theorem F_empty_of_ge (Omin : ℕ → ℕ) {j o : ℕ} (hj : 45 ≤ j) :
    F Omin j o = 0 := by
  unfold F
  have hempty : Ico (j + 1) 46 = ∅ := by
    rw [Finset.Ico_eq_empty_iff]
    omega
  rw [hempty, Finset.sum_empty]

/-- One-step split of the tail bound at the first future index. -/
theorem F_succ (Omin : ℕ → ℕ) {j o : ℕ} (hj : j < 45) :
    F Omin j o =
      (2 : ℝ) ^ j * (2 / 3 : ℝ) ^ (max o (Omin (j + 1))) +
        F Omin (j + 1) o := by
  have hsplit : Ico (j + 1) 46 = insert (j + 1) (Ico (j + 1 + 1) 46) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : j + 1 ∉ Ico (j + 1 + 1) 46 := by
    simp only [Finset.mem_Ico]
    omega
  unfold F
  rw [hsplit, Finset.sum_insert hnotmem]
  simp only [Nat.add_sub_cancel]

/-- `F` is antitone in the depth `j`: deeper nodes have a smaller
future tail bound. -/
theorem F_antitone_j (Omin : ℕ → ℕ) (o : ℕ) {j j' : ℕ} (h : j ≤ j') :
    F Omin j' o ≤ F Omin j o := by
  unfold F
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro i _ _
    positivity

/-- `F` is antitone in the cap floor: a pointwise larger `Omin`
only shrinks the tail bound. -/
theorem F_antitone_Omin {Omin Omin' : ℕ → ℕ}
    (h : ∀ i, Omin i ≤ Omin' i) (j o : ℕ) :
    F Omin' j o ≤ F Omin j o := by
  unfold F
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply two_thirds_pow_antitone
  exact max_le_max le_rfl (h i)

/-- Combined antitonicity in depth, odd count and cap floor. -/
theorem F_antitone_all {Omin Omin' : ℕ → ℕ} {j j' o o' : ℕ}
    (hOmin : ∀ i, Omin i ≤ Omin' i) (hj : j ≤ j') (ho : o ≤ o') :
    F Omin' j' o' ≤ F Omin j o :=
  le_trans (F_antitone_Omin hOmin j' o')
    (le_trans (F_antitone_j Omin o' hj) (F_antitone_o Omin j ho))

/-- Prune propagation in the odd count: if `e_t` exceeds the prune
threshold at `o`, it exceeds it at every larger `o'`. -/
theorem prune_threshold_mono_o (Omin : ℕ → ℕ) (j : ℕ) {o o' : ℕ}
    {e_t : ℝ} (ho : o ≤ o')
    (hgt : F Omin j o + 1 / 10 ^ 12 < e_t) :
    F Omin j o' + 1 / 10 ^ 12 < e_t := by
  have h := F_antitone_o Omin j ho
  linarith

/-- Prune propagation in depth: if `e_t` exceeds the prune
threshold at depth `j`, it exceeds it at every deeper `j'`. -/
theorem prune_threshold_mono_j (Omin : ℕ → ℕ) (o : ℕ) {j j' : ℕ}
    {e_t : ℝ} (hj : j ≤ j')
    (hgt : F Omin j o + 1 / 10 ^ 12 < e_t) :
    F Omin j' o + 1 / 10 ^ 12 < e_t := by
  have h := F_antitone_j Omin o hj
  linarith

/-- Prune propagation in the cap floor: raising `Omin` pointwise
cannot un-prune a node. -/
theorem prune_threshold_mono_Omin {Omin Omin' : ℕ → ℕ}
    (hOmin : ∀ i, Omin i ≤ Omin' i) (j o : ℕ) {e_t : ℝ}
    (hgt : F Omin j o + 1 / 10 ^ 12 < e_t) :
    F Omin' j o + 1 / 10 ^ 12 < e_t := by
  have h := F_antitone_Omin hOmin j o
  linarith

end Gap46TailPruneMono
