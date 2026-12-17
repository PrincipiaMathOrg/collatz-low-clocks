import Collatz.Community.Ledger.StoppingTableCancellation

/-!
# A local potential for first landings in the inverse shortcut tree

Follow-up to the stopping tables in n-8c7d7f1cb1 and the depth restriction
in n-015437e633. The row index may change at every shortcut, independently
on different branches. The only analytic hypothesis for the finite cut
bound is a lower bound on the rows used at selected leaves.
-/

namespace CollatzConjecture.FirstLandingPotential

open StoppingTableCancellation

noncomputable section

/-- One term of the ledger's unrestricted odd predecessor sum. -/
def term (n y e : ℕ) : ℝ :=
  if 1 ≤ e ∧ (2 ^ e * y - 1) % 3 = 0 then
    3 * (1 / 2 : ℝ) ^ e * R n (parentPred y e)
  else 0

/-- Contribution from an immediate odd shortcut parent. -/
def oddPart (n y : ℕ) : ℝ :=
  if y % 3 = 2 then 3 / 2 * R n ((2*y-1)/3) else 0

theorem shortcut_row (n y : ℕ) :
    R (n+1) y = 1 / 2 * R (n+1) (2*y) + oddPart n y := by
  by_cases hy : y % 3 = 0
  have h2 : (2*y)%3 = 0 := by omega
  simp [R, oddPart, hy, h2]
  have h2 : (2*y)%3 ≠ 0 := by omega
  have hrow (z : ℕ) (hz : z%3 ≠ 0) : R (n+1) z = ∑' e : ℕ, term n z (e+1) :=
    calc
      _ = ∑' e : ℕ, term n z e := by simp only [R, ite_eq_left hz, term]
      _ = _ := ((show Summable (term n z) from R_summable n z).tsum_eq_zero_add).trans
        (by simp only [show term n z 0 = 0 from ite_eq_right (by omega), zero_add])
  have hs : Summable (fun e => term n y (e+1)) :=
    (summable_nat_add_iff 1).2 (show Summable (term n y) from R_summable n y)
  rw [hrow y hy, hrow (2*y) h2, hs.tsum_eq_zero_add, ← tsum_mul_left, add_comm]
  apply congrArg₂ (· + ·)
  apply tsum_congr
  intro e
  simp only [term, parentPred, pow_succ, mul_assoc, Nat.succ_le_succ_iff, Nat.zero_le, true_and]
  split <;> ring
  have h : (2*y-1)%3 = 0 ↔ y%3 = 2 := by omega
  norm_num [term, oddPart, parentPred, h]

def variation (q y : ℕ) : ℝ := |R (q+1) y - R q y|

def oddWeight (y : ℕ) : ℝ := if y % 3 = 2 then 3 / 2 else 0

/-- A finite pruned shortcut tree rooted at y, with root row q,
selected weight w and weighted sum d of adjacent-row variations.
An illegal odd branch has weight zero. Use skip for a missing branch.
For q = floor((s - log₂(3) * k) / 2), s shortcuts and k odd edges,
the allowed index transitions follow from 1 < log₂(3) < 2. -/
inductive Cut : ℕ → ℕ → ℝ → ℝ → Prop
  | skip (y q : ℕ) : Cut y q 0 0
  | keep (y q : ℕ) (unit : y % 3 ≠ 0) : Cut y q 1 (variation q y)
  | join {y q i j : ℕ} {a b d f : ℝ}
      (left : i = q ∨ i = q+1) (right : q = j ∨ q = j+1)
      (evenTree : Cut (2*y) i a d)
      (oddTree : Cut ((2*y-1)/3) j b f) :
      Cut y q (1/2*a + oddWeight y*b) (variation q y + 1/2*d + oddWeight y*f)

/-- Both the row at this vertex and its successor can fund the selected mass.
Only the empirical row variation on this particular tree is charged. -/
theorem Cut.bound {c : ℝ} (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    {y q : ℕ} {w d : ℝ} (tree : Cut y q w d) :
    ∀ k, k = q ∨ k = q+1 → c*w ≤ R k y + 2*d := by
  induction tree
  rename_i y q
  intro k _
  simpa using (R_nonneg_and_le k y).1
  rename_i y q hu
  intro k _
  exact le_trans (le_of_eq (mul_one c))
    (le_add_of_le_of_nonneg (floorRow k y hu) (mul_nonneg (by norm_num) (abs_nonneg _)))
  rename_i y q i j a b d f hi hj _ _ ih₀ ih₁
  intro k hk
  have he := ih₀ (q+1) (hi.elim (fun h => Or.inr (congrArg Nat.succ h.symm)) (fun h => Or.inl h.symm))
  have ho := ih₁ q hj
  have hw : 0 ≤ oddWeight y := by unfold oddWeight; split <;> norm_num
  have hrec : R (q+1) y = 1/2 * R (q+1) (2*y) + oddWeight y * R q ((2*y-1)/3) := by
    rw [shortcut_row]
    simp only [oddWeight, oddPart, ite_mul, zero_mul]
  have hvar : R (q+1) y ≤ R k y + variation q y := by
    rcases hk with hk | hk <;> rw [hk] <;> dsimp [variation] <;>
      linarith [le_abs_self (R (q+1) y - R q y), abs_nonneg (R (q+1) y - R q y)]
  linarith only [he, mul_le_mul_of_nonneg_left ho hw, hrec, hvar,
    show 0 ≤ variation q y from abs_nonneg _]

open Finset

/-- A residue counts once for each occurrence in the fixed-clock interval. -/
theorem variation_mod {q y r : ℕ} (h : y % 3^(q+1) = r) :
    variation q y = variation q r :=
  let h' : y % 3^(q+1) = r % 3^(q+1) := h.trans (Nat.mod_eq_of_lt
    (h ▸ Nat.mod_lt y (by positivity : 0 < 3^(q+1)))).symm
  congrArg abs (congrArg₂ (· - ·) (R_modEq (q+1) h')
    (R_modEq q (Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ q)) h')))

/-- Apply the marginal bound only after counting residues at fixed clocks. -/
theorem group_le (q : ℕ) (Y : Finset ℕ) (w B δ : ℝ) (hB : 0 ≤ B)
    (pack : ∀ r < 3^(q+1), w * ((Y.filter (fun y => y % 3^(q+1) = r)).card : ℝ)
      ≤ B / (3:ℝ)^(q+1))
    (mix : ∑ r ∈ range (3^(q+1)), variation q r ≤ (3:ℝ)^(q+1) * δ) :
    w * ∑ y ∈ Y, variation q y ≤ B * δ := by
  have hm : ∀ y ∈ Y, y % 3^(q+1) ∈ range (3^(q+1)) :=
    fun y _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to (g := fun y => y % 3^(q+1)) hm (variation q), mul_sum]
  refine le_trans (b := (B / (3:ℝ)^(q+1)) * ∑ r ∈ range (3^(q+1)), variation q r) ?_ ?_
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have he : ∑ y ∈ Y with y % 3^(q+1) = r, variation q y =
      ∑ _y ∈ Y.filter (fun y => y % 3^(q+1) = r), variation q r :=
    sum_congr rfl (fun y hy => variation_mod (q := q) (mem_filter.mp hy).2)
  rw [he, sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pack r (mem_range.mp hr)) (abs_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left mix (by positivity : 0 ≤ B / (3:ℝ)^(q+1))) ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- A finite certificate for the whole selected cut, including all clock
groups. Supply a disjoint accounting or any upper cover of the tree's
weighted variation, a bound on the number of clock pairs, and the
residue multiplicity in each pair. No maximum tree depth enters the
right hand side except through the partial sum of the marginal losses. -/
theorem cut_of_packed_rows
    {v : ℕ} {w d c A B : ℝ} (tree : Cut v 0 w d)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (Q : Finset ℕ) (G : ℕ → Finset ℕ) (Y : ℕ → ℕ → Finset ℕ)
    (ω : ℕ → ℕ → ℝ) (δ : ℕ → ℝ) (hB : 0 ≤ B) (hδ : ∀ q, 0 ≤ δ q)
    (cover : d ≤ ∑ q ∈ Q, ∑ i ∈ G q, ω q i * ∑ y ∈ Y q i, variation q y)
    (count : ∀ q ∈ Q, ((G q).card : ℝ) ≤ A * (q+1:ℝ)^2)
    (pack : ∀ q ∈ Q, ∀ i ∈ G q, ∀ r < 3^(q+1),
      ω q i * (((Y q i).filter (fun y => y % 3^(q+1) = r)).card : ℝ)
        ≤ B / (3:ℝ)^(q+1))
    (mix : ∀ q ∈ Q, ∑ r ∈ range (3^(q+1)), variation q r ≤ (3:ℝ)^(q+1) * δ q) :
    c*w ≤ 1 + 2*A*B * ∑ q ∈ Q, (q+1:ℝ)^2 * δ q := by
  have ht := tree.bound floorRow 0 (Or.inl rfl)
  rw [R] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  refine le_trans (mul_le_mul_of_nonneg_left cover (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  have hf : ∑ i ∈ G q, ω q i * ∑ y ∈ Y q i, variation q y ≤
      ∑ _i ∈ G q, B * δ q :=
    sum_le_sum (fun i hi => group_le q (Y q i) (ω q i) B (δ q) hB (pack q hq i hi) (mix q hq))
  rw [sum_const, nsmul_eq_mul] at hf
  have hh := hf.trans (mul_le_mul_of_nonneg_right (count q hq) (mul_nonneg hB (hδ q)))
  linarith only [hh]

#print axioms shortcut_row
#print axioms Cut.bound
#print axioms variation_mod
#print axioms group_le
#print axioms cut_of_packed_rows

end

end CollatzConjecture.FirstLandingPotential
