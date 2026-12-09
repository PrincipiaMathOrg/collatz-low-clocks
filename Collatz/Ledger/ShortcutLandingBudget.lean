import Collatz.Ledger.ShortcutFirstHitProfile

/-! # The remaining correction budget at a certified odd landing -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

private theorem shortcutPrefixCorrection_nonneg (m n : ℕ) :
    0 ≤ shortcutPrefixCorrection m n :=
  sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)

private theorem shortcutPrefixCorrection_mono {i m n : ℕ} (h : i ≤ m) :
    shortcutPrefixCorrection i n ≤ shortcutPrefixCorrection m n := by
  rw [← Nat.add_sub_of_le h, shortcutPrefixCorrection_add]
  exact le_add_of_nonneg_right (shortcutPrefixCorrection_nonneg _ _)

/-- The cost before reaching the landing label is subtracted from the original
budget, and the remaining number of steps is measured from that same landing. -/
theorem shortcutPrefixCorrection_le_iff_of_landing {m j n a : ℕ}
    (hj : j ≤ m) (ha : shortcutStep^[j] n = a) (τ : ℝ) :
    shortcutPrefixCorrection m n ≤ τ ↔
      shortcutPrefixCorrection (m - j) a ≤ τ - shortcutPrefixCorrection j n := by
  have hsplit := shortcutPrefixCorrection_add j (m - j) n
  rw [Nat.add_sub_of_le hj, ha] at hsplit
  rw [hsplit, le_sub_iff_add_le, add_comm]

/-- For a finite sample, the low-correction count is controlled by the number
of uncertified sources and a setwise bound on the actual landing labels.
The optional time records the certified crossing chosen for each source.
The function `cost` is any lower bound on the incoming correction at that label. -/
theorem shortcut_budgetCount_le_of_certified_odd_landings
    (S : Finset ℕ) (clock : ℕ → Option ℕ) (cost : ℕ → ℝ)
    {R H m : ℕ} (hHm : H ≤ m) {τ E A B : ℝ}
    (hcert : ∀ n ∈ S, ∀ j, clock n = some j →
      j ≤ H ∧ shortcutStep^[j] n ≤ R ∧ Odd (shortcutStep^[j] n) ∧
        cost (shortcutStep^[j] n) ≤ shortcutPrefixCorrection j n)
    (hfail : ((S.filter (fun n => clock n = none)).card : ℝ) ≤ E)
    (hland : ∀ L : Finset ℕ, (∀ a ∈ L, a ≤ R ∧ Odd a) →
      ((S.filter (fun n => ∃ j, clock n = some j ∧ shortcutStep^[j] n ∈ L)).card : ℝ)
        ≤ A * L.card + B) :
    let L := (range (R + 1)).filter (fun a =>
      Odd a ∧ shortcutPrefixCorrection (m - H) a ≤ τ - cost a)
    ((S.filter (fun n => shortcutPrefixCorrection m n ≤ τ)).card : ℝ)
      ≤ E + (A * L.card + B) := by
  classical
  let L := (range (R + 1)).filter (fun a =>
    Odd a ∧ shortcutPrefixCorrection (m - H) a ≤ τ - cost a)
  let U := S.filter (fun n => clock n = none)
  let V := S.filter (fun n => ∃ j, clock n = some j ∧ shortcutStep^[j] n ∈ L)
  have hL : ∀ a ∈ L, a ≤ R ∧ Odd a := by
    intro a ha
    have hm := mem_filter.mp ha
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hm.1), hm.2.1⟩
  have hsub : S.filter (fun n => shortcutPrefixCorrection m n ≤ τ) ⊆ U ∪ V := by
    intro n hn
    obtain ⟨hS, hbudget⟩ := mem_filter.mp hn
    apply mem_union.mpr
    cases ht : clock n with
    | none => exact Or.inl (mem_filter.mpr ⟨hS, ht⟩)
    | some j =>
      obtain ⟨hjH, hR, hodd, hcost⟩ := hcert n hS j ht
      have hjm := hjH.trans hHm
      have hrest := (shortcutPrefixCorrection_le_iff_of_landing hjm rfl τ).mp hbudget
      have hmono : shortcutPrefixCorrection (m - H) (shortcutStep^[j] n) ≤
          shortcutPrefixCorrection (m - j) (shortcutStep^[j] n) :=
        shortcutPrefixCorrection_mono (Nat.sub_le_sub_left hjH m)
      have hLmem : shortcutStep^[j] n ∈ L :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hR), hodd,
          (hmono.trans hrest).trans (sub_le_sub_left hcost τ)⟩
      exact Or.inr (mem_filter.mpr ⟨hS, j, ht, hLmem⟩)
  change ((S.filter (fun n => shortcutPrefixCorrection m n ≤ τ)).card : ℝ) ≤
    E + (A * L.card + B)
  calc
    _ ≤ ((U ∪ V).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (U.card : ℝ) + V.card := by exact_mod_cast card_union_le U V
    _ ≤ _ := add_le_add hfail (hland L hL)

#print axioms shortcutPrefixCorrection_le_iff_of_landing
#print axioms shortcut_budgetCount_le_of_certified_odd_landings

end CollatzConjecture
