import Collatz.Community.Ledger.AbstractListTransfer
import Collatz.Community.Ledger.WalletResidue532
import Collatz.Community.Ledger.WalletWindowLists532

namespace CollatzConjecture.WalletSparseWindowCriterion532

open AbstractListTransfer (BottomIdx ListD listW wallet_list_iff)
open TriplingNineStackedThree (Bottom)
open WalletFiveEqualRank (Q)
open WalletUnifiedResidual (Residual V)
open WalletWindowLists532 (PairedWindow SinglePaths)

/-- A single list choice for all predicates and clocks, and the corresponding
first-requester criterion for `ReachesOne` at each wallet clock. -/
abbrev Conclusion (H : ℕ → ℕ) : Prop :=
  ∃ L : ℕ → List ℕ,
    (∀ B, ¬ (0 < B ∧ Bottom B) → L B = []) ∧
    (∀ B, (L B).length ≤ 28) ∧
    (∀ B c, c ∈ L B → c % 576 = 532 ∧ 35 * H B < c ∧ c ≤ 2^49 * H B) ∧
    (∀ B, 0 < B → Bottom B → ∀ P : ℕ → Prop,
      (∀ n, P n ↔ P (shortcutStep n)) → (∀ c ∈ L B, Q P c) → Q P B) ∧
    (∀ d, ListD BottomIdx L d ↔ ∃ B, d ∈ L B) ∧
    ∀ J : ℕ → ℕ,
      (∀ n, 0 < n → ReachesOne n) ↔
      ∀ d, ListD BottomIdx L d → Residual J d →
        TriplingAgreementBelowWith (listW BottomIdx L (V J)) ReachesOne d → Q ReachesOne d

private theorem bottom_unit {B : ℕ} (h : Bottom B) : B % 9 = 1 := by
  rcases h with h | h | h <;> omega

private theorem call_unit {c : ℕ} (h : c % 576 = 532) : 0 < c ∧ c % 9 = 1 := by
  constructor <;> omega

private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
  (reachesOne_iff_shortcut x).trans
    ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)

/-- Instantiate the wallet transfer from paired-window and single-path
certificate interfaces. -/
theorem exists_criterion_of_window_paths (window : PairedWindow Bottom) (paths : SinglePaths)
    (H : ℕ → ℕ) (hH : ∀ B, 0 < B → Bottom B → B ≤ H B) : Conclusion H :=
  let ⟨L, empty, length, located, solve⟩ := WalletWindowLists532.exists_lists window paths H hH
  ⟨L, empty, length, located, solve,
    fun _ => ⟨
      fun ⟨B, _, hc⟩ => ⟨B, hc⟩,
      fun ⟨B, hc⟩ =>
        let good : 0 < B ∧ Bottom B := Classical.byContradiction fun h => by
          simp only [empty B h, List.mem_nil_iff] at hc
        ⟨B, ⟨good.1, bottom_unit good.2, good.2⟩, hc⟩⟩,
    fun J =>
      let atNewRank := wallet_list_iff J reaches_invariant L
        (fun B h => solve B h.1 h.2.2 ReachesOne reaches_invariant)
        (fun B _ c hc => call_unit (located B c hc).1)
        (fun _ ⟨B, _, hc⟩ hres _ =>
          WalletResidue532.nonresidual J reaches_invariant (located B _ hc).1 hres)
      (WalletUnifiedResidual.collatz_iff J).trans
        ((WalletUnifiedResidual.criterion J reaches_invariant).symm.trans atNewRank)⟩

#print axioms exists_criterion_of_window_paths

end CollatzConjecture.WalletSparseWindowCriterion532
