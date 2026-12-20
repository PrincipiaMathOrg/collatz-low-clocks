import Collatz.Community.Ledger.ForwardLinkOnEGFourMerge
import Collatz.Community.Ledger.ForwardLinkOnEGFourBranches

/-!
# Merge and branches on `E_G ∩ 4ℕ`: one smallest reduction, and what share-to-`10^6` measures

Combines `ForwardLinkOnEGFourMerge` (@DreamingOfClouds) with @deusalter's
`ForwardLinkOnEGFourBranches`.

* `mergeFour_anyBranch`: `MergeFour w → AnyBranchTransferFour w`. The `(6, R)` merge family is
  deusalter's first branch `⟨5, 13, 27, 11, 6, 1⟩` with the upper clock `t = k`.
* `EG4OffBranches_sub_merge`: so `EG4OffBranches ⊆ EG4OffMerge`, and
  `collatz_iff_link_on_EG_four_off_merge_branches` is the combined statement; its residual is
  exactly `EG4OffBranches`, the single smallest reduction in the chain.
* `anyBranch_cycle_68`: `68 ∈ E_G ∩ 4ℕ` lies in `AnyBranchTransferFour` through the branch
  `⟨29, 17, 9 * 2^24, 5, 29, 24⟩` at `q = 0`. Its lower arms meet only in the `1, 2` cycle
  (`T^29 271 = T^24 79 = 1`) and its upper arms meet only in the cycle at lag 5. Because `d` is
  free and the upper meeting has no slope (odd-count) condition, every `w ∈ E_G ∩ 4ℕ` with
  `20 < w ≤ 10^6` admits such a cycle branch with helper `g = 20` (checked in exact integers),
  so the share of `E_G ∩ 4ℕ` removed up to `10^6` does not measure structure here.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourMergeBranches

open ForwardLinkOnEG ForwardLinkOnEGFourShadows ForwardLinkOnEGFourMerge
  ForwardLinkOnEGFourBranches

private theorem s_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep_eq_fast]; unfold fastStep; rw [if_neg (by omega)]

/-- The `(6, R)` merge family is a same-lag match of deusalter's branch `⟨5, 13, 27, 11, 6, 1⟩`. -/
theorem mergeFour_anyBranch {w : ℕ} (h : MergeFour w) : AnyBranchTransferFour w := by
  obtain ⟨hw, k, hk, -⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t, w = 128 * t + 52 := ⟨w / 128, by omega⟩
  have hw4 : (128 * t + 52) / 4 = 32 * t + 13 := by omega
  rw [hw4] at hk
  refine ⟨⟨5, 13, 27, 11, 6, 1⟩, branches9_valid _ (by simp [branches9]), t, k, by ring, ?_⟩
  show shortcutStep^[k + 5] (8 * (4 * (2 ^ 5 * t + 13)) - 1) =
    shortcutStep^[k] (8 * (4 * (27 * t + 11)) - 1)
  have e1 : 8 * (4 * (2 ^ 5 * t + 13)) - 1 = 1024 * t + 415 := by
    rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; omega
  have e2 : 8 * (4 * (27 * t + 11)) - 1 = 27 * (32 * t + 13) := by omega
  have a1 : shortcutStep (1024 * t + 415) = 1536 * t + 623 := by rw [s_odd (by omega)]; omega
  have a2 : shortcutStep (1536 * t + 623) = 2304 * t + 935 := by rw [s_odd (by omega)]; omega
  have a3 : shortcutStep (2304 * t + 935) = 3456 * t + 1403 := by rw [s_odd (by omega)]; omega
  have a4 : shortcutStep (3456 * t + 1403) = 5184 * t + 2105 := by rw [s_odd (by omega)]; omega
  have a5 : shortcutStep (5184 * t + 2105) = 243 * (32 * t + 13) - 1 := by
    rw [s_odd (by omega)]; omega
  have u5 : shortcutStep^[5] (1024 * t + 415) = 243 * (32 * t + 13) - 1 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [a1, a2, a3, a4, a5]
  rw [e1, e2, Function.iterate_add_apply, u5]
  exact hk.symm

theorem EG4OffBranches_sub_merge {w : ℕ} (h : EG4OffBranches w) : EG4OffMerge w :=
  ⟨h.1, fun hm => h.2.2 (mergeFour_anyBranch hm)⟩

/-- **Combined statement** (merge ∪ branches): Collatz ⇔ the link on `EG4OffBranches ∩ EG4OffMerge`,
which equals `EG4OffBranches`. -/
theorem collatz_iff_link_on_EG_four_off_merge_branches :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, (EG4OffBranches w ∧ EG4OffMerge w) → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  rw [collatz_iff_link_on_EG_four_off_branches]
  exact ⟨fun H w hw => H w hw.1, fun H w hw => H w ⟨hw, EG4OffBranches_sub_merge hw⟩⟩

/-! ### A cycle branch: `68 ∈ E_G ∩ 4ℕ` removed by `AnyBranchTransferFour` through the `1, 2` cycle -/

private theorem step_chain' {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem wit_L : fastStep^[85] 271 = 1 := by
  have c10 : fastStep^[10] 271 = 65 := rfl
  have c20 : fastStep^[20] 271 = 17 := step_chain' rfl c10 (show fastStep^[10] 65 = 17 from rfl)
  have c30 : fastStep^[30] 271 = 2 := step_chain' rfl c20 (show fastStep^[10] 17 = 2 from rfl)
  have c40 : fastStep^[40] 271 = 2 := step_chain' rfl c30 (show fastStep^[10] 2 = 2 from rfl)
  have c50 : fastStep^[50] 271 = 2 := step_chain' rfl c40 (show fastStep^[10] 2 = 2 from rfl)
  have c60 : fastStep^[60] 271 = 2 := step_chain' rfl c50 (show fastStep^[10] 2 = 2 from rfl)
  have c70 : fastStep^[70] 271 = 2 := step_chain' rfl c60 (show fastStep^[10] 2 = 2 from rfl)
  have c80 : fastStep^[80] 271 = 2 := step_chain' rfl c70 (show fastStep^[10] 2 = 2 from rfl)
  have c85 : fastStep^[85] 271 = 1 := step_chain' rfl c80 (show fastStep^[5] 2 = 1 from rfl)
  exact c85

private theorem wit_U : fastStep^[86] 543 = 2 := by
  have c10 : fastStep^[10] 543 = 1162 := rfl
  have c20 : fastStep^[20] 543 = 31 := step_chain' rfl c10 (show fastStep^[10] 1162 = 31 from rfl)
  have c30 : fastStep^[30] 543 = 206 := step_chain' rfl c20 (show fastStep^[10] 31 = 206 from rfl)
  have c40 : fastStep^[40] 543 = 445 := step_chain' rfl c30 (show fastStep^[10] 206 = 445 from rfl)
  have c50 : fastStep^[50] 543 = 319 := step_chain' rfl c40 (show fastStep^[10] 445 = 319 from rfl)
  have c60 : fastStep^[60] 543 = 2051 := step_chain' rfl c50 (show fastStep^[10] 319 = 2051 from rfl)
  have c70 : fastStep^[70] 543 = 488 := step_chain' rfl c60 (show fastStep^[10] 2051 = 488 from rfl)
  have c80 : fastStep^[80] 543 = 40 := step_chain' rfl c70 (show fastStep^[10] 488 = 40 from rfl)
  have c86 : fastStep^[86] 543 = 2 := step_chain' rfl c80 (show fastStep^[6] 40 = 2 from rfl)
  exact c86

private theorem wit_G : fastStep^[81] 159 = 2 := by
  have c10 : fastStep^[10] 159 = 3077 := rfl
  have c20 : fastStep^[20] 159 = 244 := step_chain' rfl c10 (show fastStep^[10] 3077 = 244 from rfl)
  have c30 : fastStep^[30] 159 = 20 := step_chain' rfl c20 (show fastStep^[10] 244 = 20 from rfl)
  have c40 : fastStep^[40] 159 = 1 := step_chain' rfl c30 (show fastStep^[10] 20 = 1 from rfl)
  have c50 : fastStep^[50] 159 = 1 := step_chain' rfl c40 (show fastStep^[10] 1 = 1 from rfl)
  have c60 : fastStep^[60] 159 = 1 := step_chain' rfl c50 (show fastStep^[10] 1 = 1 from rfl)
  have c70 : fastStep^[70] 159 = 1 := step_chain' rfl c60 (show fastStep^[10] 1 = 1 from rfl)
  have c80 : fastStep^[80] 159 = 1 := step_chain' rfl c70 (show fastStep^[10] 1 = 1 from rfl)
  have c81 : fastStep^[81] 159 = 2 := step_chain' rfl c80 (show fastStep^[1] 1 = 2 from rfl)
  exact c81

theorem anyBranch_cycle_68 : EG 68 ∧ 4 ∣ 68 ∧ AnyBranchTransferFour 68 := by
  refine ⟨?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 17, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 85) wit_L wit_U
  · refine ⟨⟨29, 17, 150994944, 5, 29, 24⟩, by decide, 0, 81, by norm_num, ?_⟩
    show shortcutStep^[81 + 5] (8 * (4 * (2 ^ 29 * 0 + 17)) - 1) =
      shortcutStep^[81] (8 * (4 * (150994944 * 0 + 5)) - 1)
    rw [show 8 * (4 * (2 ^ 29 * 0 + 17)) - 1 = 543 by norm_num,
      show 8 * (4 * (150994944 * 0 + 5)) - 1 = 159 by norm_num,
      iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
    exact wit_U.trans wit_G.symm

end CollatzConjecture.ForwardLinkOnEGFourMergeBranches
