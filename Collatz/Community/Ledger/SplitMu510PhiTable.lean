import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiDictionary
import Collatz.Community.Ledger.SplitMu510PhiIndexShard0
import Collatz.Community.Ledger.SplitMu510PhiIndexShard1
import Collatz.Community.Ledger.SplitMu510PhiIndexShard2
import Collatz.Community.Ledger.SplitMu510PhiIndexShard3
import Collatz.Community.Ledger.SplitMu510PhiIndexShard4
import Collatz.Community.Ledger.SplitMu510PhiIndexShard5
import Collatz.Community.Ledger.SplitMu510PhiIndexShard6
import Collatz.Community.Ledger.SplitMu510PhiIndexShard7
import Collatz.Community.Ledger.SplitMu510PhiIndexShard8
import Collatz.Community.Ledger.SplitMu510PhiIndexShard9
import Collatz.Community.Ledger.SplitMu510PhiIndexShard10
import Collatz.Community.Ledger.SplitMu510PhiIndexShard11
import Collatz.Community.Ledger.SplitMu510PhiIndexShard12
import Collatz.Community.Ledger.SplitMu510PhiIndexShard13
import Collatz.Community.Ledger.SplitMu510PhiIndexShard14
import Collatz.Community.Ledger.SplitMu510PhiIndexShard15
import Collatz.Community.Ledger.SplitMu510PhiIndexAssembly
import Collatz.Community.Ledger.SplitMu510PhiBridges
import Collatz.Community.Ledger.SplitMu510Telescope

/-!
[lean-g] Stage of lean-647421c29819: concrete Phi table function.
phiBin b is the landed dictionary value (grid /200) at the landed
RLE-expanded index for bin b, with default 0 outside the table.
This discharges the telescope hphi hypothesis concretely
(interface gap n-86dbc11edc item: phi i in table).
It does NOT establish coverage, the return-to-index map,
per-return identification, Gamma, or persistence.
-/

namespace CollatzConjecture.SplitMu510PhiTable

open CollatzConjecture.SplitMu510RleExpand

/-- All landed Phi index runs, shards 0-15 concatenated. -/
def allRuns : List (ℕ × ℕ) :=
  CollatzConjecture.SplitMu510PhiIndexShard0.phiIndexRuns0 ++
  CollatzConjecture.SplitMu510PhiIndexShard1.phiIndexRuns1 ++
  CollatzConjecture.SplitMu510PhiIndexShard2.phiIndexRuns2 ++
  CollatzConjecture.SplitMu510PhiIndexShard3.phiIndexRuns3 ++
  CollatzConjecture.SplitMu510PhiIndexShard4.phiIndexRuns4 ++
  CollatzConjecture.SplitMu510PhiIndexShard5.phiIndexRuns5 ++
  CollatzConjecture.SplitMu510PhiIndexShard6.phiIndexRuns6 ++
  CollatzConjecture.SplitMu510PhiIndexShard7.phiIndexRuns7 ++
  CollatzConjecture.SplitMu510PhiIndexShard8.phiIndexRuns8 ++
  CollatzConjecture.SplitMu510PhiIndexShard9.phiIndexRuns9 ++
  CollatzConjecture.SplitMu510PhiIndexShard10.phiIndexRuns10 ++
  CollatzConjecture.SplitMu510PhiIndexShard11.phiIndexRuns11 ++
  CollatzConjecture.SplitMu510PhiIndexShard12.phiIndexRuns12 ++
  CollatzConjecture.SplitMu510PhiIndexShard13.phiIndexRuns13 ++
  CollatzConjecture.SplitMu510PhiIndexShard14.phiIndexRuns14 ++
  CollatzConjecture.SplitMu510PhiIndexShard15.phiIndexRuns15

/-- Expanded dictionary-index list, one entry per bin. -/
def phiIndexList : List ℕ := expandRuns allRuns

/-- Concrete Phi value at bin b: dictionary grid value /200,
    default 0 if b or its index is outside the landed table. -/
def phiBin (b : ℕ) : ℚ :=
  ((phiIndexList[b]?.bind fun i =>
    CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?).getD 0 : ℚ) / 200

theorem phiIndexList_length : phiIndexList.length = 66827 := by
  unfold phiIndexList allRuns
  rw [length_expandRuns]
  simp only [List.map_append, List.sum_append]
  have h := CollatzConjecture.SplitMu510PhiIndexAssembly.phiIndex_total
  omega

theorem phiBin_bounds (b : ℕ) :
    -168650 / 10000 ≤ phiBin b ∧ phiBin b ≤ 93600 / 10000 := by
  unfold phiBin
  cases h : phiIndexList[b]?.bind (fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) with
  | none =>
      simp only [Option.getD_none]
      norm_num
  | some g =>
      simp only [Option.getD_some]
      cases hi : phiIndexList[b]? with
      | none => simp [hi] at h
      | some i =>
          simp only [hi, Option.bind_some] at h
          have hg := h
          obtain ⟨h1, h2⟩ :=
            CollatzConjecture.SplitMu510DictLookup.get?_div_bounds
              CollatzConjecture.SplitMu510PhiDictionary.phiGridDict_bounds hg
          constructor <;> linarith

/-- Telescope with the concrete table: the hphi hypothesis of
    SplitMu510Telescope.telescope_le is discharged by phiBin_bounds.
    The per-return hypothesis hstep (score/S/land identification and
    coverage) remains exactly the open instantiation obligation. -/
theorem telescope_phiBin {k : ℕ} (score S : ℕ → ℝ) (idx : ℕ → ℕ)
    (hstep : ∀ i, i < k →
      score i + (51 / 100) * S i ≤
        (phiBin (idx i) : ℝ) - (phiBin (idx (i + 1)) : ℝ)) :
    (∑ i ∈ Finset.range k, (score i + (51 / 100) * S i)) ≤ 1049 / 40 := by
  apply CollatzConjecture.SplitMu510Telescope.telescope_le score S
    (fun i => (phiBin (idx i) : ℝ)) hstep
  intro i
  obtain ⟨h1, h2⟩ := phiBin_bounds (idx i)
  constructor
  · exact_mod_cast h1
  · have h2' : (phiBin (idx i) : ℝ) ≤ ((93600 / 10000 : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    exact h2'

end CollatzConjecture.SplitMu510PhiTable
