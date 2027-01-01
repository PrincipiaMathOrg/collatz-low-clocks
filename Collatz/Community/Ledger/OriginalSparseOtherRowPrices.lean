import Collatz.Community.Ledger.OriginalSparseSourceWalletExtension
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks0
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks1
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks2
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks3
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks4
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks5
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks6
import Collatz.Community.Ledger.OriginalSparseOtherPriceChunks7

/-! # Ordinary predecessors extend the saturated original source wallets: assembly

Part lean-2376951398c9 (note n-57d4c4317c). This module discharges the two numeric inputs of
`OriginalSparseSourceWalletExtension`:

* `sharp_rows : SharpAffineRows`, from the landed sharp affine bound
  `OriginalSparseSharpSourcePrice.paper_affine_bound` (n-b6d2f130d0; not re-proved here);
* `other_rows : OtherRowPrices`: every paper row other than rows 18717 and 18808 has
  `parentBase ≤ 185000 * sourceBase` and `parentStride ≤ 185000 * sourceStride`, from the
  295 kernel chunk checks in `OriginalSparseOtherPriceChunks0` … `7` (largest other ratios
  `34527865765258/187537179 = 184112.110…` and `134217728/729 = 184112.109…`, row 18715).

Hence, with no hypotheses: at every live occurrence on the ternary refinement of row 18717
(`t = 960+6561u`, source `n = 103309601563+705277476864u`) the unpriced source `n` is paid
under the original `Below` at `B = 196608n+212362` through its smaller ordinary predecessor, and
every positive `x ≤ n+42974208-1` has `P x ↔ P 1` (`extended_interval18717`); on row 18808
(`t = 331+2187u`, `n = 428633728795+2821109907456u`) the same holds through
`x ≤ n+64521216-1` (`extended_interval18808`). The incidence-only wallet ends at `n-1` on both
families, and both families are cofinal (`cofinal_extended18717`, `cofinal_extended18808`). -/

namespace CollatzConjecture.OriginalSparseOtherRowPrices

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds (decodeChunk)
open OriginalSparseOtherPriceCheck (otherOK otherChunk otherAt)
open OriginalSparseSourceWalletExtension
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (SourceWallet UnpricedSource)
open OneFamilyChainEndToEnd (V)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem chunk_count : chunks.length = 295 := by decide +kernel

private theorem all_checked (i : Fin 295) : otherAt i.val = true := by
  have range := i.isLt
  by_cases within0 : i.val < 37
  · simpa only [Nat.zero_add] using OriginalSparseOtherPriceChunks0.checked ⟨i.val, within0⟩
  by_cases within1 : i.val < 74
  · let j : Fin 37 := ⟨i.val-37, by omega⟩
    have index : 37+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks1.checked j
  by_cases within2 : i.val < 111
  · let j : Fin 37 := ⟨i.val-74, by omega⟩
    have index : 74+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks2.checked j
  by_cases within3 : i.val < 148
  · let j : Fin 37 := ⟨i.val-111, by omega⟩
    have index : 111+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks3.checked j
  by_cases within4 : i.val < 185
  · let j : Fin 37 := ⟨i.val-148, by omega⟩
    have index : 148+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks4.checked j
  by_cases within5 : i.val < 222
  · let j : Fin 37 := ⟨i.val-185, by omega⟩
    have index : 185+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks5.checked j
  by_cases within6 : i.val < 259
  · let j : Fin 37 := ⟨i.val-222, by omega⟩
    have index : 222+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks6.checked j
  · let j : Fin 36 := ⟨i.val-259, by omega⟩
    have index : 259+j.val = i.val := by dsimp [j]; omega
    simpa only [index] using OriginalSparseOtherPriceChunks7.checked j

private theorem paper_checked : paperRequests.all otherOK = true := by
  have checkedChunks : chunks.all otherChunk = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < 295 := by simpa only [chunk_count] using hi
    have checked := all_checked ⟨i, small⟩
    change otherChunk (chunks[i]!) = true at checked
    rw [getElem!_pos chunks i hi, eq] at checked
    exact checked
  change (initialRequests ++ chunks.flatMap decodeChunk).all otherOK = true
  rw [List.all_append, List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checkedChunks⟩

/-- **The 185000 price bound off the two sharp rows**, on the exact paper table. -/
theorem other_rows : OtherRowPrices := by
  intro r mem h1 h2
  have h := List.all_eq_true.mp paper_checked r mem
  simp only [otherOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

/-- The coefficient form of the landed sharp affine bound `paper_affine_bound`. -/
theorem sharp_rows : SharpAffineRows := by
  intro r mem
  have base := OriginalSparseSharpSourcePrice.paper_affine_bound mem 0
  have far := OriginalSparseSharpSourcePrice.paper_affine_bound mem (196608*r.sourceBase + 212363)
  simp only [parent, source, Nat.mul_zero, Nat.add_zero] at base far
  refine ⟨base, ?_⟩
  by_contra steep
  have steep' : 196608*r.sourceStride + 1 ≤ r.parentStride := by omega
  have key := Nat.mul_le_mul_right (196608*r.sourceBase + 212363) steep'
  nlinarith [far, key]

/-- **Row 18717: the unpriced source is paid.** At every live occurrence on the refinement,
`P n ↔ P 1` under the original `Below` at `B`, through `T^25 y = n` with `0 < y < n`. -/
theorem source_paid18717 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18717 (cofactor18717 u))) :
    P (source18717 u) ↔ P 1 :=
  payable18717 sharp_rows hp live below

/-- **Row 18808: the unpriced source is paid.** -/
theorem source_paid18808 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18808 (cofactor18808 u))) :
    P (source18808 u) ↔ P 1 :=
  payable18808 sharp_rows hp live below

/-- **Row 18717: the extended interval.** At every live occurrence on the refinement, every
positive `x ≤ n + 42974208 - 1` has `P x ↔ P 1` under the original `Below` at `B`. -/
theorem extended_interval18717 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18717 (cofactor18717 u))) :
    ∀ x, 0 < x → x ≤ source18717 u + 42974208 - 1 → (P x ↔ P 1) :=
  extended18717 sharp_rows other_rows hp live below

/-- **Row 18808: the extended interval.** At every live occurrence on the refinement, every
positive `x ≤ n + 64521216 - 1` has `P x ↔ P 1` under the original `Below` at `B`. -/
theorem extended_interval18808 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18808 (cofactor18808 u))) :
    ∀ x, 0 < x → x ≤ source18808 u + 64521216 - 1 → (P x ↔ P 1) :=
  extended18808 sharp_rows other_rows hp live below

/-- **Cofinal statement on row 18717.** Above every `K` there is a live occurrence whose parent
`B = 196608n+212362` is in `S`, whose incidence-only wallet ends exactly at `n-1`, and at which
every positive `x ≤ n+42974208-1` has the label of `1` under the original `Below` at `B`. -/
theorem cofinal_extended18717 (K : ℕ) : ∃ u, K < source18717 u ∧
    parent row18717 (cofactor18717 u) = 196608*source18717 u + 212362 ∧
    Sparse (parent row18717 (cofactor18717 u)) ∧
    SourceWallet (parent row18717 (cofactor18717 u)) (source18717 u - 1) ∧
    ¬ SourceWallet (parent row18717 (cofactor18717 u)) (source18717 u) ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (parent row18717 (cofactor18717 u)) →
      ∀ x, 0 < x → x ≤ source18717 u + 42974208 - 1 → (P x ↔ P 1) := by
  obtain ⟨u, hK, live⟩ := cofinal_live18717 K
  obtain ⟨hB, sB, _⟩ := occurrence18717 live
  obtain ⟨w1, w2⟩ := saturated18717 sharp_rows live
  exact ⟨u, hK, hB, sB, w1, w2, fun _ hp below => extended_interval18717 hp live below⟩

/-- **Cofinal statement on row 18808**, with the interval through `n+64521216-1`. -/
theorem cofinal_extended18808 (K : ℕ) : ∃ u, K < source18808 u ∧
    parent row18808 (cofactor18808 u) = 196608*source18808 u + 212362 ∧
    Sparse (parent row18808 (cofactor18808 u)) ∧
    SourceWallet (parent row18808 (cofactor18808 u)) (source18808 u - 1) ∧
    ¬ SourceWallet (parent row18808 (cofactor18808 u)) (source18808 u) ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (parent row18808 (cofactor18808 u)) →
      ∀ x, 0 < x → x ≤ source18808 u + 64521216 - 1 → (P x ↔ P 1) := by
  obtain ⟨u, hK, live⟩ := cofinal_live18808 K
  obtain ⟨hB, sB, _⟩ := occurrence18808 live
  obtain ⟨w1, w2⟩ := saturated18808 sharp_rows live
  exact ⟨u, hK, hB, sB, w1, w2, fun _ hp below => extended_interval18808 hp live below⟩

/-- **Paired visits give literal Step on row 18717.** If every parent in `F` is the parent of a
live occurrence on the refinement and both of its arms reach the extended interval
`[1, n+42974208-1]` by ordinary shortcut iterates, then `StepOn F` at the original rank; such an
`F` can be removed with `OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except` and
`collatz_iff_band_except`. -/
theorem stepOn_of_extended_visits18717 {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B → ∃ u,
      drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false ∧
      B = parent row18717 (cofactor18717 u) ∧
      (∃ j, 0 < shortcutStep^[j] B ∧ shortcutStep^[j] B ≤ source18717 u + 42974208 - 1) ∧
      (∃ k, 0 < shortcutStep^[k] (9*B-1) ∧
        shortcutStep^[k] (9*B-1) ≤ source18717 u + 42974208 - 1)) :
    OneFamilyResidual.StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨u, live, rfl, ⟨j, pj, lj⟩, ⟨k, pk, lk⟩⟩ := paths B pB sB mem
  have low := (OneFamilyChainEndToEnd.label_iterate hp j _).trans
    (extended_interval18717 hp live below _ pj lj)
  have high := (OneFamilyChainEndToEnd.label_iterate hp k _).trans
    (extended_interval18717 hp live below _ pk lk)
  exact low.trans high.symm

/-- **Paired visits give literal Step on row 18808**, through `[1, n+64521216-1]`. -/
theorem stepOn_of_extended_visits18808 {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B → ∃ u,
      drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false ∧
      B = parent row18808 (cofactor18808 u) ∧
      (∃ j, 0 < shortcutStep^[j] B ∧ shortcutStep^[j] B ≤ source18808 u + 64521216 - 1) ∧
      (∃ k, 0 < shortcutStep^[k] (9*B-1) ∧
        shortcutStep^[k] (9*B-1) ≤ source18808 u + 64521216 - 1)) :
    OneFamilyResidual.StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨u, live, rfl, ⟨j, pj, lj⟩, ⟨k, pk, lk⟩⟩ := paths B pB sB mem
  have low := (OneFamilyChainEndToEnd.label_iterate hp j _).trans
    (extended_interval18808 hp live below _ pj lj)
  have high := (OneFamilyChainEndToEnd.label_iterate hp k _).trans
    (extended_interval18808 hp live below _ pk lk)
  exact low.trans high.symm

#print axioms other_rows
#print axioms sharp_rows
#print axioms source_paid18717
#print axioms source_paid18808
#print axioms extended_interval18717
#print axioms extended_interval18808
#print axioms cofinal_extended18717
#print axioms cofinal_extended18808
#print axioms stepOn_of_extended_visits18717
#print axioms stepOn_of_extended_visits18808

end CollatzConjecture.OriginalSparseOtherRowPrices
