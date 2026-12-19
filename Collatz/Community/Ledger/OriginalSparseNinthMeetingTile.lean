import Collatz.Community.Ledger.OriginalSparseResidualMeetingTiles

/-! # A ninth original Sparse meeting tile (part lean-cc5707c57b51)

* `buyer v = 51450 + 131072 v` (`131072 = 2^17`). `meeting`: for every `v`,
  `T^17 (buyer v) = 2576 + 6561 v = T^17 (9 buyer v - 1)`.
* `Covered b`: `b` lies in one of the eight accepted tiles
  (`OriginalSparseResidualMeetingTiles.Covered`) or on the new progression.
* `genuine`: `4638970 = buyer 35` is the parent at `t = 131` of the original request ray
  `⟨21735, 13824, 55018, 34992⟩`. It is in the original `S` and in `Residual4`, and outside
  the eight accepted tiles.
* `collatz_iff_remaining`: the original meeting criterion, keeping positivity, `S` and
  `Residual4`, with only the union of the nine tiles excluded.

No claim about `ForwardPaid`, cofinality or closure. -/

namespace CollatzConjecture.OriginalSparseNinthMeetingTile

open Function TriplingOneFamilySparseRequests
open TriplingFullHorizonResidual (Residual4)

set_option maxRecDepth 100000

/-- The new physical buyer progression. -/
def buyer (v : ℕ) : ℕ := 51450 + 131072 * v

/-- The eight accepted tiles together with the new progression. -/
def Covered (b : ℕ) : Prop :=
  OriginalSparseResidualMeetingTiles.Covered b ∨ ∃ v, b = buyer v

theorem meeting (v : ℕ) :
    shortcutStep^[17] (buyer v)=2576+6561*v ∧
    shortcutStep^[17] (9*buyer v-1)=2576+6561*v := by
  have lo : buyer v = 51450 + 2^17 * v := by
    show 51450 + 131072 * v = 51450 + 2^17 * v
    norm_num
  have hi : 9 * buyer v - 1 = 463049 + 2^17 * (9 * v) := by
    have e : 9 * buyer v - 1 = 463049 + 131072 * (9 * v) := by
      unfold buyer
      omega
    rw [e]
    norm_num
  have a : shortcutStep^[17] 51450 = 2576 := by decide +kernel
  have b : shortcutSlope 17 51450 = 6561 := by decide +kernel
  have c : shortcutStep^[17] 463049 = 2576 := by decide +kernel
  have d : shortcutSlope 17 463049 = 729 := by decide +kernel
  constructor
  · rw [lo, shortcutIterate_add_pow, a, b]
  · rw [hi, shortcutIterate_add_pow, c, d]
    ring

private def fourRay : RequestRay := ⟨21735,13824,55018,34992⟩

private theorem four_member : fourRay ∈ TriplingMersenneSupport.paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨TriplingMersenneSupport.chunks[0]!, ?_, ?_⟩
  · exact List.mem_of_getElem? (show TriplingMersenneSupport.chunks[0]? =
      some (TriplingMersenneSupport.chunks[0]!) by decide +kernel)
  · decide +kernel

private theorem not_old : ¬OriginalSparseResidualMeetingTiles.Covered 4638970 := by
  have small : ∀ p ∈ OriginalSparseResidualMeetingTiles.tiles, p.1 < 196609 ∧ 35 ≤ p.2 := by
    decide +kernel
  rintro ⟨p, mem, t, addr⟩
  obtain ⟨lt, clock⟩ := small p mem
  have big : 2^35 ≤ 2^p.2 := Nat.pow_le_pow_right (by decide) clock
  rcases t with _ | t
  · omega
  · have : 2^p.2 ≤ 2^p.2 * (t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (2:ℕ)^35 = 34359738368 := by norm_num
    omega

set_option maxHeartbeats 0 in
private theorem residual : Residual4 4638970 := by
  show TriplingFullHorizonResidual.test4 (4638970/144) = false
  decide +kernel

theorem genuine :
    Covered 4638970 ∧ TriplingMersenneSupport.S 4638970 ∧ Residual4 4638970 ∧
    ¬OriginalSparseResidualMeetingTiles.Covered 4638970 := by
  refine ⟨Or.inr ⟨35, rfl⟩, ?_, residual, not_old⟩
  have h := sparse_of_request (fuel := Nat.size) four_member (t := 131) (by decide)
    (by decide) (by decide +kernel)
  exact h

theorem collatz_iff_remaining :
    (∀ n, 0<n → ReachesOne n) ↔
    (∀ b, 0<b → TriplingMersenneSupport.S b → Residual4 b → ¬Covered b →
      OriginalWalletGraph.Meet b (9*b-1)) := by
  rw [OriginalSparseResidualMeetingTiles.collatz_iff_remaining]
  constructor
  · intro old b pos sp res off
    exact old b pos sp res (fun h => off (Or.inl h))
  · intro rest b pos sp res off
    by_cases hit : ∃ v, b = buyer v
    · obtain ⟨v, rfl⟩ := hit
      obtain ⟨lo, hi⟩ := meeting v
      exact ⟨17, 17, lo.trans hi.symm⟩
    · exact rest b pos sp res (fun h => h.elim off hit)

#print axioms meeting
#print axioms genuine
#print axioms collatz_iff_remaining
end CollatzConjecture.OriginalSparseNinthMeetingTile
