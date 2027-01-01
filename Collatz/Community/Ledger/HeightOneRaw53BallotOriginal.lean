import Collatz.Community.Ledger.HeightOneRaw53BallotCount
import Collatz.Community.Ledger.HeightOnePermanentOriginalBuyers

namespace CollatzConjecture.HeightOneRaw53BallotOriginal

open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)
open HeightOneRaw53BallotCount (survivors lowerSet upperSet)
open FullHorizonOccupancy (prefixPass)

theorem original {q : Row} (hq : q ∈ rows) (s h : Row → ℕ) {t : ℕ}
    (ht : t < 2^50000) (exception_free : t ∉ survivors s h)
    {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (raw q (s q + 3^(h q)*t)))) :
    ThreeLowPairRank.Q P (buyer (raw q (s q + 3^(h q)*t))) := by
  let b := buyer (raw q (s q + 3^(h q)*t))
  have valid : Row314CriticalTransfer.Valid b := by
    change 0 < 82+576*_ ∧ (82+576*_)%9=1
    constructor <;> omega
  apply HeightOnePermanentOriginalBuyers.three_original inv valid prior
  rintro (lo | hi)
  · apply exception_free
    apply (HeightOneRaw53BallotCount.original_membership s h t).mpr
    refine ⟨q, hq, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩)⟩
    exact lo 50000
  · apply exception_free
    apply (HeightOneRaw53BallotCount.original_membership s h t).mpr
    refine ⟨q, hq, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩)⟩
    exact hi 50000

/-- A single exceptional set controls the original comparison simultaneously for
every issuer and every shortcut-invariant predicate on the chosen progressions. -/
theorem original_count (s h : Row → ℕ) :
    ∃ bad : Finset ℕ, 2^1377 * bad.card ≤ 2^50000 ∧
      ∀ q ∈ rows, ∀ t < 2^50000, t ∉ bad →
        ∀ (P : ℕ → Prop), Row314CriticalTransfer.Inv P →
          Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q (s q+3^(h q)*t))) →
          ThreeLowPairRank.Q P (buyer (raw q (s q+3^(h q)*t))) := by
  refine ⟨survivors s h, HeightOneRaw53BallotCount.original_fraction s h, ?_⟩
  intro q hq t ht good P inv prior
  exact original hq s h ht good inv prior

#print axioms original
#print axioms original_count
end CollatzConjecture.HeightOneRaw53BallotOriginal
