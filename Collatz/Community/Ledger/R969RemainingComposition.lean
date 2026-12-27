-- R969RemainingComposition.lean
-- Composition of the landed R969 supports bridge
-- (Collatz/Community/Ledger/R969SupportsBridge.lean, ryansandford,
-- sha ff5ea5862d30; kelvinleung payload n-5ae19bbac0, chunks
-- n-b61902a33d) through the landed slice exclusion
-- (Collatz/Community/Ledger/RemainingSliceExclusion.lean,
-- ryansandford, sha dd47dd2ae8c0).
--
-- The R969 bridge proves `supports_all` over `R969Forest.B`; this
-- file converts it to the literal affine form that
-- `RemainingSliceExclusion.not_live_h969` expects, discharges the
-- R969 slice unconditionally through the landed wall, and reduces
-- `Row314Ray40ThreeGates.Remaining` to the H2/R73 slice conditions
-- conditional only on the R73 supports bridge, which has not landed.
-- No callback is discharged by this file; Collatz is not proved.
import Collatz.Community.Ledger.RemainingSliceExclusion
import Collatz.Community.Ledger.R969SupportsBridge

namespace CollatzConjecture.R969RemainingComposition

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open CollatzConjecture.RemainingSliceExclusion
  (hH2 h73 h969 not_live_hH2 not_live_h73 not_live_h969)

private theorem b969_literal (z : ℕ) :
    R969Forest.B z = 20506315821707026 + 21641687369515008 * z := by
  rw [CollatzConjecture.R969SupportsBridge.B_ray40]
  ring

/-- The R969 `supports_all` bridge in the literal affine form
    expected by `RemainingSliceExclusion.not_live_h969`. -/
theorem supports969 :
    ∀ z, Supports old (20506315821707026 + 21641687369515008 * z)
      (old (20506315821707026 + 21641687369515008 * z)) := by
  intro z
  rw [← b969_literal z]
  exact CollatzConjecture.R969SupportsBridge.supports_all z

/-- The R969 slice contains no Source index, unconditionally, by
    the landed wall applied to the landed bridge. -/
theorem not_live_h969_uncond (z : ℕ) : ¬Live (parent (h969 z)) :=
  not_live_h969 supports969 z

/-- `Row314Ray40ThreeGates.Remaining` with only the H2 and R73 slice
    indices explicitly excluded; the R969 slice is discharged above. -/
def OffSlicesH2R73 (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ z, h ≠ hH2 z) → (∀ z, h ≠ h73 z) →
    Below rank P (parent h) → Q P (parent h)

/-- Reduced slice-exclusion composition: conditional only on the
    R73 supports bridge (not yet landed), `Remaining` is exactly
    `OffSlicesH2R73`. The H2 slice is excluded by the landed support
    and wall; the R969 slice by the landed bridge and wall. -/
theorem remaining_iff_offSlicesH2R73
    (supports73 : ∀ z, Supports old
      (1569839373381394 + 10820843684757504 * z)
      (old (1569839373381394 + 10820843684757504 * z)))
    (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffSlicesH2R73 P := by
  constructor
  · intro remaining h source purchased funded _ _ below
    exact remaining h source purchased funded below
  · intro off h source purchased funded below
    by_cases hitH2 : ∃ z, h = hH2 z
    · obtain ⟨z, rfl⟩ := hitH2
      exact absurd ⟨hH2 z, rfl, source⟩ (not_live_hH2 z)
    by_cases hit73 : ∃ z, h = h73 z
    · obtain ⟨z, rfl⟩ := hit73
      exact absurd ⟨h73 z, rfl, source⟩ (not_live_h73 supports73 z)
    by_cases hit969 : ∃ z, h = h969 z
    · obtain ⟨z, rfl⟩ := hit969
      exact absurd ⟨h969 z, rfl, source⟩ (not_live_h969_uncond z)
    exact off h source purchased funded
      (fun z hz => hitH2 ⟨z, hz⟩)
      (fun z hz => hit73 ⟨z, hz⟩)
      below

#print axioms supports969
#print axioms not_live_h969_uncond
#print axioms remaining_iff_offSlicesH2R73

end CollatzConjecture.R969RemainingComposition
