-- R201RemainingComposition.lean
-- Composition of the landed R201 supports bridge
-- (Collatz/Community/Ledger/R201SupportsBridge.lean, ryansandford,
-- sha ba3ee10859ef; kelvinleung payload n-a8c386b81f, pool
-- n-9cc7af5aae) through the landed wall and slice exclusion
-- (Collatz/Community/Ledger/RemainingSliceExclusion.lean,
-- ryansandford, sha dd47dd2ae8c0), extending the slice set with the
-- R201 slice, t = 201 mod 512 on ray 40.
--
-- The R201 bridge proves `supports_all` over `R201Forest.B`; this
-- file converts it to literal affine form, discharges the R201
-- slice unconditionally through the landed wall, and characterizes
-- `Row314Ray40ThreeGates.Remaining` by the four-slice exclusion
-- conditional only on the R73 supports bridge (R969 slice via
-- R969RemainingComposition), which has not landed.
-- No callback is discharged by this file; Collatz is not proved.
import Collatz.Community.Ledger.RemainingSliceExclusion
import Collatz.Community.Ledger.R201SupportsBridge
import Collatz.Community.Ledger.R969RemainingComposition

namespace CollatzConjecture.R201RemainingComposition

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open CollatzConjecture.RemainingSliceExclusion
  (hH2 h73 h969 not_live_hH2 not_live_h73)
open CollatzConjecture.R969RemainingComposition (not_live_h969_uncond)

/-- The `h`-index progression of the R201 slice, `t = 201 mod 512`
    on ray 40. -/
def h201 (z : ℕ) : ℕ := 14843924633926 + 37572373905408 * z

private theorem parent_h201 (z : ℕ) :
    parent (h201 z) = value caller (201 + 512 * z) := by
  show 82 + 288 * (14843924633926 + 37572373905408 * z) =
    27023769890578 + 21134460321792 * (201 + 512 * z)
  omega

private theorem b201_literal (z : ℕ) :
    R201Forest.B z = 4275050294570770 + 10820843684757504 * z := by
  rw [CollatzConjecture.R201SupportsBridge.B_ray40]
  ring

private theorem b201_eq (z : ℕ) :
    4275050294570770 + 10820843684757504 * z =
      value caller (201 + 512 * z) := by
  show 4275050294570770 + 10820843684757504 * z =
    27023769890578 + 21134460321792 * (201 + 512 * z)
  omega

/-- The R201 `supports_all` bridge in literal affine form. -/
theorem supports201 :
    ∀ z, Supports old (4275050294570770 + 10820843684757504 * z)
      (old (4275050294570770 + 10820843684757504 * z)) := by
  intro z
  rw [← b201_literal z]
  exact CollatzConjecture.R201SupportsBridge.supports_all z

/-- The R201 slice contains no Source index, unconditionally, by
    the landed wall applied to the landed bridge. -/
theorem not_live_h201 (z : ℕ) : ¬Live (parent (h201 z)) := by
  rw [parent_h201]
  apply Ray40SourceAudit.wall
  have cert := supports201 z
  rwa [b201_eq] at cert

/-- `Row314Ray40ThreeGates.Remaining` with the H2, R73, R969 and
    R201 slice indices explicitly excluded. -/
def OffSlices201 (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ z, h ≠ hH2 z) → (∀ z, h ≠ h73 z) → (∀ z, h ≠ h969 z) →
    (∀ z, h ≠ h201 z) →
    Below rank P (parent h) → Q P (parent h)

/-- Four-slice exclusion composition: conditional only on the R73
    supports bridge (not yet landed), `Remaining` is exactly
    `OffSlices201`. The H2 slice is excluded by the landed support
    and wall; the R969 and R201 slices by the landed bridges and
    the wall. -/
theorem remaining_iff_offSlices201
    (supports73 : ∀ z, Supports old
      (1569839373381394 + 10820843684757504 * z)
      (old (1569839373381394 + 10820843684757504 * z)))
    (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffSlices201 P := by
  constructor
  · intro remaining h source purchased funded _ _ _ _ below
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
    by_cases hit201 : ∃ z, h = h201 z
    · obtain ⟨z, rfl⟩ := hit201
      exact absurd ⟨h201 z, rfl, source⟩ (not_live_h201 z)
    exact off h source purchased funded
      (fun z hz => hitH2 ⟨z, hz⟩)
      (fun z hz => hit73 ⟨z, hz⟩)
      (fun z hz => hit969 ⟨z, hz⟩)
      (fun z hz => hit201 ⟨z, hz⟩)
      below

#print axioms supports201
#print axioms not_live_h201
#print axioms remaining_iff_offSlices201

end CollatzConjecture.R201RemainingComposition
