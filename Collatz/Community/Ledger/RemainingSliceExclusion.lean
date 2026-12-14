import Collatz.Community.Ledger.Ray40SourceAudit
import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.RayOddChartWallet

namespace CollatzConjecture.RemainingSliceExclusion

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

/-- The `h`-index progression of the landed H2 slice, `t = 11721 mod 32768`
on ray 40. -/
def hH2 (z : ℕ) : ℕ := 860222337505606 + 2404631929946112 * z

/-- The `h`-index progression of the R73 slice, `t = 73 mod 512` on ray 40. -/
def h73 (z : ℕ) : ℕ := 5450831157574 + 37572373905408 * z

/-- The `h`-index progression of the R969 slice, `t = 969 mod 1024` on
ray 40. -/
def h969 (z : ℕ) : ℕ := 71202485492038 + 75144747810816 * z

/-- `Row314Ray40ThreeGates.Remaining` with the H2, R73 and R969 slice
indices explicitly excluded. -/
def OffSlices (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ z, h ≠ hH2 z) → (∀ z, h ≠ h73 z) → (∀ z, h ≠ h969 z) →
    Below rank P (parent h) → Q P (parent h)

private theorem parent_hH2 (z : ℕ) :
    parent (hH2 z) = value caller (11721 + 32768 * z) := by
  show 82 + 288 * (860222337505606 + 2404631929946112 * z) =
    27023769890578 + 21134460321792 * (11721 + 32768 * z)
  omega

private theorem parent_h73 (z : ℕ) :
    parent (h73 z) = value caller (73 + 512 * z) := by
  show 82 + 288 * (5450831157574 + 37572373905408 * z) =
    27023769890578 + 21134460321792 * (73 + 512 * z)
  omega

private theorem parent_h969 (z : ℕ) :
    parent (h969 z) = value caller (969 + 1024 * z) := by
  show 82 + 288 * (71202485492038 + 75144747810816 * z) =
    27023769890578 + 21134460321792 * (969 + 1024 * z)
  omega

private theorem b73_eq (z : ℕ) :
    1569839373381394 + 10820843684757504 * z = value caller (73 + 512 * z) := by
  show 1569839373381394 + 10820843684757504 * z =
    27023769890578 + 21134460321792 * (73 + 512 * z)
  omega

private theorem b969_eq (z : ℕ) :
    20506315821707026 + 21641687369515008 * z =
      value caller (969 + 1024 * z) := by
  show 20506315821707026 + 21641687369515008 * z =
    27023769890578 + 21134460321792 * (969 + 1024 * z)
  omega

private theorem h2_b_eq (z : ℕ) :
    RayOddChartWallet.b z = value caller (11721 + 32768 * z) := by
  show 247744033201614610 + 692533995824480256 * z =
    27023769890578 + 21134460321792 * (11721 + 32768 * z)
  omega

/-- The H2 slice contains no Source index: the landed
`RayOddChartWallet.support` is a `Supports old` certificate at cap
`old (b z)` (with `old` definitionally the crossed-floor batch weight),
so the landed wall applies. -/
theorem not_live_hH2 (z : ℕ) : ¬Live (parent (hH2 z)) := by
  rw [parent_hH2]
  apply Ray40SourceAudit.wall
  rw [← h2_b_eq]
  intro P inv below
  exact RayOddChartWallet.support z P inv below

/-- Conditional on the R73 `supports_all` bridge landing, the R73 slice
contains no Source index, by the landed wall. -/
theorem not_live_h73
    (supports73 : ∀ z, Supports old
      (1569839373381394 + 10820843684757504 * z)
      (old (1569839373381394 + 10820843684757504 * z)))
    (z : ℕ) : ¬Live (parent (h73 z)) := by
  rw [parent_h73]
  apply Ray40SourceAudit.wall
  have cert := supports73 z
  rwa [b73_eq] at cert

/-- Conditional on the R969 `supports_all` bridge landing, the R969 slice
contains no Source index, by the landed wall. -/
theorem not_live_h969
    (supports969 : ∀ z, Supports old
      (20506315821707026 + 21641687369515008 * z)
      (old (20506315821707026 + 21641687369515008 * z)))
    (z : ℕ) : ¬Live (parent (h969 z)) := by
  rw [parent_h969]
  apply Ray40SourceAudit.wall
  have cert := supports969 z
  rwa [b969_eq] at cert

/-- Conditional slice-exclusion composition: once the R73 and R969
`supports_all` bridges land, `Remaining` is exactly `OffSlices`, because
the H2 slice is already excluded by the landed support and wall, and the
R73/R969 slices are excluded by the wall from the assumed certificates.
The surviving obligation is Source indices outside the three slices:
even-`t` ray 40, odd `t` outside the union, and off-ray parents. This
discharges no callback by itself. -/
theorem remaining_iff_offSlices
    (supports73 : ∀ z, Supports old
      (1569839373381394 + 10820843684757504 * z)
      (old (1569839373381394 + 10820843684757504 * z)))
    (supports969 : ∀ z, Supports old
      (20506315821707026 + 21641687369515008 * z)
      (old (20506315821707026 + 21641687369515008 * z)))
    (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffSlices P := by
  constructor
  · intro remaining h source purchased funded _ _ _ below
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
      exact absurd ⟨h969 z, rfl, source⟩ (not_live_h969 supports969 z)
    exact off h source purchased funded
      (fun z hz => hitH2 ⟨z, hz⟩)
      (fun z hz => hit73 ⟨z, hz⟩)
      (fun z hz => hit969 ⟨z, hz⟩)
      below

#print axioms not_live_hH2
#print axioms not_live_h73
#print axioms not_live_h969
#print axioms remaining_iff_offSlices

end CollatzConjecture.RemainingSliceExclusion
