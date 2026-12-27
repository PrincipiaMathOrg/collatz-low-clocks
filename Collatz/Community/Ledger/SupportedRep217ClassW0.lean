import Collatz.Community.Ledger.SupportedRep217W0

set_option maxHeartbeats 4000000

namespace CollatzConjecture.SupportedRep217ClassW0
open CollatzConjecture.NativeUpperPathAPI (Form verify upper value)

/-- `Supported` on the whole class w ≡ 0 (mod 16) of v = 217+256w. -/
theorem supported_w0 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (0 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W0Pool.pool.toArray CollatzConjecture.SupportedRep217W0Pool.buyer (upper CollatzConjecture.SupportedRep217W0Pool.buyer) 0 0 t = true := CollatzConjecture.SupportedRep217W0.tree_ok
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W0Pool.buyer) (fs := CollatzConjecture.SupportedRep217W0Pool.pool) (by decide) CollatzConjecture.SupportedRep217W0.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (0 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W0Pool.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W0Pool.buyer, value]; ring
  rw [e]
  exact h
end CollatzConjecture.SupportedRep217ClassW0
