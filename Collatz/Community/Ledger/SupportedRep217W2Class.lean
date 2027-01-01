import Collatz.Community.Ledger.SupportedRep217W2

/-!
# Supported at v = 729 and on the whole class v = 729 + 4096 z

`NativeProfileFlow.Supported (B 729)` for `B v = 3262650918149458 + 4874877920083968 * v`
(part lean-eb28022eaa9b), restated from the landed
`SupportedRep217W2.supported` (c-delort, n-fb0cbb007d), and the full arithmetic class
`v = 729 + 4096 z` (w = 2 + 16 z in v = 217 + 256 w) for every natural `z`, from the same
landed pool, `Ready` chunks and verified tree via `NativeProfileFlow.assemble`.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W2Class
open CollatzConjecture.NativeUpperPathAPI (Form Tree verify upper)
open CollatzConjecture.SupportedRep217W2Pool (buyer pool)

/-- `Supported` at the single parent `B 729`. -/
theorem supported_729 :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * 729) := by
  have h := SupportedRep217W2.supported
  rwa [show (217 + 256 * 2 : ℕ) = 729 from rfl] at h

/-- `Supported` at every parent `B (729 + 4096 z)`, i.e. the whole class `w ≡ 2 (mod 16)`
of `v = 217 + 256 w`. -/
theorem supported_class (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (729 + 4096 * z)) := by
  obtain ⟨t, ht⟩ := SupportedRep217W2.tree_ok
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide)
    SupportedRep217W2.ready_all (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (729 + 4096 * z) : ℕ) =
      NativeUpperPathAPI.value buyer z := by
    simp only [buyer, NativeUpperPathAPI.value]
    ring
  rw [e]
  exact h

end CollatzConjecture.SupportedRep217W2Class
