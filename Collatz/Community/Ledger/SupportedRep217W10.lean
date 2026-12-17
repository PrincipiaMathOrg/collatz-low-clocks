import Collatz.Community.Ledger.SupportedRep217W10Tree
import Collatz.Community.Ledger.SupportedRep217W10C1
import Collatz.Community.Ledger.SupportedRep217W10C2

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W10
open CollatzConjecture.NativeUpperPathAPI (Form)
open CollatzConjecture.SupportedRep217W10Tree (buyer pool)

theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 13540798634991328594 19967499960663932928 f.a f.s := by
  have h : f ∈ SupportedRep217W10C1.chunk ++ SupportedRep217W10C2.chunk := hf
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h
  · exact SupportedRep217W10C1.ready_chunk h
  · exact SupportedRep217W10C2.ready_chunk h
/-- `Supported` at the representative w = 10 of the class w ≡ 10 (mod 16), v = 217+256w. -/
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 10)) := by
  obtain ⟨t, ht⟩ := SupportedRep217W10Tree.tree_ok
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 10) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W10
