import Collatz.Community.Ledger.SupportedRep217W6
import Collatz.Community.Ledger.SupportedRep217W3
import Collatz.Community.Ledger.SupportedRep217W14
import Collatz.Community.Ledger.SupportedRep217W1
import Collatz.Community.Ledger.SupportedRep217W10
import Collatz.Community.Ledger.SupportedRep217W11
import Collatz.Community.Ledger.SupportedRep217W2
import Collatz.Community.Ledger.SupportedRep217W12

set_option maxHeartbeats 4000000

namespace CollatzConjecture.SupportedRep217Classes
open CollatzConjecture.NativeUpperPathAPI (Form verify upper value)

/-- `Supported` on the whole class w ≡ 6 (mod 16) of v = 217+256w. -/
theorem supported_w6 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (6 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W6.pool.toArray CollatzConjecture.SupportedRep217W6.buyer (upper CollatzConjecture.SupportedRep217W6.buyer) 0 0 t = true := ⟨_, CollatzConjecture.SupportedRep217W6.tree_ok⟩
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W6.buyer) (fs := CollatzConjecture.SupportedRep217W6.pool) (by decide) CollatzConjecture.SupportedRep217W6.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (6 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W6.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W6.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 3 (mod 16) of v = 217+256w. -/
theorem supported_w3 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (3 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W3.pool.toArray CollatzConjecture.SupportedRep217W3.buyer (upper CollatzConjecture.SupportedRep217W3.buyer) 0 0 t = true := ⟨_, CollatzConjecture.SupportedRep217W3.tree_ok⟩
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W3.buyer) (fs := CollatzConjecture.SupportedRep217W3.pool) (by decide) CollatzConjecture.SupportedRep217W3.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (3 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W3.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W3.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 14 (mod 16) of v = 217+256w. -/
theorem supported_w14 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (14 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W14.pool.toArray CollatzConjecture.SupportedRep217W14.buyer (upper CollatzConjecture.SupportedRep217W14.buyer) 0 0 t = true := ⟨_, CollatzConjecture.SupportedRep217W14.tree_ok⟩
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W14.buyer) (fs := CollatzConjecture.SupportedRep217W14.pool) (by decide) CollatzConjecture.SupportedRep217W14.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (14 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W14.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W14.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 1 (mod 16) of v = 217+256w. -/
theorem supported_w1 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (1 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W1.pool.toArray CollatzConjecture.SupportedRep217W1.buyer (upper CollatzConjecture.SupportedRep217W1.buyer) 0 0 t = true := ⟨_, CollatzConjecture.SupportedRep217W1.tree_ok⟩
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W1.buyer) (fs := CollatzConjecture.SupportedRep217W1.pool) (by decide) CollatzConjecture.SupportedRep217W1.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (1 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W1.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W1.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 10 (mod 16) of v = 217+256w. -/
theorem supported_w10 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (10 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W10Tree.pool.toArray CollatzConjecture.SupportedRep217W10Tree.buyer (upper CollatzConjecture.SupportedRep217W10Tree.buyer) 0 0 t = true := CollatzConjecture.SupportedRep217W10Tree.tree_ok
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W10Tree.buyer) (fs := CollatzConjecture.SupportedRep217W10Tree.pool) (by decide) CollatzConjecture.SupportedRep217W10.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (10 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W10Tree.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W10Tree.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 11 (mod 16) of v = 217+256w. -/
theorem supported_w11 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (11 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W11Tree.pool.toArray CollatzConjecture.SupportedRep217W11Tree.buyer (upper CollatzConjecture.SupportedRep217W11Tree.buyer) 0 0 t = true := CollatzConjecture.SupportedRep217W11Tree.tree_ok
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W11Tree.buyer) (fs := CollatzConjecture.SupportedRep217W11Tree.pool) (by decide) CollatzConjecture.SupportedRep217W11.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (11 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W11Tree.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W11Tree.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 2 (mod 16) of v = 217+256w. -/
theorem supported_w2 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (2 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W2Pool.pool.toArray CollatzConjecture.SupportedRep217W2Pool.buyer (upper CollatzConjecture.SupportedRep217W2Pool.buyer) 0 0 t = true := CollatzConjecture.SupportedRep217W2.tree_ok
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W2Pool.buyer) (fs := CollatzConjecture.SupportedRep217W2Pool.pool) (by decide) CollatzConjecture.SupportedRep217W2.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (2 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W2Pool.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W2Pool.buyer, value]; ring
  rw [e]
  exact h

/-- `Supported` on the whole class w ≡ 12 (mod 16) of v = 217+256w. -/
theorem supported_w12 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (12 + 16 * z))) := by
  obtain ⟨t, ht⟩ : ∃ t, verify CollatzConjecture.SupportedRep217W12Pool.pool.toArray CollatzConjecture.SupportedRep217W12Pool.buyer (upper CollatzConjecture.SupportedRep217W12Pool.buyer) 0 0 t = true := CollatzConjecture.SupportedRep217W12.tree_ok
  have h := NativeProfileFlow.assemble (b := CollatzConjecture.SupportedRep217W12Pool.buyer) (fs := CollatzConjecture.SupportedRep217W12Pool.pool) (by decide) CollatzConjecture.SupportedRep217W12.ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) z
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (12 + 16 * z)) : ℕ) = value CollatzConjecture.SupportedRep217W12Pool.buyer z := by
    simp only [CollatzConjecture.SupportedRep217W12Pool.buyer, value]; ring
  rw [e]
  exact h

end CollatzConjecture.SupportedRep217Classes
