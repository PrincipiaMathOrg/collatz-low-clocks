import Collatz.Community.Ledger.Row314Exact32Ports
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Exact32OriginalClient
open Row314Exact32Ports (Offer owner)
open Row314RunOneSourceOriginal (stock)
open Row314CommonRank (Below parent)

/-- The exact original price of the only possible marking issuer. -/
theorem source_stock (t : ℕ) : stock (owner t) = 2^65 * owner t := by
  have eq : owner t = 273737926450+990677827584*(105832+1048576*t) := by
    unfold owner
    omega
  rw [eq]
  exact Row314RunOneSourceOriginalClient.selected_stock _

/-- Supplying both complete sign tables proves the original signed row for every cofactor. -/
theorem original (book : ∀ t b, Offer stock t b)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (3536083691794+9895604649984*n)) :
    ThreeLowPairRank.Q P (3536083691794+9895604649984*n) := by
  have buyer : 3536083691794+9895604649984*n = 82+576*(14923+16384*(374696+1048576*n)) := by omega
  rw [buyer] at prior ⊢
  apply Row314RunOneSourceOriginalClient.subray (r := 105832)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ inv n prior
  intro h k hit
  have addr : parent h = owner k := by dsimp [owner]; omega
  exact Row314Exact32Ports.funded addr (source_stock k) (book k)

#print axioms source_stock
#print axioms original
end CollatzConjecture.Row314Exact32OriginalClient
