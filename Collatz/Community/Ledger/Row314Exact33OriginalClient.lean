import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Exact33OriginalClient

open Row314CommonRank (Below parent)
open Row314RunOneSourceOriginalClient (Witness)

abbrev source (t : ℕ) := 1663047180191876914+2077601987473440768*t
abbrev buyer (n : ℕ) := 8483886016786+19791209299968*n

private theorem source_eq (t : ℕ) : source t =
    273737926450+990677827584*(1678696+2097152*t) := by
  unfold source
  omega

theorem stock (t : ℕ) : Row314RunOneSourceOriginal.stock (source t) = 2^65*source t := by
  rw [source_eq]
  exact Row314RunOneSourceOriginalClient.selected_stock _

theorem consume (offer : ∀ t : ℕ, Witness (source t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (buyer n)) : ThreeLowPairRank.Q P (buyer n) := by
  have hb : buyer n=82+576*(14923+16384*(898984+2097152*n)) := by
    unfold buyer
    omega
  rw [hb] at prior ⊢
  refine Row314RunOneSourceOriginalClient.subray (a:=898984) (m:=2097152) (r:=1678696)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k source_at
  rw [←source_eq] at source_at
  exact Row314RunOneSourceOriginalClient.funded_of_witness source_at (stock k) (offer k)

#print axioms stock
#print axioms consume

end CollatzConjecture.Row314Exact33OriginalClient
