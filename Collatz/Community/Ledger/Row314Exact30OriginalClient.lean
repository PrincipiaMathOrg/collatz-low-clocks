import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Exact30OriginalClient

open Row314CommonRank (Below parent)
open Row314RunOneSourceOriginalClient (Witness)

abbrev source (t : ℕ) := 234695813803886386+259700248434180096*t
abbrev buyer (n : ℕ) := 2299133110546+2473901162496*n

private theorem source_eq (t : ℕ) : source t =
    273737926450+990677827584*(236904+262144*t) := by
  unfold source
  omega

theorem stock (t : ℕ) : Row314RunOneSourceOriginal.stock (source t) = 2^65*source t := by
  rw [source_eq]
  exact Row314RunOneSourceOriginalClient.selected_stock _

theorem consume (offer : ∀ t : ℕ, Witness (source t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (buyer n)) : ThreeLowPairRank.Q P (buyer n) := by
  have hb : buyer n=82+576*(14923+16384*(243624+262144*n)) := by
    unfold buyer
    omega
  rw [hb] at prior ⊢
  refine Row314RunOneSourceOriginalClient.subray (a:=243624) (m:=262144) (r:=236904)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k source_at
  rw [←source_eq] at source_at
  exact Row314RunOneSourceOriginalClient.funded_of_witness source_at (stock k) (offer k)

#print axioms stock
#print axioms consume

end CollatzConjecture.Row314Exact30OriginalClient
