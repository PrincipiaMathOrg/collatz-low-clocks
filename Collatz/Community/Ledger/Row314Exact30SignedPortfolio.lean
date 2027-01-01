import Collatz.Community.Ledger.Row314Exact30OriginalClient
import Collatz.Community.Ledger.Row314Common13OddTraces
import Collatz.Community.Ledger.Row314Common13TicketData

namespace CollatzConjecture.Row314Exact30SignedPortfolio

open Row314Exact30OriginalClient (source buyer)
open Row314Common13TicketData (Entry)
open Row314RunOneSourceOriginalClient (Witness)

abbrev intercept := 234695813803886386
abbrev slope := 259700248434180096

noncomputable abbrev physical (t : ℕ) :=
  Row314Common13OddTraces.physical intercept slope 42 true t

structure Verified (e : Entry) : Prop where
  range : Entry.valid intercept slope e = true
  registered : ∀ k, Row314RunOneSourceOriginal.stock (e.toTicket.donor k) ≤ e.fee * e.toTicket.donor k
  contacts : Row314Common13OddTraces.checked intercept slope 42 true e = true

theorem witness (e : Entry) (v : Verified e) (k : ℕ)
    (admitted : e.signs.testBit (physical (e.first+e.stride*k)) = true) :
    Witness (source (e.first+e.stride*k)) := by
  have w := e.wallet_of_registered v.range v.registered
  exact Row314Common13PricedTable.funded w k
    (Row314Common13OddTraces.contacts e (by decide) w.positive v.contacts k admitted)

/-- Selection at the actual natural source, including its least possible cofactor. -/
def Available (t s : ℕ) : Prop :=
  ∃ (e : Entry) (k : ℕ), Verified e ∧ t = e.first + e.stride*k ∧ e.signs.testBit s = true

theorem selected {t : ℕ} (h : Available t (physical t)) : Witness (source t) := by
  obtain ⟨e,k,v,rfl,bit⟩ := h
  exact witness e v k bit

/-- Positive and complementary portfolios need only be supplied on their actual signs. -/
theorem whole
    (positive : ∀ t, physical t = 1 → Available t 1)
    (negative : ∀ t, physical t = 0 → Available t 0)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer n)) :
    ThreeLowPairRank.Q P (buyer n) := by
  apply Row314Exact30OriginalClient.consume _ inv n prior
  intro t
  apply selected
  have limit : physical t < 2 :=
    (Row314Common13UpperPorts.sign ((shortcutStep^[42]) (9*source t-1))).isLt
  by_cases lo : physical t = 0
  · rw [lo]
    exact negative t lo
  · have hi : physical t = 1 := by omega
    rw [hi]
    exact positive t hi

#print axioms witness
#print axioms whole
end CollatzConjecture.Row314Exact30SignedPortfolio
