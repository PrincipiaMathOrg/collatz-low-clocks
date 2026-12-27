import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Transported Supports on 43 cells, conditional Shield (abstract core).
-- Cell membership is t % 65536 in a caller-supplied class list;
-- Shield and the Ready/small/chart transport rule are explicit
-- caller hypotheses. The actual 43-class list and landed-definition
-- identification are NOT claimed. RemainingOffRay and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.TransportedSupportsCells

/-- Transport interface: on the listed cells, Shield at `B t`
transports to `Supports (old (B t)) (old (B t))`. -/
structure TransportRule (B old : ℕ → ℕ) (Shield : ℕ → Prop)
    (Supports : ℕ → ℕ → Prop) (cells : List ℕ) : Prop where
  transport : ∀ t : ℕ, t % 65536 ∈ cells → Shield (B t) →
    Supports (old (B t)) (old (B t))

theorem supports_of_shield_on_cells {B old : ℕ → ℕ} {Shield : ℕ → Prop}
    {Supports : ℕ → ℕ → Prop} {cells : List ℕ}
    (h : TransportRule B old Shield Supports cells)
    {t : ℕ} (hcell : t % 65536 ∈ cells) (hshield : Shield (B t)) :
    Supports (old (B t)) (old (B t)) :=
  h.transport t hcell hshield

/-- Periodicity: cell membership and the conclusion transport along
`t -> t + 65536` when Shield is transported by the caller. -/
theorem supports_periodic {B old : ℕ → ℕ} {Shield : ℕ → Prop}
    {Supports : ℕ → ℕ → Prop} {cells : List ℕ}
    (h : TransportRule B old Shield Supports cells)
    {t : ℕ} (hcell : t % 65536 ∈ cells)
    (hshield : Shield (B (t + 65536))) :
    Supports (old (B (t + 65536))) (old (B (t + 65536))) := by
  apply h.transport
  · have : (t + 65536) % 65536 = t % 65536 := by
      rw [Nat.add_mod_right]
    rw [this]; exact hcell
  · exact hshield

/-- Contrapositive: failure of Supports on a cell blocks Shield. -/
theorem not_shield_of_not_supports {B old : ℕ → ℕ} {Shield : ℕ → Prop}
    {Supports : ℕ → ℕ → Prop} {cells : List ℕ}
    (h : TransportRule B old Shield Supports cells)
    {t : ℕ} (hcell : t % 65536 ∈ cells)
    (hnot : ¬ Supports (old (B t)) (old (B t))) : ¬ Shield (B t) :=
  fun hs => hnot (h.transport t hcell hs)

end CollatzConjecture.TransportedSupportsCells
