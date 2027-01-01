import Collatz.Community.Ledger.Row314SignedCompletePartition
import Collatz.Community.Ledger.Row314SignedDirectBuyer

namespace CollatzConjecture.Row314SignedCofactorRemainder
open Row314ExactRunAddresses (SignedRow)
open Row314ExactRunCatalogue (rows)
open Row314SignedDirectBuyer (Chart Child buyer)
open Row314SignedCompletePartition (Cell tails)

abbrev Purchase (prior P : ℕ → Prop) (u : ℕ) :=
  prior (buyer u) → (P (buyer u) ↔ P (9*buyer u-1))

/-- A direct ordinary merger applies on the specified row and cofactor residue. -/
def Direct (charts : List Chart) (r : SignedRow) (s : ℕ) : Prop :=
  ∃ c ∈ charts, ∃ e ∈ c.children, e.row = r ∧ e.residue = s

theorem direct_at {prior P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {charts : List Chart} (valid : ∀ c ∈ charts, c.verify = true)
    {r : SignedRow} {n : ℕ} (found : Direct charts r (n % 256)) :
    Purchase prior P (r.start + r.step * n) := by
  obtain ⟨c, hc, e, he, row, residue⟩ := found
  have atBuyer := Row314SignedDirectBuyer.original (valid c hc) e he (n / 256) inv
  have index_eq : e.input (n / 256) = r.start + r.step * n := by
    unfold Row314SignedDirectBuyer.Child.input
    rw [row, residue, Nat.mod_add_div]
  rw [index_eq] at atBuyer
  exact fun _ => atBuyer

/-- Any original buyer comparison follows from the remaining cofactor classes,
    the already funded whole rows and the unbounded tails. -/
theorem all_buyers_iff {prior P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (whole : List SignedRow) (charts : List Chart)
    (valid : ∀ c ∈ charts, c.verify = true)
    (funded : ∀ r ∈ whole, ∀ n, Purchase prior P (r.start + r.step * n))
    (tail : ∀ c ∈ tails, ∀ n, Purchase prior P (c.1 + c.2 * n)) :
    (∀ u, Purchase prior P u) ↔
      (∀ r ∈ rows, r ∉ whole → ∀ s : Fin 256, ¬ Direct charts r s.val →
        ∀ j, Purchase prior P (r.start + r.step * (s.val + 256 * j))) := by
  constructor
  · intro all r hr openRow s unused j
    exact all _
  · intro left u
    apply Row314SignedCompletePartition.reduce
      (C := fun b => prior b → (P b ↔ P (9*b-1))) _ tail u
    intro r hr n
    by_cases known : r ∈ whole
    · exact funded r known n
    by_cases found : Direct charts r (n % 256)
    · exact direct_at inv valid found
    let s : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
    have paid := left r hr known s found (n / 256)
    change Purchase prior P (r.start + r.step * (n % 256 + 256 * (n / 256))) at paid
    rw [Nat.mod_add_div] at paid
    exact paid

#print axioms direct_at
#print axioms all_buyers_iff
end CollatzConjecture.Row314SignedCofactorRemainder
