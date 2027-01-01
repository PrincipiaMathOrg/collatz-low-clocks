import Collatz.Community.Ledger.Row314FootData

/-! The floor-127 sources of the small H2 parents are outside `Row314FootRank.Foot`.
For `u < 18`, `parent (226+512u) = 65170+147456u` meets no gate of the 787 companion books. -/
namespace CollatzConjecture.H2AnchorFootCheck
open Row314FootRank ThreeHeightSixGateCertificates

/-- One book avoids all eighteen floor-127 sources. -/
def clear (gs : List Gate) : Bool :=
  (List.range 18).all fun u =>
    gs.all fun g => (65170+147456*u) % g.form.slope != g.form.constant % g.form.slope

theorem clear_of_book {gs : List Gate} (b : CompanionBook gs) : clear gs = true := by
  cases b <;> decide +kernel

theorem not_foot {u : ℕ} (hu : u < 18) : ¬ Foot (65170+147456*u) := by
  rintro ⟨gs, book, g, mem, hit⟩
  have all := clear_of_book book
  simp only [clear, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at all
  exact all u hu g mem hit

#print axioms not_foot
end CollatzConjecture.H2AnchorFootCheck
