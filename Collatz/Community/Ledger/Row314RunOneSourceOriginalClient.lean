import Collatz.Community.Ledger.Row314RunOneSourceIndex
import Collatz.Community.Ledger.Row314RunOneSourceStock
import Collatz.Community.Ledger.Row314RunOneSourceOriginal

namespace CollatzConjecture.Row314RunOneSourceOriginalClient
open Row314RunOneSourceOriginal (stock)
open Row314CommonRank (Below parent Paid)

theorem consume (j : ℕ) (grant : ∀ {h t : ℕ},
    parent h=273737926450+990677827584*t → j=321148848+1162261467*t →
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (82+576*(14923+16384*j))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*j)) :=
  Row314RunOneSourceOriginal.original j grant inv prior
theorem selected_stock (t : ℕ) : stock (273737926450+990677827584*t) = 2^65*(273737926450+990677827584*t) :=
  Row314RunOneSourceStock.source_stock t
/-- A literal original-stock donor and its two physical meetings, in either orientation. -/
abbrev Witness (s : ℕ) := ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d<2^65*s ∧
  ((Row314SmallerTransfers.Meets s d ∧ Row314SmallerTransfers.Meets (9*s-1) (9*d-1)) ∨
    (Row314SmallerTransfers.Meets s (9*d-1) ∧ Row314SmallerTransfers.Meets (9*s-1) d))

theorem funded_of_witness {h s : ℕ} (at_source : parent h=s) (price : stock s=2^65*s)
    (offer : Witness s) : Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  obtain ⟨d,hp,hr,lt,contact⟩ := offer
  rw [←price,←at_source] at lt
  rw [←at_source] at contact
  rcases contact with straight | crossed
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,hp,hr,lt,straight⟩)))
  · exact Or.inr ⟨d,hp,hr,lt,crossed⟩

/-- Every buyer outside the sole possible marking class already has its original comparison. -/
theorem off_phase (j : ℕ) (off : j%1162261467≠321148848)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (82+576*(14923+16384*j))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*j)) := by
  refine consume j ?_ inv prior
  intro h t _ hit
  omega

theorem subray {a m r : ℕ} (small : r < m) (unit : Nat.Coprime 1162261467 m)
    (phase : Nat.ModEq m (321148848+1162261467*r) a)
    (grant : ∀ {h k : ℕ}, parent h=273737926450+990677827584*(r+m*k) →
      Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(14923+16384*(a+m*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(a+m*n))) := by
  refine consume (a+m*n) ?_ inv prior
  intro h t eqn hit
  obtain ⟨k,rfl⟩ := Row314RunOneSourceIndex.source_parameter small unit phase hit
  exact grant eqn

#print axioms funded_of_witness
#print axioms off_phase
#print axioms subray
#print axioms selected_stock
#print axioms consume
end CollatzConjecture.Row314RunOneSourceOriginalClient
