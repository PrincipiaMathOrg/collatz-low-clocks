import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.Row314Raw53ComplementaryTable0
import Collatz.Community.Ledger.Row314Raw53ComplementaryTable1
import Collatz.Community.Ledger.Row314Raw53ComplementaryTable2
import Collatz.Community.Ledger.Row314Raw53ComplementaryTable3

namespace CollatzConjecture.Row314Raw53ComplementaryBuyers
open Row314RegisteredCarryCharts Row314Raw53ComplementaryUpper
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

abbrev catalogue := Row314Raw53ComplementaryTable0.rows ++ Row314Raw53ComplementaryTable1.rows ++ Row314Raw53ComplementaryTable2.rows ++ Row314Raw53ComplementaryTable3.rows

theorem verified : catalogue.all (fun q => validPair q.1.residue q.1.modulus q.1 q.2) = true := by
  simp only [catalogue, List.all_append, Row314Raw53ComplementaryTable0.verified, Row314Raw53ComplementaryTable1.verified, Row314Raw53ComplementaryTable2.verified, Row314Raw53ComplementaryTable3.verified] <;> rfl

theorem pure : catalogue.all (fun q => q.1.modulus == 3^(Nat.log 3 q.1.modulus)) = true := by
  simp only [catalogue, List.all_append, Row314Raw53ComplementaryTable0.pure, Row314Raw53ComplementaryTable1.pure, Row314Raw53ComplementaryTable2.pure, Row314Raw53ComplementaryTable3.pure] <;> rfl

abbrev period (c : Chart) : ℕ := 2^20*3^(21+Nat.log 3 c.modulus)
def Selected (s : ℕ) : Prop := ∃ q ∈ catalogue, Accepts (buyer s) (buyer q.1.residue) (period q.1)

private theorem cell (q : Chart × Chart) (hc : q ∈ catalogue) (k : ℕ) :
    buyer (q.1.residue+q.1.modulus*k) = buyer q.1.residue+period q.1*k := by
  have h : q.1.modulus = 3^(Nat.log 3 q.1.modulus) := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp pure q hc
  unfold period
  rw [pow_add,← h]
  unfold buyer
  ring

theorem selector (s : ℕ) : Selected s ↔ ∃ q ∈ catalogue, ∃ k, s=q.1.residue+q.1.modulus*k := by
  constructor
  · rintro ⟨q,hc,hit⟩
    obtain ⟨k,eq⟩ := (actual_membership _ _ _ _).mp hit
    have same : buyer s=buyer (q.1.residue+q.1.modulus*k) := eq.trans (cell q hc k).symm
    exact ⟨q,hc,k,by unfold buyer at same; omega⟩
  · rintro ⟨q,hc,k,rfl⟩
    exact ⟨q,hc,(actual_membership _ _ _ _).mpr ⟨k,cell q hc k⟩⟩

theorem selected_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : Selected s) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  obtain ⟨q,hc,k,rfl⟩ := (selector s).mp hit
  exact Row314Raw53ComplementaryUpper.original _ _ q.1 q.2 (List.all_eq_true.mp verified q hc) k inv prior


#print axioms selector
#print axioms selected_original
end CollatzConjecture.Row314Raw53ComplementaryBuyers
