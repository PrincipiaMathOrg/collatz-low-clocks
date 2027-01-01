import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.Row314Raw53VolunteerDonorsFirst
import Collatz.Community.Ledger.Row314Raw53VolunteerDonorsSecond

namespace CollatzConjecture.Row314Raw53VolunteerCoefficientBuyers
open Row314RegisteredCarryCharts
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def group0 := Row314Raw53VolunteerDonorsFirst.rows ++ Row314Raw53VolunteerDonorsSecond.rows
theorem group0_verified : group0.all check = true := by rw [group0, List.all_append, Row314Raw53VolunteerDonorsFirst.verified, Row314Raw53VolunteerDonorsSecond.verified]; rfl
theorem group0_pure : group0.all (fun c => c.modulus == 3^(Nat.log 3 c.modulus)) = true := by rw [group0, List.all_append, Row314Raw53VolunteerDonorsFirst.pure, Row314Raw53VolunteerDonorsSecond.pure]; rfl

abbrev catalogue := group0

abbrev period (c : Chart) : ℕ := 2^20*3^(21+Nat.log 3 c.modulus)
def Selected (s : ℕ) : Prop := ∃ c ∈ catalogue, Accepts (buyer s) (buyer c.residue) (period c)

private theorem cell (c : Chart) (hc : c ∈ catalogue) (k : ℕ) :
    buyer (c.residue+c.modulus*k) = buyer c.residue+period c*k := by
  have h : c.modulus = 3^(Nat.log 3 c.modulus) := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp group0_pure c hc
  unfold period
  rw [pow_add,← h]
  unfold buyer
  ring

theorem selector (s : ℕ) : Selected s ↔ ∃ c ∈ catalogue, ∃ k, s=c.residue+c.modulus*k := by
  constructor
  · rintro ⟨c,hc,hit⟩
    obtain ⟨k,eq⟩ := (actual_membership _ _ _ _).mp hit
    have same : buyer s=buyer (c.residue+c.modulus*k) := eq.trans (cell c hc k).symm
    exact ⟨c,hc,k,by unfold buyer at same; omega⟩
  · rintro ⟨c,hc,k,rfl⟩
    exact ⟨c,hc,(actual_membership _ _ _ _).mpr ⟨k,cell c hc k⟩⟩

theorem selected_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : Selected s) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  obtain ⟨c,hc,k,rfl⟩ := (selector s).mp hit
  exact original c (List.all_eq_true.mp group0_verified c hc) k inv prior

#print axioms selector
#print axioms selected_original

end CollatzConjecture.Row314Raw53VolunteerCoefficientBuyers
