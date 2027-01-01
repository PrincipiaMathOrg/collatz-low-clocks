import Collatz.Community.Ledger.OneFamilySparse5130Paths
import Collatz.Community.Ledger.OneFamilySparse5130Census
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse5130
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd

private def packed := numericGroup05[0]'(by decide)
private theorem sibling_mem : sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨packed, List.mem_flatten.mpr ⟨numericGroup05, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 5) (show verifiedPackedGroups[5]? = some numericGroup05 from rfl)
  · exact List.getElem_mem (n := 0) (by decide : 0 < numericGroup05.length)
  · exact List.mem_of_getElem? (i := 7)
      (show (certifiedReader packed.count packed.start packed.bits)[7]? = some sibling by decide +kernel)

theorem source_implication (t : ℕ) : S (B t) → S (D t) := by
  intro hit
  obtain ⟨r,mem,u,_,filing,_,live⟩ := sparse_iff.mp hit
  have ok := List.all_eq_true.mp catalogue r mem
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | dead
  · have same : u = t := by dsimp [parent, nominal, B] at filing; omega
    subst u
    change S (parent sibling t)
    apply sparse_of_request sibling_mem (by decide : 0 < sibling.parentStride)
    · dsimp [parent,sibling]; omega
    · exact live
  · have index : u = 1094380+559872*t := by dsimp [parent, baseRow, B] at filing; omega
    have n_eq : source baseRow u = nSource t := by rw [index]; dsimp [source,baseRow,nSource]; omega
    rw [n_eq] at live
    have d_eq : D t = parent baseRow (1024824+524288*t) := by dsimp [D,parent,baseRow]; omega
    rw [d_eq]
    apply sparse_of_request mem (by decide : 0 < baseRow.parentStride)
    · dsimp [parent,baseRow]; omega
    · have y_eq : source baseRow (1024824+524288*t) = ySource t := by
        dsimp [source,baseRow,ySource]; omega
      rw [y_eq]
      exact alternate_source t live
  · have no := OneFamilySparseDeadCylinder.sound dead filing
    simp_all

theorem uniform_price (t : ℕ) : V (D t) < V (B t) :=
  OneFamilySparseSourcePrice.strictly_earlier (by unfold D B; omega) (source_implication t)

theorem paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (B (106+16384*u))) : Q P (B (106+16384*u)) := by
  apply transferred_ports inv u
  apply below (D (106+16384*u)) (by unfold D; omega) (by unfold D; omega)
  exact uniform_price _

theorem jacobi_paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 8703477082 (2^26*3^9))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u, eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 26 9).mp hit
  have rep : b = B (106+16384*u) := by dsimp [B]; omega
  rw [rep] at below ⊢
  exact paid inv u below

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.uniform_price
#print axioms CollatzConjecture.OneFamilySparse5130.jacobi_paid
