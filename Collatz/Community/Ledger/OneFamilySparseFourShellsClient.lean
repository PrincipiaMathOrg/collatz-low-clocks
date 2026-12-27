import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseFourShellsCensus
namespace CollatzConjecture.OneFamilySparseFourShellsClient
open OneFamilySparseFourShells OneFamilySparseFourShellsPaths TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
theorem original8554 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer8554 (3657232+4782969*j))) : Q P (buyer8554 (3657232+4782969*j)) := by
  apply paid8554_of_owner inv j _ below
  intro live
  obtain ⟨r,mem,v,_,filed,_,guard⟩ := sparse_iff.mp live
  have all := List.all_eq_true.mp catalogue r mem
  have ok : check8554 r = true := by simp only [checkRow,Bool.and_eq_true] at all; tauto
  simp only [check8554,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have same : v = (3657232+4782969*j) := by dsimp [parent,r8554,buyer8554] at filed; omega
    subst v
    exact guard
  · have id : parent r v = 1357375114+764411904*(3657232+4782969*j) := filed
    have drop := OneFamilySparseDeadCylinder.sound dead id
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
#print axioms original8554
theorem original8785 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer8785 (11688846+14348907*j))) : Q P (buyer8785 (11688846+14348907*j)) := by
  apply paid8785_of_owner inv j _ below
  intro live
  obtain ⟨r,mem,v,_,filed,_,guard⟩ := sparse_iff.mp live
  have all := List.all_eq_true.mp catalogue r mem
  have ok : check8785 r = true := by simp only [checkRow,Bool.and_eq_true] at all; tauto
  simp only [check8785,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have same : v = (11688846+14348907*j) := by dsimp [parent,r8785,buyer8785] at filed; omega
    subst v
    exact guard
  · have id : parent r v = 905014522+509607936*(11688846+14348907*j) := filed
    have drop := OneFamilySparseDeadCylinder.sound dead id
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
#print axioms original8785
theorem original9466 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer9466 (12591+59049*j))) : Q P (buyer9466 (12591+59049*j)) := by
  apply paid9466_of_owner inv j _ below
  intro live
  obtain ⟨r,mem,v,_,filed,_,guard⟩ := sparse_iff.mp live
  have all := List.all_eq_true.mp catalogue r mem
  have ok : check9466 r = true := by simp only [checkRow,Bool.and_eq_true] at all; tauto
  simp only [check9466,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have same : v = (12591+59049*j) := by dsimp [parent,r9466,buyer9466] at filed; omega
    subst v
    exact guard
  · have id : parent r v = 3003619978+2717908992*(12591+59049*j) := filed
    have drop := OneFamilySparseDeadCylinder.sound dead id
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
#print axioms original9466
theorem original9469 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer9469 (529210+531441*j))) : Q P (buyer9469 (529210+531441*j)) := by
  apply paid9469_of_owner inv j _ below
  intro live
  obtain ⟨r,mem,v,_,filed,_,guard⟩ := sparse_iff.mp live
  have all := List.all_eq_true.mp catalogue r mem
  have ok : check9469 r = true := by simp only [checkRow,Bool.and_eq_true] at all; tauto
  simp only [check9469,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have same : v = (529210+531441*j) := by dsimp [parent,r9469,buyer9469] at filed; omega
    subst v
    exact guard
  · have id : parent r v = 3909589642+2717908992*(529210+531441*j) := filed
    have drop := OneFamilySparseDeadCylinder.sound dead id
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
#print axioms original9469
end CollatzConjecture.OneFamilySparseFourShellsClient
