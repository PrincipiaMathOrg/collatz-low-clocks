import Collatz.Community.Ledger.OneFamilySparseEarlierReturn

namespace CollatzConjecture.OneFamilySparseOriginalInversePrefix
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseEarlierReturn
open HeightOneSparseJacobiOriginal
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct

set_option maxRecDepth 8192

/-- These two inputs connect at different original clocks and each fits the original price. -/
theorem paid (j : ℕ) : Funded (3974347882+9663676416*j) := by
  have lower : shortcutStep^[29] (3974347882+9663676416*j) = 16190+39366*j :=
    row _ _ _ _ _ j (by decide +kernel) (by decide +kernel)
  have upper : shortcutStep^[30] (35769130937+86973087744*j) = 218564+531441*j :=
    row _ _ _ _ _ j (by decide +kernel) (by decide +kernel)
  have incoming : shortcutStep^[9] (17055+41472*j) = 218564+531441*j :=
    row _ _ _ _ _ j (by decide +kernel) (by decide +kernel)
  apply interval_pair (a:=16190+39366*j) (z:=17055+41472*j) (by omega) (by omega)
    (by omega) (by omega) 29 0 30 9
  · exact lower
  · rw [show 9*(3974347882+9663676416*j)-1=35769130937+86973087744*j by omega]
    exact upper.trans incoming.symm

/-- The mixed Jacobi coefficient at the literal original buyer selects the entire family. -/
theorem selected_original {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (B : ℕ) (below : TriplingAgreementBelowWith V P B)
    (readout : Accepts B 3974347882 (2^30*3^2)) : Q P B := by
  obtain ⟨j,hj⟩ := (actual_membership B 3974347882 30 2).mp readout
  have h : B=3974347882+9663676416*j := by rw [hj];norm_num
  rw [h] at below ⊢
  exact paid j _ (Nat.le_refl _) P inv below

#print axioms paid
#print axioms selected_original
end CollatzConjecture.OneFamilySparseOriginalInversePrefix
