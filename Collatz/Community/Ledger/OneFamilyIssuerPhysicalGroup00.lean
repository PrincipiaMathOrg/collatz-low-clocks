import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer5525
import Collatz.Community.Ledger.OneFamilyFundedIssuer5768
import Collatz.Community.Ledger.OneFamilyFundedIssuer6109
import Collatz.Community.Ledger.OneFamilyFundedIssuer6110
import Collatz.Community.Ledger.OneFamilyFundedIssuer6111
import Collatz.Community.Ledger.OneFamilyFundedIssuer6994
import Collatz.Community.Ledger.OneFamilyFundedIssuer7382

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer5525

theorem physical5525 (j : ℕ) : Physical filing5525 j := by
  let B := buyer filing5525 j
  let N : ℕ := 1
  have up : 9*B-1=(2663819225+1358954496*j) := by dsimp[B,buyer,filing5525];omega

  have arm0_0 : Evidence B N (295979914+150994944*j) (1429+729*j) := contact B N 295979914 150994944 24 1429 729 j (by decide +kernel)

  have arm0_1 : Evidence B N (1429+729*j) 1 := local_interval filing5525 1429 729 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (2663819225+1358954496*j) (3125189+1594323*j) := contact B N 2663819225 1358954496 24 3125189 1594323 j (by decide +kernel)

  have arm1_1 : Evidence B N (975519+497664*j) (3125189+1594323*j) := contact B N 975519 497664 11 3125189 1594323 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original5525 (k : ℕ) (selected : ∃ c ∈ receipts5525, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing5525 k)) : Q P (buyer filing5525 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing5525 k (physical5525 k) c
    (List.all_eq_true.mp checked5525 c mem) h inv below

#print axioms original5525
end

section
open OneFamilyFundedIssuer5768

theorem physical5768 (j : ℕ) : Physical filing5768 j := by
  let B := buyer filing5768 j
  let N : ℕ := 1
  have up : 9*B-1=(4857877241+2717908992*j) := by dsimp[B,buyer,filing5768];omega

  have arm0_0 : Evidence B N (539764138+301989888*j) (2606+1458*j) := contact B N 539764138 301989888 24 2606 1458 j (by decide +kernel)

  have arm0_1 : Evidence B N (2606+1458*j) 1 := local_interval filing5768 2606 1458 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (4857877241+2717908992*j) (2849627+1594323*j) := contact B N 4857877241 2717908992 25 2849627 1594323 j (by decide +kernel)

  have arm1_1 : Evidence B N (889503+497664*j) (2849627+1594323*j) := contact B N 889503 497664 11 2849627 1594323 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original5768 (k : ℕ) (selected : ∃ c ∈ receipts5768, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing5768 k)) : Q P (buyer filing5768 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing5768 k (physical5768 k) c
    (List.all_eq_true.mp checked5768 c mem) h inv below

#print axioms original5768
end

section
open OneFamilyFundedIssuer6109

theorem physical6109 (j : ℕ) : Physical filing6109 j := by
  let B := buyer filing6109 j
  let N : ℕ := 1
  have up : 9*B-1=(1902815801+1358954496*j) := by dsimp[B,buyer,filing6109];omega

  have arm0_0 : Evidence B N (211423978+150994944*j) (1021+729*j) := contact B N 211423978 150994944 24 1021 729 j (by decide +kernel)

  have arm0_1 : Evidence B N (1021+729*j) 1 := local_interval filing6109 1021 729 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1902815801+1358954496*j) (17859041+12754584*j) := contact B N 1902815801 1358954496 21 17859041 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (696831+497664*j) (17859041+12754584*j) := contact B N 696831 497664 8 17859041 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original6109 (k : ℕ) (selected : ∃ c ∈ receipts6109, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing6109 k)) : Q P (buyer filing6109 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing6109 k (physical6109 k) c
    (List.all_eq_true.mp checked6109 c mem) h inv below

#print axioms original6109
end

section
open OneFamilyFundedIssuer6110

theorem physical6110 (j : ℕ) : Physical filing6110 j := by
  let B := buyer filing6110 j
  let N : ℕ := 1
  have up : 9*B-1=(1563077177+1358954496*j) := by dsimp[B,buyer,filing6110];omega

  have arm0_0 : Evidence B N (173675242+150994944*j) (559+486*j) := contact B N 173675242 150994944 23 559 486 j (by decide +kernel)

  have arm0_1 : Evidence B N (559+486*j) 1 := local_interval filing6110 559 486 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1563077177+1358954496*j) (14670395+12754584*j) := contact B N 1563077177 1358954496 21 14670395 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (572415+497664*j) (14670395+12754584*j) := contact B N 572415 497664 8 14670395 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original6110 (k : ℕ) (selected : ∃ c ∈ receipts6110, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing6110 k)) : Q P (buyer filing6110 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing6110 k (physical6110 k) c
    (List.all_eq_true.mp checked6110 c mem) h inv below

#print axioms original6110
end

section
open OneFamilyFundedIssuer6111

theorem physical6111 (j : ℕ) : Physical filing6111 j := by
  let B := buyer filing6111 j
  let N : ℕ := 1
  have up : 9*B-1=(2242554425+1358954496*j) := by dsimp[B,buyer,filing6111];omega

  have arm0_0 : Evidence B N (249172714+150994944*j) (802+486*j) := contact B N 249172714 150994944 23 802 486 j (by decide +kernel)

  have arm0_1 : Evidence B N (802+486*j) 1 := local_interval filing6111 802 486 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (2242554425+1358954496*j) (21047687+12754584*j) := contact B N 2242554425 1358954496 21 21047687 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (821247+497664*j) (21047687+12754584*j) := contact B N 821247 497664 8 21047687 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original6111 (k : ℕ) (selected : ∃ c ∈ receipts6111, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing6111 k)) : Q P (buyer filing6111 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing6111 k (physical6111 k) c
    (List.all_eq_true.mp checked6111 c mem) h inv below

#print axioms original6111
end

section
open OneFamilyFundedIssuer6994

theorem physical6994 (j : ℕ) : Physical filing6994 j := by
  let B := buyer filing6994 j
  let N : ℕ := 1
  have up : 9*B-1=(1819366361+1358954496*j) := by dsimp[B,buyer,filing6994];omega

  have arm0_0 : Evidence B N (202151818+150994944*j) (976+729*j) := contact B N 202151818 150994944 24 976 729 j (by decide +kernel)

  have arm0_1 : Evidence B N (976+729*j) 1 := local_interval filing6994 976 729 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1819366361+1358954496*j) (2134478+1594323*j) := contact B N 1819366361 1358954496 24 2134478 1594323 j (by decide +kernel)

  have arm1_1 : Evidence B N (666271+497664*j) (2134478+1594323*j) := contact B N 666271 497664 11 2134478 1594323 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original6994 (k : ℕ) (selected : ∃ c ∈ receipts6994, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing6994 k)) : Q P (buyer filing6994 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing6994 k (physical6994 k) c
    (List.all_eq_true.mp checked6994 c mem) h inv below

#print axioms original6994
end

section
open OneFamilyFundedIssuer7382

theorem physical7382 (j : ℕ) : Physical filing7382 j := by
  let B := buyer filing7382 j
  let N : ℕ := 1
  have up : 9*B-1=(2922031673+2717908992*j) := by dsimp[B,buyer,filing7382];omega

  have arm0_0 : Evidence B N (324670186+301989888*j) (1045+972*j) := contact B N 324670186 301989888 23 1045 972 j (by decide +kernel)

  have arm0_1 : Evidence B N (1045+972*j) 1 := local_interval filing7382 1045 972 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (2922031673+2717908992*j) (15426551+14348907*j) := contact B N 2922031673 2717908992 25 15426551 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (535039+497664*j) (15426551+14348907*j) := contact B N 535039 497664 11 15426551 14348907 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original7382 (k : ℕ) (selected : ∃ c ∈ receipts7382, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing7382 k)) : Q P (buyer filing7382 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing7382 k (physical7382 k) c
    (List.all_eq_true.mp checked7382 c mem) h inv below

#print axioms original7382
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
