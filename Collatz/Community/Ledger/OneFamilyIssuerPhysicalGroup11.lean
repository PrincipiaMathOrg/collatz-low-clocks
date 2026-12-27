import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer16427
import Collatz.Community.Ledger.OneFamilyFundedIssuer16436
import Collatz.Community.Ledger.OneFamilyFundedIssuer16437
import Collatz.Community.Ledger.OneFamilyFundedIssuer16445
import Collatz.Community.Ledger.OneFamilyFundedIssuer16454
import Collatz.Community.Ledger.OneFamilyFundedIssuer16464
import Collatz.Community.Ledger.OneFamilyFundedIssuer16468

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer16427

theorem physical16427 (j : ℕ) : Physical filing16427 j := by
  let B := buyer filing16427 j
  let N : ℕ := 1
  have up : 9*B-1=(330637912505+173946175488*j) := by dsimp[B,buyer,filing16427];omega

  have arm0_0 : Evidence B N (36737545834+19327352832*j) (177368+93312*j) := contact B N 36737545834 19327352832 24 177368 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (177368+93312*j) 1 := local_interval filing16427 177368 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (330637912505+173946175488*j) (109097948+57395628*j) := contact B N 330637912505 173946175488 29 109097948 57395628 j (by decide +kernel)

  have arm1_1 : Evidence B N (5675775+2985984*j) (109097948+57395628*j) := contact B N 5675775 2985984 10 109097948 57395628 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16427 (k : ℕ) (selected : ∃ c ∈ receipts16427, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16427 k)) : Q P (buyer filing16427 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16427 k (physical16427 k) c
    (List.all_eq_true.mp checked16427 c mem) h inv below

#print axioms original16427
end

section
open OneFamilyFundedIssuer16436

theorem physical16436 (j : ℕ) : Physical filing16436 j := by
  let B := buyer filing16436 j
  let N : ℕ := 1
  have up : 9*B-1=(303458822585+173946175488*j) := by dsimp[B,buyer,filing16436];omega

  have arm0_0 : Evidence B N (33717646954+19327352832*j) (162788+93312*j) := contact B N 33717646954 19327352832 24 162788 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (162788+93312*j) 1 := local_interval filing16436 162788 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (303458822585+173946175488*j) (66753254+38263752*j) := contact B N 303458822585 173946175488 28 66753254 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5209215+2985984*j) (66753254+38263752*j) := contact B N 5209215 2985984 9 66753254 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16436 (k : ℕ) (selected : ∃ c ∈ receipts16436, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16436 k)) : Q P (buyer filing16436 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16436 k (physical16436 k) c
    (List.all_eq_true.mp checked16436 c mem) h inv below

#print axioms original16436
end

section
open OneFamilyFundedIssuer16437

theorem physical16437 (j : ℕ) : Physical filing16437 j := by
  let B := buyer filing16437 j
  let N : ℕ := 1
  have up : 9*B-1=(216485734841+173946175488*j) := by dsimp[B,buyer,filing16437];omega

  have arm0_0 : Evidence B N (24053970538+19327352832*j) (116132+93312*j) := contact B N 24053970538 19327352832 24 116132 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (116132+93312*j) 1 := local_interval filing16437 116132 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (216485734841+173946175488*j) (47621378+38263752*j) := contact B N 216485734841 173946175488 28 47621378 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (3716223+2985984*j) (47621378+38263752*j) := contact B N 3716223 2985984 9 47621378 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16437 (k : ℕ) (selected : ∃ c ∈ receipts16437, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16437 k)) : Q P (buyer filing16437 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16437 k (physical16437 k) c
    (List.all_eq_true.mp checked16437 c mem) h inv below

#print axioms original16437
end

section
open OneFamilyFundedIssuer16445

theorem physical16445 (j : ℕ) : Physical filing16445 j := by
  let B := buyer filing16445 j
  let N : ℕ := 1
  have up : 9*B-1=(259972278713+173946175488*j) := by dsimp[B,buyer,filing16445];omega

  have arm0_0 : Evidence B N (28885808746+19327352832*j) (139460+93312*j) := contact B N 28885808746 19327352832 24 139460 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (139460+93312*j) 1 := local_interval filing16445 139460 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (259972278713+173946175488*j) (57187316+38263752*j) := contact B N 259972278713 173946175488 28 57187316 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (4462719+2985984*j) (57187316+38263752*j) := contact B N 4462719 2985984 9 57187316 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16445 (k : ℕ) (selected : ∃ c ∈ receipts16445, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16445 k)) : Q P (buyer filing16445 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16445 k (physical16445 k) c
    (List.all_eq_true.mp checked16445 c mem) h inv below

#print axioms original16445
end

section
open OneFamilyFundedIssuer16454

theorem physical16454 (j : ℕ) : Physical filing16454 j := by
  let B := buyer filing16454 j
  let N : ℕ := 1
  have up : 9*B-1=(346945366457+173946175488*j) := by dsimp[B,buyer,filing16454];omega

  have arm0_0 : Evidence B N (38549485162+19327352832*j) (186116+93312*j) := contact B N 38549485162 19327352832 24 186116 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (186116+93312*j) 1 := local_interval filing16454 186116 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (346945366457+173946175488*j) (76319192+38263752*j) := contact B N 346945366457 173946175488 28 76319192 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5955711+2985984*j) (76319192+38263752*j) := contact B N 5955711 2985984 9 76319192 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16454 (k : ℕ) (selected : ∃ c ∈ receipts16454, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16454 k)) : Q P (buyer filing16454 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16454 k (physical16454 k) c
    (List.all_eq_true.mp checked16454 c mem) h inv below

#print axioms original16454
end

section
open OneFamilyFundedIssuer16464

theorem physical16464 (j : ℕ) : Physical filing16464 j := by
  let B := buyer filing16464 j
  let N : ℕ := 1
  have up : 9*B-1=(195547771385+173946175488*j) := by dsimp[B,buyer,filing16464];omega

  have arm0_0 : Evidence B N (21727530154+19327352832*j) (104900+93312*j) := contact B N 21727530154 19327352832 24 104900 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (104900+93312*j) 1 := local_interval filing16464 104900 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (195547771385+173946175488*j) (43015556+38263752*j) := contact B N 195547771385 173946175488 28 43015556 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (3356799+2985984*j) (43015556+38263752*j) := contact B N 3356799 2985984 9 43015556 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16464 (k : ℕ) (selected : ∃ c ∈ receipts16464, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16464 k)) : Q P (buyer filing16464 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16464 k (physical16464 k) c
    (List.all_eq_true.mp checked16464 c mem) h inv below

#print axioms original16464
end

section
open OneFamilyFundedIssuer16468

theorem physical16468 (j : ℕ) : Physical filing16468 j := by
  let B := buyer filing16468 j
  let N : ℕ := 1
  have up : 9*B-1=(282520859129+173946175488*j) := by dsimp[B,buyer,filing16468];omega

  have arm0_0 : Evidence B N (31391206570+19327352832*j) (151556+93312*j) := contact B N 31391206570 19327352832 24 151556 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (151556+93312*j) 1 := local_interval filing16468 151556 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (282520859129+173946175488*j) (62147432+38263752*j) := contact B N 282520859129 173946175488 28 62147432 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (4849791+2985984*j) (62147432+38263752*j) := contact B N 4849791 2985984 9 62147432 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16468 (k : ℕ) (selected : ∃ c ∈ receipts16468, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16468 k)) : Q P (buyer filing16468 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16468 k (physical16468 k) c
    (List.all_eq_true.mp checked16468 c mem) h inv below

#print axioms original16468
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
