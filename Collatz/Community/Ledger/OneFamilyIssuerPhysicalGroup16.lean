import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer18278
import Collatz.Community.Ledger.OneFamilyFundedIssuer18279
import Collatz.Community.Ledger.OneFamilyFundedIssuer18428
import Collatz.Community.Ledger.OneFamilyFundedIssuer18436
import Collatz.Community.Ledger.OneFamilyFundedIssuer18439
import Collatz.Community.Ledger.OneFamilyFundedIssuer18440
import Collatz.Community.Ledger.OneFamilyFundedIssuer18441

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer18278

theorem physical18278 (j : ℕ) : Physical filing18278 j := by
  let B := buyer filing18278 j
  let N : ℕ := 1
  have up : 9*B-1=(11114341050329+5566277615616*j) := by dsimp[B,buyer,filing18278];omega

  have arm0_0 : Evidence B N (1234926783370+618475290624*j) (35773183+17915904*j) := contact B N 1234926783370 618475290624 23 35773183 17915904 j (by decide +kernel)

  have arm1_0 : Evidence B N (11114341050329+5566277615616*j) (4244572+2125764*j) := contact B N 11114341050329 5566277615616 34 4244572 2125764 j (by decide +kernel)

  have arm1_1 : Evidence B N (4244572+2125764*j) 1 := local_interval filing18278 4244572 2125764 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨arm0_0,(arm1_0.join arm1_1)⟩

theorem original18278 (k : ℕ) (selected : ∃ c ∈ receipts18278, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18278 k)) : Q P (buyer filing18278 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18278 k (physical18278 k) c
    (List.all_eq_true.mp checked18278 c mem) h inv below

#print axioms original18278
end

section
open OneFamilyFundedIssuer18279

theorem physical18279 (j : ℕ) : Physical filing18279 j := by
  let B := buyer filing18279 j
  let N : ℕ := 1
  have up : 9*B-1=(8182310048729+5566277615616*j) := by dsimp[B,buyer,filing18279];omega

  have arm0_0 : Evidence B N (909145560970+618475290624*j) (26335999+17915904*j) := contact B N 909145560970 618475290624 23 26335999 17915904 j (by decide +kernel)

  have arm1_0 : Evidence B N (8182310048729+5566277615616*j) (3124828+2125764*j) := contact B N 8182310048729 5566277615616 34 3124828 2125764 j (by decide +kernel)

  have arm1_1 : Evidence B N (3124828+2125764*j) 1 := local_interval filing18279 3124828 2125764 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨arm0_0,(arm1_0.join arm1_1)⟩

theorem original18279 (k : ℕ) (selected : ∃ c ∈ receipts18279, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18279 k)) : Q P (buyer filing18279 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18279 k (physical18279 k) c
    (List.all_eq_true.mp checked18279 c mem) h inv below

#print axioms original18279
end

section
open OneFamilyFundedIssuer18428

theorem physical18428 (j : ℕ) : Physical filing18428 j := by
  let B := buyer filing18428 j
  let N : ℕ := 1
  have up : 9*B-1=(15518688935417+11132555231232*j) := by dsimp[B,buyer,filing18428];omega

  have arm0_0 : Evidence B N (1724298770602+1236950581248*j) (7902127+5668704*j) := contact B N 1724298770602 1236950581248 32 7902127 5668704 j (by decide +kernel)

  have arm0_1 : Evidence B N (7902127+5668704*j) 1 := local_interval filing18428 7902127 5668704 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (15518688935417+11132555231232*j) (240027077+172186884*j) := contact B N 15518688935417 11132555231232 35 240027077 172186884 j (by decide +kernel)

  have arm1_1 : Evidence B N (24974619+17915904*j) (240027077+172186884*j) := contact B N 24974619 17915904 11 240027077 172186884 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18428 (k : ℕ) (selected : ∃ c ∈ receipts18428, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18428 k)) : Q P (buyer filing18428 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18428 k (physical18428 k) c
    (List.all_eq_true.mp checked18428 c mem) h inv below

#print axioms original18428
end

section
open OneFamilyFundedIssuer18436

theorem physical18436 (j : ℕ) : Physical filing18436 j := by
  let B := buyer filing18436 j
  let N : ℕ := 1
  have up : 9*B-1=(20389368097241+11132555231232*j) := by dsimp[B,buyer,filing18436];omega

  have arm0_0 : Evidence B N (2265485344138+1236950581248*j) (10382279+5668704*j) := contact B N 2265485344138 1236950581248 32 10382279 5668704 j (by decide +kernel)

  have arm0_1 : Evidence B N (10382279+5668704*j) 1 := local_interval filing18436 10382279 5668704 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (20389368097241+11132555231232*j) (62293673+34012224*j) := contact B N 20389368097241 11132555231232 31 62293673 34012224 j (by decide +kernel)

  have arm1_1 : Evidence B N (32813127+17915904*j) (62293673+34012224*j) := contact B N 32813127 17915904 7 62293673 34012224 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18436 (k : ℕ) (selected : ∃ c ∈ receipts18436, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18436 k)) : Q P (buyer filing18436 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18436 k (physical18436 k) c
    (List.all_eq_true.mp checked18436 c mem) h inv below

#print axioms original18436
end

section
open OneFamilyFundedIssuer18439

theorem physical18439 (j : ℕ) : Physical filing18439 j := by
  let B := buyer filing18439 j
  let N : ℕ := 1
  have up : 9*B-1=(10629638969705+5566277615616*j) := by dsimp[B,buyer,filing18439];omega

  have arm0_0 : Evidence B N (1181070996634+618475290624*j) (5412619+2834352*j) := contact B N 1181070996634 618475290624 32 5412619 2834352 j (by decide +kernel)

  have arm0_1 : Evidence B N (5412619+2834352*j) 1 := local_interval filing18439 5412619 2834352 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (10629638969705+5566277615616*j) (146140706+76527504*j) := contact B N 10629638969705 5566277615616 32 146140706 76527504 j (by decide +kernel)

  have arm1_1 : Evidence B N (34213095+17915904*j) (146140706+76527504*j) := contact B N 34213095 17915904 9 146140706 76527504 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18439 (k : ℕ) (selected : ∃ c ∈ receipts18439, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18439 k)) : Q P (buyer filing18439 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18439 k (physical18439 k) c
    (List.all_eq_true.mp checked18439 c mem) h inv below

#print axioms original18439
end

section
open OneFamilyFundedIssuer18440

theorem physical18440 (j : ℕ) : Physical filing18440 j := by
  let B := buyer filing18440 j
  let N : ℕ := 1
  have up : 9*B-1=(7498607810921+5566277615616*j) := by dsimp[B,buyer,filing18440];omega

  have arm0_0 : Evidence B N (833178645658+618475290624*j) (3818296+2834352*j) := contact B N 833178645658 618475290624 32 3818296 2834352 j (by decide +kernel)

  have arm0_1 : Evidence B N (3818296+2834352*j) 1 := local_interval filing18440 3818296 2834352 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (7498607810921+5566277615616*j) (103093985+76527504*j) := contact B N 7498607810921 5566277615616 32 103093985 76527504 j (by decide +kernel)

  have arm1_1 : Evidence B N (24135399+17915904*j) (103093985+76527504*j) := contact B N 24135399 17915904 9 103093985 76527504 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18440 (k : ℕ) (selected : ∃ c ∈ receipts18440, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18440 k)) : Q P (buyer filing18440 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18440 k (physical18440 k) c
    (List.all_eq_true.mp checked18440 c mem) h inv below

#print axioms original18440
end

section
open OneFamilyFundedIssuer18441

theorem physical18441 (j : ℕ) : Physical filing18441 j := by
  let B := buyer filing18441 j
  let N : ℕ := 1
  have up : 9*B-1=(9585961916777+5566277615616*j) := by dsimp[B,buyer,filing18441];omega

  have arm0_0 : Evidence B N (1065106879642+618475290624*j) (4881178+2834352*j) := contact B N 1065106879642 618475290624 32 4881178 2834352 j (by decide +kernel)

  have arm0_1 : Evidence B N (4881178+2834352*j) 1 := local_interval filing18441 4881178 2834352 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (9585961916777+5566277615616*j) (131791799+76527504*j) := contact B N 9585961916777 5566277615616 32 131791799 76527504 j (by decide +kernel)

  have arm1_1 : Evidence B N (30853863+17915904*j) (131791799+76527504*j) := contact B N 30853863 17915904 9 131791799 76527504 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18441 (k : ℕ) (selected : ∃ c ∈ receipts18441, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18441 k)) : Q P (buyer filing18441 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18441 k (physical18441 k) c
    (List.all_eq_true.mp checked18441 c mem) h inv below

#print axioms original18441
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
