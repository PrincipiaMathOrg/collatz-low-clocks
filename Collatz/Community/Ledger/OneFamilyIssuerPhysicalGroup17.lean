import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer18466
import Collatz.Community.Ledger.OneFamilyFundedIssuer18626
import Collatz.Community.Ledger.OneFamilyFundedIssuer18627
import Collatz.Community.Ledger.OneFamilyFundedIssuer18629
import Collatz.Community.Ledger.OneFamilyFundedIssuer18630
import Collatz.Community.Ledger.OneFamilyFundedIssuer18633
import Collatz.Community.Ledger.OneFamilyFundedIssuer18644

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer18466

theorem physical18466 (j : ℕ) : Physical filing18466 j := by
  let B := buyer filing18466 j
  let N : ℕ := 1
  have up : 9*B-1=(20991731520473+11132555231232*j) := by dsimp[B,buyer,filing18466];omega

  have arm0_0 : Evidence B N (2332414613386+1236950581248*j) (33782527+17915904*j) := contact B N 2332414613386 1236950581248 24 33782527 17915904 j (by decide +kernel)

  have arm1_0 : Evidence B N (20991731520473+11132555231232*j) (8016752+4251528*j) := contact B N 20991731520473 11132555231232 34 8016752 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (8016752+4251528*j) 1 := local_interval filing18466 8016752 4251528 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨arm0_0,(arm1_0.join arm1_1)⟩

theorem original18466 (k : ℕ) (selected : ∃ c ∈ receipts18466, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18466 k)) : Q P (buyer filing18466 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18466 k (physical18466 k) c
    (List.all_eq_true.mp checked18466 c mem) h inv below

#print axioms original18466
end

section
open OneFamilyFundedIssuer18626

theorem physical18626 (j : ℕ) : Physical filing18626 j := by
  let B := buyer filing18626 j
  let N : ℕ := 1
  have up : 9*B-1=(77914342101977+44530220924928*j) := by dsimp[B,buyer,filing18626];omega

  have arm0_0 : Evidence B N (8657149122442+4947802324992*j) (23510537+13436928*j) := contact B N 8657149122442 4947802324992 28 23510537 13436928 j (by decide +kernel)

  have arm0_1 : Evidence B N (23510537+13436928*j) 1 := local_interval filing18626 23510537 13436928 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (77914342101977+44530220924928*j) (634784498+362797056*j) := contact B N 77914342101977 44530220924928 28 634784498 362797056 j (by decide +kernel)

  have arm1_1 : Evidence B N (188084295+107495424*j) (634784498+362797056*j) := contact B N 188084295 107495424 3 634784498 362797056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18626 (k : ℕ) (selected : ∃ c ∈ receipts18626, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18626 k)) : Q P (buyer filing18626 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18626 k (physical18626 k) c
    (List.all_eq_true.mp checked18626 c mem) h inv below

#print axioms original18626
end

section
open OneFamilyFundedIssuer18627

theorem physical18627 (j : ℕ) : Physical filing18627 j := by
  let B := buyer filing18627 j
  let N : ℕ := 1
  have up : 9*B-1=(55649231639513+44530220924928*j) := by dsimp[B,buyer,filing18627];omega

  have arm0_0 : Evidence B N (6183247959946+4947802324992*j) (16792073+13436928*j) := contact B N 6183247959946 4947802324992 28 16792073 13436928 j (by decide +kernel)

  have arm0_1 : Evidence B N (16792073+13436928*j) 1 := local_interval filing18627 16792073 13436928 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (55649231639513+44530220924928*j) (453385970+362797056*j) := contact B N 55649231639513 44530220924928 28 453385970 362797056 j (by decide +kernel)

  have arm1_1 : Evidence B N (134336583+107495424*j) (453385970+362797056*j) := contact B N 134336583 107495424 3 453385970 362797056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18627 (k : ℕ) (selected : ∃ c ∈ receipts18627, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18627 k)) : Q P (buyer filing18627 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18627 k (physical18627 k) c
    (List.all_eq_true.mp checked18627 c mem) h inv below

#print axioms original18627
end

section
open OneFamilyFundedIssuer18629

theorem physical18629 (j : ℕ) : Physical filing18629 j := by
  let B := buyer filing18629 j
  let N : ℕ := 1
  have up : 9*B-1=(848885132249+695784701952*j) := by dsimp[B,buyer,filing18629];omega

  have arm0_0 : Evidence B N (94320570250+77309411328*j) (432253+354294*j) := contact B N 94320570250 77309411328 32 432253 354294 j (by decide +kernel)

  have arm0_1 : Evidence B N (432253+354294*j) 1 := local_interval filing18629 432253 354294 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (848885132249+695784701952*j) (331970177+272097792*j) := contact B N 848885132249 695784701952 24 331970177 272097792 j (by decide +kernel)

  have arm1_1 : Evidence B N (131148711+107495424*j) (331970177+272097792*j) := contact B N 131148711 107495424 5 331970177 272097792 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18629 (k : ℕ) (selected : ∃ c ∈ receipts18629, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18629 k)) : Q P (buyer filing18629 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18629 k (physical18629 k) c
    (List.all_eq_true.mp checked18629 c mem) h inv below

#print axioms original18629
end

section
open OneFamilyFundedIssuer18630

theorem physical18630 (j : ℕ) : Physical filing18630 j := by
  let B := buyer filing18630 j
  let N : ℕ := 1
  have up : 9*B-1=(8646506932697+5566277615616*j) := by dsimp[B,buyer,filing18630];omega

  have arm0_0 : Evidence B N (960722992522+618475290624*j) (3913606+2519424*j) := contact B N 960722992522 618475290624 29 3913606 2519424 j (by decide +kernel)

  have arm0_1 : Evidence B N (3913606+2519424*j) 1 := local_interval filing18630 3913606 2519424 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (8646506932697+5566277615616*j) (422669441+272097792*j) := contact B N 8646506932697 5566277615616 27 422669441 272097792 j (by decide +kernel)

  have arm1_1 : Evidence B N (166980519+107495424*j) (422669441+272097792*j) := contact B N 166980519 107495424 5 422669441 272097792 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18630 (k : ℕ) (selected : ∃ c ∈ receipts18630, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18630 k)) : Q P (buyer filing18630 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18630 k (physical18630 k) c
    (List.all_eq_true.mp checked18630 c mem) h inv below

#print axioms original18630
end

section
open OneFamilyFundedIssuer18633

theorem physical18633 (j : ℕ) : Physical filing18633 j := by
  let B := buyer filing18633 j
  let N : ℕ := 1
  have up : 9*B-1=(1852389088217+1391569403904*j) := by dsimp[B,buyer,filing18633];omega

  have arm0_0 : Evidence B N (205821009802+154618822656*j) (943238+708588*j) := contact B N 205821009802 154618822656 32 943238 708588 j (by decide +kernel)

  have arm0_1 : Evidence B N (943238+708588*j) 1 := local_interval filing18633 943238 708588 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1852389088217+1391569403904*j) (482937686+362797056*j) := contact B N 1852389088217 1391569403904 23 482937686 362797056 j (by decide +kernel)

  have arm1_1 : Evidence B N (143092647+107495424*j) (482937686+362797056*j) := contact B N 143092647 107495424 3 482937686 362797056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18633 (k : ℕ) (selected : ∃ c ∈ receipts18633, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18633 k)) : Q P (buyer filing18633 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18633 k (physical18633 k) c
    (List.all_eq_true.mp checked18633 c mem) h inv below

#print axioms original18633
end

section
open OneFamilyFundedIssuer18644

theorem physical18644 (j : ℕ) : Physical filing18644 j := by
  let B := buyer filing18644 j
  let N : ℕ := 1
  have up : 9*B-1=(26497664843705+22265110462464*j) := by dsimp[B,buyer,filing18644];omega

  have arm0_0 : Evidence B N (2944184982634+2473901162496*j) (8995085+7558272*j) := contact B N 2944184982634 2473901162496 31 8995085 7558272 j (by decide +kernel)

  have arm0_1 : Evidence B N (8995085+7558272*j) 1 := local_interval filing18644 8995085 7558272 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (26497664843705+22265110462464*j) (485734583+408146688*j) := contact B N 26497664843705 22265110462464 30 485734583 408146688 j (by decide +kernel)

  have arm1_1 : Evidence B N (127930095+107495424*j) (485734583+408146688*j) := contact B N 127930095 107495424 6 485734583 408146688 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18644 (k : ℕ) (selected : ∃ c ∈ receipts18644, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18644 k)) : Q P (buyer filing18644 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18644 k (physical18644 k) c
    (List.all_eq_true.mp checked18644 c mem) h inv below

#print axioms original18644
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
