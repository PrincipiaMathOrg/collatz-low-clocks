import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer9599
import Collatz.Community.Ledger.OneFamilyFundedIssuer9600
import Collatz.Community.Ledger.OneFamilyFundedIssuer9630
import Collatz.Community.Ledger.OneFamilyFundedIssuer9631
import Collatz.Community.Ledger.OneFamilyFundedIssuer10368
import Collatz.Community.Ledger.OneFamilyFundedIssuer11083
import Collatz.Community.Ledger.OneFamilyFundedIssuer12123

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer9599

theorem physical9599 (j : ℕ) : Physical filing9599 j := by
  let B := buyer filing9599 j
  let N : ℕ := 1
  have up : 9*B-1=(18078378425+16307453952*j) := by dsimp[B,buyer,filing9599];omega

  have arm0_0 : Evidence B N (2008708714+1811939328*j) (9698+8748*j) := contact B N 2008708714 1811939328 24 9698 8748 j (by decide +kernel)

  have arm0_1 : Evidence B N (9698+8748*j) 1 := local_interval filing9599 9698 8748 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (18078378425+16307453952*j) (4713227+4251528*j) := contact B N 18078378425 16307453952 23 4713227 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (551707+497664*j) (4713227+4251528*j) := contact B N 551707 497664 8 4713227 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9599 (k : ℕ) (selected : ∃ c ∈ receipts9599, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9599 k)) : Q P (buyer filing9599 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9599 k (physical9599 k) c
    (List.all_eq_true.mp checked9599 c mem) h inv below

#print axioms original9599
end

section
open OneFamilyFundedIssuer9600

theorem physical9600 (j : ℕ) : Physical filing9600 j := by
  let B := buyer filing9600 j
  let N : ℕ := 1
  have up : 9*B-1=(26232105401+16307453952*j) := by dsimp[B,buyer,filing9600];omega

  have arm0_0 : Evidence B N (2914678378+1811939328*j) (14072+8748*j) := contact B N 2914678378 1811939328 24 14072 8748 j (by decide +kernel)

  have arm0_1 : Evidence B N (14072+8748*j) 1 := local_interval filing9600 14072 8748 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (26232105401+16307453952*j) (6838991+4251528*j) := contact B N 26232105401 16307453952 23 6838991 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (800539+497664*j) (6838991+4251528*j) := contact B N 800539 497664 8 6838991 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9600 (k : ℕ) (selected : ∃ c ∈ receipts9600, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9600 k)) : Q P (buyer filing9600 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9600 k (physical9600 k) c
    (List.all_eq_true.mp checked9600 c mem) h inv below

#print axioms original9600
end

section
open OneFamilyFundedIssuer9630

theorem physical9630 (j : ℕ) : Physical filing9630 j := by
  let B := buyer filing9630 j
  let N : ℕ := 1
  have up : 9*B-1=(19098682937+10871635968*j) := by dsimp[B,buyer,filing9630];omega

  have arm0_0 : Evidence B N (2122075882+1207959552*j) (7684+4374*j) := contact B N 2122075882 1207959552 26 7684 4374 j (by decide +kernel)

  have arm0_1 : Evidence B N (7684+4374*j) 1 := local_interval filing9630 7684 4374 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (19098682937+10871635968*j) (7468847+4251528*j) := contact B N 19098682937 10871635968 24 7468847 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (874267+497664*j) (7468847+4251528*j) := contact B N 874267 497664 8 7468847 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9630 (k : ℕ) (selected : ∃ c ∈ receipts9630, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9630 k)) : Q P (buyer filing9630 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9630 k (physical9630 k) c
    (List.all_eq_true.mp checked9630 c mem) h inv below

#print axioms original9630
end

section
open OneFamilyFundedIssuer9631

theorem physical9631 (j : ℕ) : Physical filing9631 j := by
  let B := buyer filing9631 j
  let N : ℕ := 1
  have up : 9*B-1=(13662864953+10871635968*j) := by dsimp[B,buyer,filing9631];omega

  have arm0_0 : Evidence B N (1518096106+1207959552*j) (5497+4374*j) := contact B N 1518096106 1207959552 26 5497 4374 j (by decide +kernel)

  have arm0_1 : Evidence B N (5497+4374*j) 1 := local_interval filing9631 5497 4374 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (13662864953+10871635968*j) (5343083+4251528*j) := contact B N 13662864953 10871635968 24 5343083 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (625435+497664*j) (5343083+4251528*j) := contact B N 625435 497664 8 5343083 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9631 (k : ℕ) (selected : ∃ c ∈ receipts9631, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9631 k)) : Q P (buyer filing9631 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9631 k (physical9631 k) c
    (List.all_eq_true.mp checked9631 c mem) h inv below

#print axioms original9631
end

section
open OneFamilyFundedIssuer10368

theorem physical10368 (j : ℕ) : Physical filing10368 j := by
  let B := buyer filing10368 j
  let N : ℕ := 1
  have up : 9*B-1=(50494555097+43486543872*j) := by dsimp[B,buyer,filing10368];omega

  have arm0_0 : Evidence B N (5610506122+4831838208*j) (22855+19683*j) := contact B N 5610506122 4831838208 29 22855 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (22855+19683*j) 1 := local_interval filing10368 22855 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (50494555097+43486543872*j) (1645559+1417176*j) := contact B N 50494555097 43486543872 26 1645559 1417176 j (by decide +kernel)

  have arm1_1 : Evidence B N (577863+497664*j) (1645559+1417176*j) := contact B N 577863 497664 8 1645559 1417176 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original10368 (k : ℕ) (selected : ∃ c ∈ receipts10368, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing10368 k)) : Q P (buyer filing10368 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing10368 k (physical10368 k) c
    (List.all_eq_true.mp checked10368 c mem) h inv below

#print axioms original10368
end

section
open OneFamilyFundedIssuer11083

theorem physical11083 (j : ℕ) : Physical filing11083 j := by
  let B := buyer filing11083 j
  let N : ℕ := 1
  have up : 9*B-1=(76346126297+43486543872*j) := by dsimp[B,buyer,filing11083];omega

  have arm0_0 : Evidence B N (8482902922+4831838208*j) (34556+19683*j) := contact B N 8482902922 4831838208 29 34556 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (34556+19683*j) 1 := local_interval filing11083 34556 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (76346126297+43486543872*j) (7464095+4251528*j) := contact B N 76346126297 43486543872 26 7464095 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (873711+497664*j) (7464095+4251528*j) := contact B N 873711 497664 8 7464095 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original11083 (k : ℕ) (selected : ∃ c ∈ receipts11083, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing11083 k)) : Q P (buyer filing11083 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing11083 k (physical11083 k) c
    (List.all_eq_true.mp checked11083 c mem) h inv below

#print axioms original11083
end

section
open OneFamilyFundedIssuer12123

theorem physical12123 (j : ℕ) : Physical filing12123 j := by
  let B := buyer filing12123 j
  let N : ℕ := 1
  have up : 9*B-1=(8215243001+5435817984*j) := by dsimp[B,buyer,filing12123];omega

  have arm0_0 : Evidence B N (912804778+603979776*j) (2938+1944*j) := contact B N 912804778 603979776 23 2938 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (2938+1944*j) 1 := local_interval filing12123 2938 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (8215243001+5435817984*j) (19276217+12754584*j) := contact B N 8215243001 5435817984 23 19276217 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (752127+497664*j) (19276217+12754584*j) := contact B N 752127 497664 8 19276217 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12123 (k : ℕ) (selected : ∃ c ∈ receipts12123, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12123 k)) : Q P (buyer filing12123 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12123 k (physical12123 k) c
    (List.all_eq_true.mp checked12123 c mem) h inv below

#print axioms original12123
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
