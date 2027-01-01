import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer12130
import Collatz.Community.Ledger.OneFamilyFundedIssuer12131
import Collatz.Community.Ledger.OneFamilyFundedIssuer12158
import Collatz.Community.Ledger.OneFamilyFundedIssuer12165
import Collatz.Community.Ledger.OneFamilyFundedIssuer12173
import Collatz.Community.Ledger.OneFamilyFundedIssuer12174
import Collatz.Community.Ledger.OneFamilyFundedIssuer14077

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer12130

theorem physical12130 (j : ℕ) : Physical filing12130 j := by
  let B := buyer filing12130 j
  let N : ℕ := 1
  have up : 9*B-1=(9574197497+5435817984*j) := by dsimp[B,buyer,filing12130];omega

  have arm0_0 : Evidence B N (1063799722+603979776*j) (3424+1944*j) := contact B N 1063799722 603979776 23 3424 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (3424+1944*j) 1 := local_interval filing12130 3424 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (9574197497+5435817984*j) (22464863+12754584*j) := contact B N 9574197497 5435817984 23 22464863 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (876543+497664*j) (22464863+12754584*j) := contact B N 876543 497664 8 22464863 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12130 (k : ℕ) (selected : ∃ c ∈ receipts12130, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12130 k)) : Q P (buyer filing12130 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12130 k (physical12130 k) c
    (List.all_eq_true.mp checked12130 c mem) h inv below

#print axioms original12130
end

section
open OneFamilyFundedIssuer12131

theorem physical12131 (j : ℕ) : Physical filing12131 j := by
  let B := buyer filing12131 j
  let N : ℕ := 1
  have up : 9*B-1=(6856288505+5435817984*j) := by dsimp[B,buyer,filing12131];omega

  have arm0_0 : Evidence B N (761809834+603979776*j) (2452+1944*j) := contact B N 761809834 603979776 23 2452 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (2452+1944*j) 1 := local_interval filing12131 2452 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (6856288505+5435817984*j) (16087571+12754584*j) := contact B N 6856288505 5435817984 23 16087571 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (627711+497664*j) (16087571+12754584*j) := contact B N 627711 497664 8 16087571 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12131 (k : ℕ) (selected : ∃ c ∈ receipts12131, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12131 k)) : Q P (buyer filing12131 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12131 k (physical12131 k) c
    (List.all_eq_true.mp checked12131 c mem) h inv below

#print axioms original12131
end

section
open OneFamilyFundedIssuer12158

theorem physical12158 (j : ℕ) : Physical filing12158 j := by
  let B := buyer filing12158 j
  let N : ℕ := 1
  have up : 9*B-1=(7535765753+5435817984*j) := by dsimp[B,buyer,filing12158];omega

  have arm0_0 : Evidence B N (837307306+603979776*j) (2695+1944*j) := contact B N 837307306 603979776 23 2695 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (2695+1944*j) 1 := local_interval filing12158 2695 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (7535765753+5435817984*j) (17681894+12754584*j) := contact B N 7535765753 5435817984 23 17681894 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (689919+497664*j) (17681894+12754584*j) := contact B N 689919 497664 8 17681894 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12158 (k : ℕ) (selected : ∃ c ∈ receipts12158, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12158 k)) : Q P (buyer filing12158 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12158 k (physical12158 k) c
    (List.all_eq_true.mp checked12158 c mem) h inv below

#print axioms original12158
end

section
open OneFamilyFundedIssuer12165

theorem physical12165 (j : ℕ) : Physical filing12165 j := by
  let B := buyer filing12165 j
  let N : ℕ := 1
  have up : 9*B-1=(10253674745+5435817984*j) := by dsimp[B,buyer,filing12165];omega

  have arm0_0 : Evidence B N (1139297194+603979776*j) (3667+1944*j) := contact B N 1139297194 603979776 23 3667 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (3667+1944*j) 1 := local_interval filing12165 3667 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (10253674745+5435817984*j) (24059186+12754584*j) := contact B N 10253674745 5435817984 23 24059186 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (938751+497664*j) (24059186+12754584*j) := contact B N 938751 497664 8 24059186 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12165 (k : ℕ) (selected : ∃ c ∈ receipts12165, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12165 k)) : Q P (buyer filing12165 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12165 k (physical12165 k) c
    (List.all_eq_true.mp checked12165 c mem) h inv below

#print axioms original12165
end

section
open OneFamilyFundedIssuer12173

theorem physical12173 (j : ℕ) : Physical filing12173 j := by
  let B := buyer filing12173 j
  let N : ℕ := 1
  have up : 9*B-1=(9171544553+5435817984*j) := by dsimp[B,buyer,filing12173];omega

  have arm0_0 : Evidence B N (1019060506+603979776*j) (3280+1944*j) := contact B N 1019060506 603979776 23 3280 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (3280+1944*j) 1 := local_interval filing12173 3280 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (9171544553+5435817984*j) (48420179+28697814*j) := contact B N 9171544553 5435817984 25 48420179 28697814 j (by decide +kernel)

  have arm1_1 : Evidence B N (839679+497664*j) (48420179+28697814*j) := contact B N 839679 497664 10 48420179 28697814 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12173 (k : ℕ) (selected : ∃ c ∈ receipts12173, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12173 k)) : Q P (buyer filing12173 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12173 k (physical12173 k) c
    (List.all_eq_true.mp checked12173 c mem) h inv below

#print axioms original12173
end

section
open OneFamilyFundedIssuer12174

theorem physical12174 (j : ℕ) : Physical filing12174 j := by
  let B := buyer filing12174 j
  let N : ℕ := 1
  have up : 9*B-1=(6453635561+5435817984*j) := by dsimp[B,buyer,filing12174];omega

  have arm0_0 : Evidence B N (717070618+603979776*j) (2308+1944*j) := contact B N 717070618 603979776 23 2308 1944 j (by decide +kernel)

  have arm0_1 : Evidence B N (2308+1944*j) 1 := local_interval filing12174 2308 1944 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (6453635561+5435817984*j) (34071272+28697814*j) := contact B N 6453635561 5435817984 25 34071272 28697814 j (by decide +kernel)

  have arm1_1 : Evidence B N (590847+497664*j) (34071272+28697814*j) := contact B N 590847 497664 10 34071272 28697814 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original12174 (k : ℕ) (selected : ∃ c ∈ receipts12174, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing12174 k)) : Q P (buyer filing12174 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing12174 k (physical12174 k) c
    (List.all_eq_true.mp checked12174 c mem) h inv below

#print axioms original12174
end

section
open OneFamilyFundedIssuer14077

theorem physical14077 (j : ℕ) : Physical filing14077 j := by
  let B := buyer filing14077 j
  let N : ℕ := 1
  have up : 9*B-1=(17048447225+10871635968*j) := by dsimp[B,buyer,filing14077];omega

  have arm0_0 : Evidence B N (1894271914+1207959552*j) (6097+3888*j) := contact B N 1894271914 1207959552 23 6097 3888 j (by decide +kernel)

  have arm0_1 : Evidence B N (6097+3888*j) 1 := local_interval filing14077 6097 3888 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (17048447225+10871635968*j) (10000604+6377292*j) := contact B N 17048447225 10871635968 25 10000604 6377292 j (by decide +kernel)

  have arm1_1 : Evidence B N (780415+497664*j) (10000604+6377292*j) := contact B N 780415 497664 9 10000604 6377292 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original14077 (k : ℕ) (selected : ∃ c ∈ receipts14077, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing14077 k)) : Q P (buyer filing14077 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing14077 k (physical14077 k) c
    (List.all_eq_true.mp checked14077 c mem) h inv below

#print axioms original14077
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
