import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer7385
import Collatz.Community.Ledger.OneFamilyFundedIssuer8132
import Collatz.Community.Ledger.OneFamilyFundedIssuer8143
import Collatz.Community.Ledger.OneFamilyFundedIssuer8147
import Collatz.Community.Ledger.OneFamilyFundedIssuer8206
import Collatz.Community.Ledger.OneFamilyFundedIssuer8253
import Collatz.Community.Ledger.OneFamilyFundedIssuer8409

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer7385

theorem physical7385 (j : ℕ) : Physical filing7385 j := by
  let B := buyer filing7385 j
  let N : ℕ := 1
  have up : 9*B-1=(4790594105+2717908992*j) := by dsimp[B,buyer,filing7385];omega

  have arm0_0 : Evidence B N (532288234+301989888*j) (2570+1458*j) := contact B N 532288234 301989888 24 2570 1458 j (by decide +kernel)

  have arm0_1 : Evidence B N (2570+1458*j) 1 := local_interval filing7385 2570 1458 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (4790594105+2717908992*j) (11240633+6377292*j) := contact B N 4790594105 2717908992 23 11240633 6377292 j (by decide +kernel)

  have arm1_1 : Evidence B N (877183+497664*j) (11240633+6377292*j) := contact B N 877183 497664 9 11240633 6377292 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original7385 (k : ℕ) (selected : ∃ c ∈ receipts7385, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing7385 k)) : Q P (buyer filing7385 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing7385 k (physical7385 k) c
    (List.all_eq_true.mp checked7385 c mem) h inv below

#print axioms original7385
end

section
open OneFamilyFundedIssuer8132

theorem physical8132 (j : ℕ) : Physical filing8132 j := by
  let B := buyer filing8132 j
  let N : ℕ := 1
  have up : 9*B-1=(37447983593+21743271936*j) := by dsimp[B,buyer,filing8132];omega

  have arm0_0 : Evidence B N (4160887066+2415919104*j) (11300+6561*j) := contact B N 4160887066 2415919104 28 11300 6561 j (by decide +kernel)

  have arm0_1 : Evidence B N (11300+6561*j) 1 := local_interval filing8132 11300 6561 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (37447983593+21743271936*j) (7322318+4251528*j) := contact B N 37447983593 21743271936 25 7322318 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (857115+497664*j) (7322318+4251528*j) := contact B N 857115 497664 8 7322318 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8132 (k : ℕ) (selected : ∃ c ∈ receipts8132, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8132 k)) : Q P (buyer filing8132 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8132 k (physical8132 k) c
    (List.all_eq_true.mp checked8132 c mem) h inv below

#print axioms original8132
end

section
open OneFamilyFundedIssuer8143

theorem physical8143 (j : ℕ) : Physical filing8143 j := by
  let B := buyer filing8143 j
  let N : ℕ := 1
  have up : 9*B-1=(29294256617+21743271936*j) := by dsimp[B,buyer,filing8143];omega

  have arm0_0 : Evidence B N (3254917402+2415919104*j) (11786+8748*j) := contact B N 3254917402 2415919104 26 11786 8748 j (by decide +kernel)

  have arm0_1 : Evidence B N (11786+8748*j) 1 := local_interval filing8143 11786 8748 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (29294256617+21743271936*j) (5727995+4251528*j) := contact B N 29294256617 21743271936 25 5727995 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (670491+497664*j) (5727995+4251528*j) := contact B N 670491 497664 8 5727995 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8143 (k : ℕ) (selected : ∃ c ∈ receipts8143, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8143 k)) : Q P (buyer filing8143 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8143 k (physical8143 k) c
    (List.all_eq_true.mp checked8143 c mem) h inv below

#print axioms original8143
end

section
open OneFamilyFundedIssuer8147

theorem physical8147 (j : ℕ) : Physical filing8147 j := by
  let B := buyer filing8147 j
  let N : ℕ := 1
  have up : 9*B-1=(23858438633+21743271936*j) := by dsimp[B,buyer,filing8147];omega

  have arm0_0 : Evidence B N (2650937626+2415919104*j) (9599+8748*j) := contact B N 2650937626 2415919104 26 9599 8748 j (by decide +kernel)

  have arm0_1 : Evidence B N (9599+8748*j) 1 := local_interval filing8147 9599 8748 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (23858438633+21743271936*j) (4665113+4251528*j) := contact B N 23858438633 21743271936 25 4665113 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (546075+497664*j) (4665113+4251528*j) := contact B N 546075 497664 8 4665113 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8147 (k : ℕ) (selected : ∃ c ∈ receipts8147, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8147 k)) : Q P (buyer filing8147 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8147 k (physical8147 k) c
    (List.all_eq_true.mp checked8147 c mem) h inv below

#print axioms original8147
end

section
open OneFamilyFundedIssuer8206

theorem physical8206 (j : ℕ) : Physical filing8206 j := by
  let B := buyer filing8206 j
  let N : ℕ := 1
  have up : 9*B-1=(54763306937+43486543872*j) := by dsimp[B,buyer,filing8206];omega

  have arm0_0 : Evidence B N (6084811882+4831838208*j) (22033+17496*j) := contact B N 6084811882 4831838208 26 22033 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (22033+17496*j) 1 := local_interval filing8206 22033 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (54763306937+43486543872*j) (4015514+3188646*j) := contact B N 54763306937 43486543872 28 4015514 3188646 j (by decide +kernel)

  have arm1_1 : Evidence B N (626715+497664*j) (4015514+3188646*j) := contact B N 626715 497664 10 4015514 3188646 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8206 (k : ℕ) (selected : ∃ c ∈ receipts8206, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8206 k)) : Q P (buyer filing8206 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8206 k (physical8206 k) c
    (List.all_eq_true.mp checked8206 c mem) h inv below

#print axioms original8206
end

section
open OneFamilyFundedIssuer8253

theorem physical8253 (j : ℕ) : Physical filing8253 j := by
  let B := buyer filing8253 j
  let N : ℕ := 1
  have up : 9*B-1=(49327488953+43486543872*j) := by dsimp[B,buyer,filing8253];omega

  have arm0_0 : Evidence B N (5480832106+4831838208*j) (19846+17496*j) := contact B N 5480832106 4831838208 26 19846 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (19846+17496*j) 1 := local_interval filing8253 19846 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (49327488953+43486543872*j) (5425400+4782969*j) := contact B N 49327488953 43486543872 29 5425400 4782969 j (by decide +kernel)

  have arm1_1 : Evidence B N (564507+497664*j) (5425400+4782969*j) := contact B N 564507 497664 11 5425400 4782969 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8253 (k : ℕ) (selected : ∃ c ∈ receipts8253, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8253 k)) : Q P (buyer filing8253 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8253 k (physical8253 k) c
    (List.all_eq_true.mp checked8253 c mem) h inv below

#print axioms original8253
end

section
open OneFamilyFundedIssuer8409

theorem physical8409 (j : ℕ) : Physical filing8409 j := by
  let B := buyer filing8409 j
  let N : ℕ := 1
  have up : 9*B-1=(47968534457+43486543872*j) := by dsimp[B,buyer,filing8409];omega

  have arm0_0 : Evidence B N (5329837162+4831838208*j) (21712+19683*j) := contact B N 5329837162 4831838208 29 21712 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (21712+19683*j) 1 := local_interval filing8409 21712 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (47968534457+43486543872*j) (1563239+1417176*j) := contact B N 47968534457 43486543872 26 1563239 1417176 j (by decide +kernel)

  have arm1_1 : Evidence B N (548955+497664*j) (1563239+1417176*j) := contact B N 548955 497664 8 1563239 1417176 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original8409 (k : ℕ) (selected : ∃ c ∈ receipts8409, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing8409 k)) : Q P (buyer filing8409 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing8409 k (physical8409 k) c
    (List.all_eq_true.mp checked8409 c mem) h inv below

#print axioms original8409
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
