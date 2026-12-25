import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer15660
import Collatz.Community.Ledger.OneFamilyFundedIssuer15667
import Collatz.Community.Ledger.OneFamilyFundedIssuer15668
import Collatz.Community.Ledger.OneFamilyFundedIssuer15671
import Collatz.Community.Ledger.OneFamilyFundedIssuer15683
import Collatz.Community.Ledger.OneFamilyFundedIssuer15686
import Collatz.Community.Ledger.OneFamilyFundedIssuer15718

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer15660

theorem physical15660 (j : ℕ) : Physical filing15660 j := by
  let B := buyer filing15660 j
  let N : ℕ := 1
  have up : 9*B-1=(691135120601+347892350976*j) := by dsimp[B,buyer,filing15660];omega

  have arm0_0 : Evidence B N (76792791178+38654705664*j) (208549+104976*j) := contact B N 76792791178 38654705664 28 208549 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (208549+104976*j) 1 := local_interval filing15660 208549 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (691135120601+347892350976*j) (50677406+25509168*j) := contact B N 691135120601 347892350976 28 50677406 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (5932059+2985984*j) (50677406+25509168*j) := contact B N 5932059 2985984 8 50677406 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15660 (k : ℕ) (selected : ∃ c ∈ receipts15660, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15660 k)) : Q P (buyer filing15660 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15660 k (physical15660 k) c
    (List.all_eq_true.mp checked15660 c mem) h inv below

#print axioms original15660
end

section
open OneFamilyFundedIssuer15667

theorem physical15667 (j : ℕ) : Physical filing15667 j := by
  let B := buyer filing15667 j
  let N : ℕ := 1
  have up : 9*B-1=(242488347065+173946175488*j) := by dsimp[B,buyer,filing15667];omega

  have arm0_0 : Evidence B N (26943149674+19327352832*j) (109756+78732*j) := contact B N 26943149674 19327352832 29 109756 78732 j (by decide +kernel)

  have arm0_1 : Evidence B N (109756+78732*j) 1 := local_interval filing15667 109756 78732 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (242488347065+173946175488*j) (26670647+19131876*j) := contact B N 242488347065 173946175488 29 26670647 19131876 j (by decide +kernel)

  have arm1_1 : Evidence B N (4162587+2985984*j) (26670647+19131876*j) := contact B N 4162587 2985984 10 26670647 19131876 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15667 (k : ℕ) (selected : ∃ c ∈ receipts15667, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15667 k)) : Q P (buyer filing15667 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15667 k (physical15667 k) c
    (List.all_eq_true.mp checked15667 c mem) h inv below

#print axioms original15667
end

section
open OneFamilyFundedIssuer15668

theorem physical15668 (j : ℕ) : Physical filing15668 j := by
  let B := buyer filing15668 j
  let N : ℕ := 1
  have up : 9*B-1=(364986041561+347892350976*j) := by dsimp[B,buyer,filing15668];omega

  have arm0_0 : Evidence B N (40554004618+38654705664*j) (110134+104976*j) := contact B N 40554004618 38654705664 28 110134 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (110134+104976*j) 1 := local_interval filing15668 110134 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (364986041561+347892350976*j) (26762561+25509168*j) := contact B N 364986041561 347892350976 28 26762561 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3132699+2985984*j) (26762561+25509168*j) := contact B N 3132699 2985984 8 26762561 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15668 (k : ℕ) (selected : ∃ c ∈ receipts15668, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15668 k)) : Q P (buyer filing15668 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15668 k (physical15668 k) c
    (List.all_eq_true.mp checked15668 c mem) h inv below

#print axioms original15668
end

section
open OneFamilyFundedIssuer15671

theorem physical15671 (j : ℕ) : Physical filing15671 j := by
  let B := buyer filing15671 j
  let N : ℕ := 1
  have up : 9*B-1=(538932217049+347892350976*j) := by dsimp[B,buyer,filing15671];omega

  have arm0_0 : Evidence B N (59881357450+38654705664*j) (162622+104976*j) := contact B N 59881357450 38654705664 28 162622 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (162622+104976*j) 1 := local_interval filing15671 162622 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (538932217049+347892350976*j) (39517145+25509168*j) := contact B N 538932217049 347892350976 28 39517145 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (4625691+2985984*j) (39517145+25509168*j) := contact B N 4625691 2985984 8 39517145 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15671 (k : ℕ) (selected : ∃ c ∈ receipts15671, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15671 k)) : Q P (buyer filing15671 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15671 k (physical15671 k) c
    (List.all_eq_true.mp checked15671 c mem) h inv below

#print axioms original15671
end

section
open OneFamilyFundedIssuer15683

theorem physical15683 (j : ℕ) : Physical filing15683 j := by
  let B := buyer filing15683 j
  let N : ℕ := 1
  have up : 9*B-1=(253359983033+173946175488*j) := by dsimp[B,buyer,filing15683];omega

  have arm0_0 : Evidence B N (28151109226+19327352832*j) (76451+52488*j) := contact B N 28151109226 19327352832 28 76451 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (76451+52488*j) 1 := local_interval filing15683 76451 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (253359983033+173946175488*j) (41799584+28697814*j) := contact B N 253359983033 173946175488 30 41799584 28697814 j (by decide +kernel)

  have arm1_1 : Evidence B N (4349211+2985984*j) (41799584+28697814*j) := contact B N 4349211 2985984 11 41799584 28697814 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15683 (k : ℕ) (selected : ∃ c ∈ receipts15683, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15683 k)) : Q P (buyer filing15683 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15683 k (physical15683 k) c
    (List.all_eq_true.mp checked15683 c mem) h inv below

#print axioms original15683
end

section
open OneFamilyFundedIssuer15686

theorem physical15686 (j : ℕ) : Physical filing15686 j := by
  let B := buyer filing15686 j
  let N : ℕ := 1
  have up : 9*B-1=(340333070777+173946175488*j) := by dsimp[B,buyer,filing15686];omega

  have arm0_0 : Evidence B N (37814785642+19327352832*j) (102695+52488*j) := contact B N 37814785642 19327352832 28 102695 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (102695+52488*j) 1 := local_interval filing15686 102695 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (340333070777+173946175488*j) (56148491+28697814*j) := contact B N 340333070777 173946175488 30 56148491 28697814 j (by decide +kernel)

  have arm1_1 : Evidence B N (5842203+2985984*j) (56148491+28697814*j) := contact B N 5842203 2985984 11 56148491 28697814 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15686 (k : ℕ) (selected : ∃ c ∈ receipts15686, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15686 k)) : Q P (buyer filing15686 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15686 k (physical15686 k) c
    (List.all_eq_true.mp checked15686 c mem) h inv below

#print axioms original15686
end

section
open OneFamilyFundedIssuer15718

theorem physical15718 (j : ℕ) : Physical filing15718 j := by
  let B := buyer filing15718 j
  let N : ℕ := 1
  have up : 9*B-1=(351832704281+347892350976*j) := by dsimp[B,buyer,filing15718];omega

  have arm0_0 : Evidence B N (39092522698+38654705664*j) (106165+104976*j) := contact B N 39092522698 38654705664 28 106165 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (106165+104976*j) 1 := local_interval filing15718 106165 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (351832704281+347892350976*j) (25798094+25509168*j) := contact B N 351832704281 347892350976 28 25798094 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3019803+2985984*j) (25798094+25509168*j) := contact B N 3019803 2985984 8 25798094 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15718 (k : ℕ) (selected : ∃ c ∈ receipts15718, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15718 k)) : Q P (buyer filing15718 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15718 k (physical15718 k) c
    (List.all_eq_true.mp checked15718 c mem) h inv below

#print axioms original15718
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
