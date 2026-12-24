import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer16775
import Collatz.Community.Ledger.OneFamilyFundedIssuer17098
import Collatz.Community.Ledger.OneFamilyFundedIssuer17099
import Collatz.Community.Ledger.OneFamilyFundedIssuer17109
import Collatz.Community.Ledger.OneFamilyFundedIssuer17112
import Collatz.Community.Ledger.OneFamilyFundedIssuer17113
import Collatz.Community.Ledger.OneFamilyFundedIssuer17214

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer16775

theorem physical16775 (j : ℕ) : Physical filing16775 j := by
  let B := buyer filing16775 j
  let N : ℕ := 1
  have up : 9*B-1=(307382822873+173946175488*j) := by dsimp[B,buyer,filing16775];omega

  have arm0_0 : Evidence B N (34153646986+19327352832*j) (164893+93312*j) := contact B N 34153646986 19327352832 24 164893 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (164893+93312*j) 1 := local_interval filing16775 164893 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (307382822873+173946175488*j) (40068998+22674816*j) := contact B N 307382822873 173946175488 24 40068998 22674816 j (by decide +kernel)

  have arm1_1 : Evidence B N (5276575+2985984*j) (40068998+22674816*j) := contact B N 5276575 2985984 5 40068998 22674816 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16775 (k : ℕ) (selected : ∃ c ∈ receipts16775, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16775 k)) : Q P (buyer filing16775 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16775 k (physical16775 k) c
    (List.all_eq_true.mp checked16775 c mem) h inv below

#print axioms original16775
end

section
open OneFamilyFundedIssuer17098

theorem physical17098 (j : ℕ) : Physical filing17098 j := by
  let B := buyer filing17098 j
  let N : ℕ := 1
  have up : 9*B-1=(816825866201+695784701952*j) := by dsimp[B,buyer,filing17098];omega

  have arm0_0 : Evidence B N (90758429578+77309411328*j) (246476+209952*j) := contact B N 90758429578 77309411328 28 246476 209952 j (by decide +kernel)

  have arm0_1 : Evidence B N (246476+209952*j) 1 := local_interval filing17098 246476 209952 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (816825866201+695784701952*j) (29946833+25509168*j) := contact B N 816825866201 695784701952 29 29946833 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3505435+2985984*j) (29946833+25509168*j) := contact B N 3505435 2985984 8 29946833 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17098 (k : ℕ) (selected : ∃ c ∈ receipts17098, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17098 k)) : Q P (buyer filing17098 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17098 k (physical17098 k) c
    (List.all_eq_true.mp checked17098 c mem) h inv below

#print axioms original17098
end

section
open OneFamilyFundedIssuer17099

theorem physical17099 (j : ℕ) : Physical filing17099 j := by
  let B := buyer filing17099 j
  let N : ℕ := 1
  have up : 9*B-1=(786565572569+521838526464*j) := by dsimp[B,buyer,filing17099];omega

  have arm0_0 : Evidence B N (87396174730+57982058496*j) (316460+209952*j) := contact B N 87396174730 57982058496 26 316460 209952 j (by decide +kernel)

  have arm0_1 : Evidence B N (316460+209952*j) 1 := local_interval filing17099 316460 209952 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (786565572569+521838526464*j) (43256126+28697814*j) := contact B N 786565572569 521838526464 30 43256126 28697814 j (by decide +kernel)

  have arm1_1 : Evidence B N (4500763+2985984*j) (43256126+28697814*j) := contact B N 4500763 2985984 11 43256126 28697814 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17099 (k : ℕ) (selected : ∃ c ∈ receipts17099, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17099 k)) : Q P (buyer filing17099 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17099 k (physical17099 k) c
    (List.all_eq_true.mp checked17099 c mem) h inv below

#print axioms original17099
end

section
open OneFamilyFundedIssuer17109

theorem physical17109 (j : ℕ) : Physical filing17109 j := by
  let B := buyer filing17109 j
  let N : ℕ := 1
  have up : 9*B-1=(1339469695961+695784701952*j) := by dsimp[B,buyer,filing17109];omega

  have arm0_0 : Evidence B N (148829966218+77309411328*j) (404183+209952*j) := contact B N 148829966218 77309411328 28 404183 209952 j (by decide +kernel)

  have arm0_1 : Evidence B N (404183+209952*j) 1 := local_interval filing17109 404183 209952 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1339469695961+695784701952*j) (24554117+12754584*j) := contact B N 1339469695961 695784701952 30 24554117 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (5748379+2985984*j) (24554117+12754584*j) := contact B N 5748379 2985984 9 24554117 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17109 (k : ℕ) (selected : ∃ c ∈ receipts17109, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17109 k)) : Q P (buyer filing17109 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17109 k (physical17109 k) c
    (List.all_eq_true.mp checked17109 c mem) h inv below

#print axioms original17109
end

section
open OneFamilyFundedIssuer17112

theorem physical17112 (j : ℕ) : Physical filing17112 j := by
  let B := buyer filing17112 j
  let N : ℕ := 1
  have up : 9*B-1=(1252496608217+695784701952*j) := by dsimp[B,buyer,filing17112];omega

  have arm0_0 : Evidence B N (139166289802+77309411328*j) (377939+209952*j) := contact B N 139166289802 77309411328 28 377939 209952 j (by decide +kernel)

  have arm0_1 : Evidence B N (377939+209952*j) 1 := local_interval filing17112 377939 209952 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1252496608217+695784701952*j) (22959794+12754584*j) := contact B N 1252496608217 695784701952 30 22959794 12754584 j (by decide +kernel)

  have arm1_1 : Evidence B N (5375131+2985984*j) (22959794+12754584*j) := contact B N 5375131 2985984 9 22959794 12754584 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17112 (k : ℕ) (selected : ∃ c ∈ receipts17112, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17112 k)) : Q P (buyer filing17112 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17112 k (physical17112 k) c
    (List.all_eq_true.mp checked17112 c mem) h inv below

#print axioms original17112
end

section
open OneFamilyFundedIssuer17113

theorem physical17113 (j : ℕ) : Physical filing17113 j := by
  let B := buyer filing17113 j
  let N : ℕ := 1
  have up : 9*B-1=(507782932217+391378894848*j) := by dsimp[B,buyer,filing17113];omega

  have arm0_0 : Evidence B N (56420325802+43486543872*j) (272396+209952*j) := contact B N 56420325802 43486543872 24 272396 209952 j (by decide +kernel)

  have arm0_1 : Evidence B N (272396+209952*j) 1 := local_interval filing17113 272396 209952 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (507782932217+391378894848*j) (33096113+25509168*j) := contact B N 507782932217 391378894848 25 33096113 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3874075+2985984*j) (33096113+25509168*j) := contact B N 3874075 2985984 8 33096113 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17113 (k : ℕ) (selected : ∃ c ∈ receipts17113, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17113 k)) : Q P (buyer filing17113 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17113 k (physical17113 k) c
    (List.all_eq_true.mp checked17113 c mem) h inv below

#print axioms original17113
end

section
open OneFamilyFundedIssuer17214

theorem physical17214 (j : ℕ) : Physical filing17214 j := by
  let B := buyer filing17214 j
  let N : ℕ := 1
  have up : 9*B-1=(984518502137+587068342272*j) := by dsimp[B,buyer,filing17214];omega

  have arm0_0 : Evidence B N (109390944682+65229815808*j) (297077+177147*j) := contact B N 109390944682 65229815808 28 297077 177147 j (by decide +kernel)

  have arm0_1 : Evidence B N (297077+177147*j) 1 := local_interval filing17214 297077 177147 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (984518502137+587068342272*j) (64168631+38263752*j) := contact B N 984518502137 587068342272 25 64168631 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5007519+2985984*j) (64168631+38263752*j) := contact B N 5007519 2985984 9 64168631 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17214 (k : ℕ) (selected : ∃ c ∈ receipts17214, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17214 k)) : Q P (buyer filing17214 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17214 k (physical17214 k) c
    (List.all_eq_true.mp checked17214 c mem) h inv below

#print axioms original17214
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
