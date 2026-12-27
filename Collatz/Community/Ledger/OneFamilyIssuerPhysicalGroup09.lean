import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer16035
import Collatz.Community.Ledger.OneFamilyFundedIssuer16118
import Collatz.Community.Ledger.OneFamilyFundedIssuer16122
import Collatz.Community.Ledger.OneFamilyFundedIssuer16134
import Collatz.Community.Ledger.OneFamilyFundedIssuer16139
import Collatz.Community.Ledger.OneFamilyFundedIssuer16151
import Collatz.Community.Ledger.OneFamilyFundedIssuer16290

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer16035

theorem physical16035 (j : ℕ) : Physical filing16035 j := by
  let B := buyer filing16035 j
  let N : ℕ := 1
  have up : 9*B-1=(66871764953+43486543872*j) := by dsimp[B,buyer,filing16035];omega

  have arm0_0 : Evidence B N (7430196106+4831838208*j) (30268+19683*j) := contact B N 7430196106 4831838208 29 30268 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (30268+19683*j) 1 := local_interval filing16035 30268 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (66871764953+43486543872*j) (15497054+10077696*j) := contact B N 66871764953 43486543872 20 15497054 10077696 j (by decide +kernel)

  have arm1_1 : Evidence B N (4591719+2985984*j) (15497054+10077696*j) := contact B N 4591719 2985984 3 15497054 10077696 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16035 (k : ℕ) (selected : ∃ c ∈ receipts16035, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16035 k)) : Q P (buyer filing16035 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16035 k (physical16035 k) c
    (List.all_eq_true.mp checked16035 c mem) h inv below

#print axioms original16035
end

section
open OneFamilyFundedIssuer16118

theorem physical16118 (j : ℕ) : Physical filing16118 j := by
  let B := buyer filing16118 j
  let N : ℕ := 1
  have up : 9*B-1=(224038288889+173946175488*j) := by dsimp[B,buyer,filing16118];omega

  have arm0_0 : Evidence B N (24893143210+19327352832*j) (101405+78732*j) := contact B N 24893143210 19327352832 29 101405 78732 j (by decide +kernel)

  have arm0_1 : Evidence B N (101405+78732*j) 1 := local_interval filing16118 101405 78732 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (224038288889+173946175488*j) (49282748+38263752*j) := contact B N 224038288889 173946175488 28 49282748 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (3845871+2985984*j) (49282748+38263752*j) := contact B N 3845871 2985984 9 49282748 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16118 (k : ℕ) (selected : ∃ c ∈ receipts16118, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16118 k)) : Q P (buyer filing16118 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16118 k (physical16118 k) c
    (List.all_eq_true.mp checked16118 c mem) h inv below

#print axioms original16118
end

section
open OneFamilyFundedIssuer16122

theorem physical16122 (j : ℕ) : Physical filing16122 j := by
  let B := buyer filing16122 j
  let N : ℕ := 1
  have up : 9*B-1=(245781560825+173946175488*j) := by dsimp[B,buyer,filing16122];omega

  have arm0_0 : Evidence B N (27309062314+19327352832*j) (83435+59049*j) := contact B N 27309062314 19327352832 31 83435 59049 j (by decide +kernel)

  have arm0_1 : Evidence B N (83435+59049*j) 1 := local_interval filing16122 83435 59049 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (245781560825+173946175488*j) (54065717+38263752*j) := contact B N 245781560825 173946175488 28 54065717 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (4219119+2985984*j) (54065717+38263752*j) := contact B N 4219119 2985984 9 54065717 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16122 (k : ℕ) (selected : ∃ c ∈ receipts16122, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16122 k)) : Q P (buyer filing16122 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16122 k (physical16122 k) c
    (List.all_eq_true.mp checked16122 c mem) h inv below

#print axioms original16122
end

section
open OneFamilyFundedIssuer16134

theorem physical16134 (j : ℕ) : Physical filing16134 j := by
  let B := buyer filing16134 j
  let N : ℕ := 1
  have up : 9*B-1=(122106437369+86973087744*j) := by dsimp[B,buyer,filing16134];omega

  have arm0_0 : Evidence B N (13567381930+9663676416*j) (65503+46656*j) := contact B N 13567381930 9663676416 24 65503 46656 j (by decide +kernel)

  have arm0_1 : Evidence B N (65503+46656*j) 1 := local_interval filing16134 65503 46656 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (122106437369+86973087744*j) (13430162+9565938*j) := contact B N 122106437369 86973087744 29 13430162 9565938 j (by decide +kernel)

  have arm1_1 : Evidence B N (4192191+2985984*j) (13430162+9565938*j) := contact B N 4192191 2985984 11 13430162 9565938 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16134 (k : ℕ) (selected : ∃ c ∈ receipts16134, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16134 k)) : Q P (buyer filing16134 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16134 k (physical16134 k) c
    (List.all_eq_true.mp checked16134 c mem) h inv below

#print axioms original16134
end

section
open OneFamilyFundedIssuer16139

theorem physical16139 (j : ℕ) : Physical filing16139 j := by
  let B := buyer filing16139 j
  let N : ℕ := 1
  have up : 9*B-1=(165592981241+86973087744*j) := by dsimp[B,buyer,filing16139];omega

  have arm0_0 : Evidence B N (18399220138+9663676416*j) (88831+46656*j) := contact B N 18399220138 9663676416 24 88831 46656 j (by decide +kernel)

  have arm0_1 : Evidence B N (88831+46656*j) 1 := local_interval filing16139 88831 46656 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (165592981241+86973087744*j) (18213131+9565938*j) := contact B N 165592981241 86973087744 29 18213131 9565938 j (by decide +kernel)

  have arm1_1 : Evidence B N (5685183+2985984*j) (18213131+9565938*j) := contact B N 5685183 2985984 11 18213131 9565938 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16139 (k : ℕ) (selected : ∃ c ∈ receipts16139, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16139 k)) : Q P (buyer filing16139 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16139 k (physical16139 k) c
    (List.all_eq_true.mp checked16139 c mem) h inv below

#print axioms original16139
end

section
open OneFamilyFundedIssuer16151

theorem physical16151 (j : ℕ) : Physical filing16151 j := by
  let B := buyer filing16151 j
  let N : ℕ := 1
  have up : 9*B-1=(621301311449+347892350976*j) := by dsimp[B,buyer,filing16151];omega

  have arm0_0 : Evidence B N (69033479050+38654705664*j) (333292+186624*j) := contact B N 69033479050 38654705664 24 333292 186624 j (by decide +kernel)

  have arm0_1 : Evidence B N (333292+186624*j) 1 := local_interval filing16151 333292 186624 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (621301311449+347892350976*j) (45556850+25509168*j) := contact B N 621301311449 347892350976 28 45556850 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (5332671+2985984*j) (45556850+25509168*j) := contact B N 5332671 2985984 8 45556850 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16151 (k : ℕ) (selected : ∃ c ∈ receipts16151, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16151 k)) : Q P (buyer filing16151 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16151 k (physical16151 k) c
    (List.all_eq_true.mp checked16151 c mem) h inv below

#print axioms original16151
end

section
open OneFamilyFundedIssuer16290

theorem physical16290 (j : ℕ) : Physical filing16290 j := by
  let B := buyer filing16290 j
  let N : ℕ := 1
  have up : 9*B-1=(248222623481+173946175488*j) := by dsimp[B,buyer,filing16290];omega

  have arm0_0 : Evidence B N (27580291498+19327352832*j) (133157+93312*j) := contact B N 27580291498 19327352832 24 133157 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (133157+93312*j) 1 := local_interval filing16290 133157 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (248222623481+173946175488*j) (20476010+14348907*j) := contact B N 248222623481 173946175488 31 20476010 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (4261023+2985984*j) (20476010+14348907*j) := contact B N 4261023 2985984 12 20476010 14348907 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16290 (k : ℕ) (selected : ∃ c ∈ receipts16290, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16290 k)) : Q P (buyer filing16290 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16290 k (physical16290 k) c
    (List.all_eq_true.mp checked16290 c mem) h inv below

#print axioms original16290
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
