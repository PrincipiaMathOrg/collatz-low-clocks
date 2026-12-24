import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer16304
import Collatz.Community.Ledger.OneFamilyFundedIssuer16307
import Collatz.Community.Ledger.OneFamilyFundedIssuer16310
import Collatz.Community.Ledger.OneFamilyFundedIssuer16327
import Collatz.Community.Ledger.OneFamilyFundedIssuer16397
import Collatz.Community.Ledger.OneFamilyFundedIssuer16410
import Collatz.Community.Ledger.OneFamilyFundedIssuer16417

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer16304

theorem physical16304 (j : ℕ) : Physical filing16304 j := by
  let B := buyer filing16304 j
  let N : ℕ := 1
  have up : 9*B-1=(20798736857+10871635968*j) := by dsimp[B,buyer,filing16304];omega

  have arm0_0 : Evidence B N (2310970762+1207959552*j) (8368+4374*j) := contact B N 2310970762 1207959552 26 8368 4374 j (by decide +kernel)

  have arm0_1 : Evidence B N (8368+4374*j) 1 := local_interval filing16304 8368 4374 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (20798736857+10871635968*j) (19279835+10077696*j) := contact B N 20798736857 10871635968 18 19279835 10077696 j (by decide +kernel)

  have arm1_1 : Evidence B N (5712543+2985984*j) (19279835+10077696*j) := contact B N 5712543 2985984 3 19279835 10077696 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16304 (k : ℕ) (selected : ∃ c ∈ receipts16304, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16304 k)) : Q P (buyer filing16304 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16304 k (physical16304 k) c
    (List.all_eq_true.mp checked16304 c mem) h inv below

#print axioms original16304
end

section
open OneFamilyFundedIssuer16307

theorem physical16307 (j : ℕ) : Physical filing16307 j := by
  let B := buyer filing16307 j
  let N : ℕ := 1
  have up : 9*B-1=(313452439289+173946175488*j) := by dsimp[B,buyer,filing16307];omega

  have arm0_0 : Evidence B N (34828048810+19327352832*j) (168149+93312*j) := contact B N 34828048810 19327352832 24 168149 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (168149+93312*j) 1 := local_interval filing16307 168149 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (313452439289+173946175488*j) (17237900+9565938*j) := contact B N 313452439289 173946175488 30 17237900 9565938 j (by decide +kernel)

  have arm1_1 : Evidence B N (5380767+2985984*j) (17237900+9565938*j) := contact B N 5380767 2985984 11 17237900 9565938 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16307 (k : ℕ) (selected : ∃ c ∈ receipts16307, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16307 k)) : Q P (buyer filing16307 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16307 k (physical16307 k) c
    (List.all_eq_true.mp checked16307 c mem) h inv below

#print axioms original16307
end

section
open OneFamilyFundedIssuer16310

theorem physical16310 (j : ℕ) : Physical filing16310 j := by
  let B := buyer filing16310 j
  let N : ℕ := 1
  have up : 9*B-1=(324324075257+173946175488*j) := by dsimp[B,buyer,filing16310];omega

  have arm0_0 : Evidence B N (36036008362+19327352832*j) (173981+93312*j) := contact B N 36036008362 19327352832 24 173981 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (173981+93312*j) 1 := local_interval filing16310 173981 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (324324075257+173946175488*j) (11890514+6377292*j) := contact B N 324324075257 173946175488 29 11890514 6377292 j (by decide +kernel)

  have arm1_1 : Evidence B N (5567391+2985984*j) (11890514+6377292*j) := contact B N 5567391 2985984 10 11890514 6377292 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16310 (k : ℕ) (selected : ∃ c ∈ receipts16310, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16310 k)) : Q P (buyer filing16310 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16310 k (physical16310 k) c
    (List.all_eq_true.mp checked16310 c mem) h inv below

#print axioms original16310
end

section
open OneFamilyFundedIssuer16327

theorem physical16327 (j : ℕ) : Physical filing16327 j := by
  let B := buyer filing16327 j
  let N : ℕ := 1
  have up : 9*B-1=(195273721817+173946175488*j) := by dsimp[B,buyer,filing16327];omega

  have arm0_0 : Evidence B N (21697080202+19327352832*j) (19091234+17006112*j) := contact B N 21697080202 19327352832 26 19091234 17006112 j (by decide +kernel)

  have arm0_1 : Evidence B N (3352095+2985984*j) (19091234+17006112*j) := contact B N 3352095 2985984 7 19091234 17006112 j (by decide +kernel)

  have arm1_0 : Evidence B N (195273721817+173946175488*j) (66289+59049*j) := contact B N 195273721817 173946175488 31 66289 59049 j (by decide +kernel)

  have arm1_1 : Evidence B N (66289+59049*j) 1 := local_interval filing16327 66289 59049 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(arm1_0.join arm1_1)⟩

theorem original16327 (k : ℕ) (selected : ∃ c ∈ receipts16327, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16327 k)) : Q P (buyer filing16327 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16327 k (physical16327 k) c
    (List.all_eq_true.mp checked16327 c mem) h inv below

#print axioms original16327
end

section
open OneFamilyFundedIssuer16397

theorem physical16397 (j : ℕ) : Physical filing16397 j := by
  let B := buyer filing16397 j
  let N : ℕ := 1
  have up : 9*B-1=(285238768121+173946175488*j) := by dsimp[B,buyer,filing16397];omega

  have arm0_0 : Evidence B N (31693196458+19327352832*j) (153014+93312*j) := contact B N 31693196458 19327352832 24 153014 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (153014+93312*j) 1 := local_interval filing16397 153014 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (285238768121+173946175488*j) (41830202+25509168*j) := contact B N 285238768121 173946175488 27 41830202 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (4896447+2985984*j) (41830202+25509168*j) := contact B N 4896447 2985984 8 41830202 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16397 (k : ℕ) (selected : ∃ c ∈ receipts16397, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16397 k)) : Q P (buyer filing16397 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16397 k (physical16397 k) c
    (List.all_eq_true.mp checked16397 c mem) h inv below

#print axioms original16397
end

section
open OneFamilyFundedIssuer16410

theorem physical16410 (j : ℕ) : Physical filing16410 j := by
  let B := buyer filing16410 j
  let N : ℕ := 1
  have up : 9*B-1=(254536460729+173946175488*j) := by dsimp[B,buyer,filing16410];omega

  have arm0_0 : Evidence B N (28281828970+19327352832*j) (136544+93312*j) := contact B N 28281828970 19327352832 24 136544 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (136544+93312*j) 1 := local_interval filing16410 136544 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (254536460729+173946175488*j) (188971562+129140163*j) := contact B N 254536460729 173946175488 31 188971562 129140163 j (by decide +kernel)

  have arm1_1 : Evidence B N (4369407+2985984*j) (188971562+129140163*j) := contact B N 4369407 2985984 12 188971562 129140163 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16410 (k : ℕ) (selected : ∃ c ∈ receipts16410, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16410 k)) : Q P (buyer filing16410 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16410 k (physical16410 k) c
    (List.all_eq_true.mp checked16410 c mem) h inv below

#print axioms original16410
end

section
open OneFamilyFundedIssuer16417

theorem physical16417 (j : ℕ) : Physical filing16417 j := by
  let B := buyer filing16417 j
  let N : ℕ := 1
  have up : 9*B-1=(243664824761+173946175488*j) := by dsimp[B,buyer,filing16417];omega

  have arm0_0 : Evidence B N (27073869418+19327352832*j) (130712+93312*j) := contact B N 27073869418 19327352832 24 130712 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (130712+93312*j) 1 := local_interval filing16417 130712 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (243664824761+173946175488*j) (80400134+57395628*j) := contact B N 243664824761 173946175488 29 80400134 57395628 j (by decide +kernel)

  have arm1_1 : Evidence B N (4182783+2985984*j) (80400134+57395628*j) := contact B N 4182783 2985984 10 80400134 57395628 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16417 (k : ℕ) (selected : ∃ c ∈ receipts16417, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16417 k)) : Q P (buyer filing16417 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16417 k (physical16417 k) c
    (List.all_eq_true.mp checked16417 c mem) h inv below

#print axioms original16417
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
