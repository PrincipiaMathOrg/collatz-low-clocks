import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer16471
import Collatz.Community.Ledger.OneFamilyFundedIssuer16475
import Collatz.Community.Ledger.OneFamilyFundedIssuer16536
import Collatz.Community.Ledger.OneFamilyFundedIssuer16543
import Collatz.Community.Ledger.OneFamilyFundedIssuer16625
import Collatz.Community.Ledger.OneFamilyFundedIssuer16632
import Collatz.Community.Ledger.OneFamilyFundedIssuer16767

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer16471

theorem physical16471 (j : ℕ) : Physical filing16471 j := by
  let B := buyer filing16471 j
  let N : ℕ := 1
  have up : 9*B-1=(239034315257+173946175488*j) := by dsimp[B,buyer,filing16471];omega

  have arm0_0 : Evidence B N (26559368362+19327352832*j) (128228+93312*j) := contact B N 26559368362 19327352832 24 128228 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (128228+93312*j) 1 := local_interval filing16471 128228 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (239034315257+173946175488*j) (52581494+38263752*j) := contact B N 239034315257 173946175488 28 52581494 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (4103295+2985984*j) (52581494+38263752*j) := contact B N 4103295 2985984 9 52581494 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16471 (k : ℕ) (selected : ∃ c ∈ receipts16471, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16471 k)) : Q P (buyer filing16471 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16471 k (physical16471 k) c
    (List.all_eq_true.mp checked16471 c mem) h inv below

#print axioms original16471
end

section
open OneFamilyFundedIssuer16475

theorem physical16475 (j : ℕ) : Physical filing16475 j := by
  let B := buyer filing16475 j
  let N : ℕ := 1
  have up : 9*B-1=(326007403001+173946175488*j) := by dsimp[B,buyer,filing16475];omega

  have arm0_0 : Evidence B N (36223044778+19327352832*j) (174884+93312*j) := contact B N 36223044778 19327352832 24 174884 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (174884+93312*j) 1 := local_interval filing16475 174884 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (326007403001+173946175488*j) (71713370+38263752*j) := contact B N 326007403001 173946175488 28 71713370 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5596287+2985984*j) (71713370+38263752*j) := contact B N 5596287 2985984 9 71713370 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16475 (k : ℕ) (selected : ∃ c ∈ receipts16475, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16475 k)) : Q P (buyer filing16475 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16475 k (physical16475 k) c
    (List.all_eq_true.mp checked16475 c mem) h inv below

#print axioms original16475
end

section
open OneFamilyFundedIssuer16536

theorem physical16536 (j : ℕ) : Physical filing16536 j := by
  let B := buyer filing16536 j
  let N : ℕ := 1
  have up : 9*B-1=(24983138537+21743271936*j) := by dsimp[B,buyer,filing16536];omega

  have arm0_0 : Evidence B N (2775904282+2415919104*j) (13402+11664*j) := contact B N 2775904282 2415919104 24 13402 11664 j (by decide +kernel)

  have arm0_1 : Evidence B N (13402+11664*j) 1 := local_interval filing16536 13402 11664 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (24983138537+21743271936*j) (98921837+86093442*j) := contact B N 24983138537 21743271936 27 98921837 86093442 j (by decide +kernel)

  have arm1_1 : Evidence B N (3430911+2985984*j) (98921837+86093442*j) := contact B N 3430911 2985984 11 98921837 86093442 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16536 (k : ℕ) (selected : ∃ c ∈ receipts16536, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16536 k)) : Q P (buyer filing16536 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16536 k (physical16536 k) c
    (List.all_eq_true.mp checked16536 c mem) h inv below

#print axioms original16536
end

section
open OneFamilyFundedIssuer16543

theorem physical16543 (j : ℕ) : Physical filing16543 j := by
  let B := buyer filing16543 j
  let N : ℕ := 1
  have up : 9*B-1=(28380524777+21743271936*j) := by dsimp[B,buyer,filing16543];omega

  have arm0_0 : Evidence B N (3153391642+2415919104*j) (8564+6561*j) := contact B N 3153391642 2415919104 28 8564 6561 j (by decide +kernel)

  have arm0_1 : Evidence B N (8564+6561*j) 1 := local_interval filing16543 8564 6561 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (28380524777+21743271936*j) (49943972+38263752*j) := contact B N 28380524777 21743271936 25 49943972 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (3897471+2985984*j) (49943972+38263752*j) := contact B N 3897471 2985984 9 49943972 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16543 (k : ℕ) (selected : ∃ c ∈ receipts16543, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16543 k)) : Q P (buyer filing16543 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16543 k (physical16543 k) c
    (List.all_eq_true.mp checked16543 c mem) h inv below

#print axioms original16543
end

section
open OneFamilyFundedIssuer16625

theorem physical16625 (j : ℕ) : Physical filing16625 j := by
  let B := buyer filing16625 j
  let N : ℕ := 1
  have up : 9*B-1=(202743326681+173946175488*j) := by dsimp[B,buyer,filing16625];omega

  have arm0_0 : Evidence B N (22527036298+19327352832*j) (108760+93312*j) := contact B N 22527036298 19327352832 24 108760 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (108760+93312*j) 1 := local_interval filing16625 108760 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (202743326681+173946175488*j) (26428679+22674816*j) := contact B N 202743326681 173946175488 24 26428679 22674816 j (by decide +kernel)

  have arm1_1 : Evidence B N (3480319+2985984*j) (26428679+22674816*j) := contact B N 3480319 2985984 5 26428679 22674816 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16625 (k : ℕ) (selected : ∃ c ∈ receipts16625, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16625 k)) : Q P (buyer filing16625 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16625 k (physical16625 k) c
    (List.all_eq_true.mp checked16625 c mem) h inv below

#print axioms original16625
end

section
open OneFamilyFundedIssuer16632

theorem physical16632 (j : ℕ) : Physical filing16632 j := by
  let B := buyer filing16632 j
  let N : ℕ := 1
  have up : 9*B-1=(289716414425+173946175488*j) := by dsimp[B,buyer,filing16632];omega

  have arm0_0 : Evidence B N (32190712714+19327352832*j) (155416+93312*j) := contact B N 32190712714 19327352832 24 155416 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (155416+93312*j) 1 := local_interval filing16632 155416 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (289716414425+173946175488*j) (37766087+22674816*j) := contact B N 289716414425 173946175488 24 37766087 22674816 j (by decide +kernel)

  have arm1_1 : Evidence B N (4973311+2985984*j) (37766087+22674816*j) := contact B N 4973311 2985984 5 37766087 22674816 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16632 (k : ℕ) (selected : ∃ c ∈ receipts16632, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16632 k)) : Q P (buyer filing16632 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16632 k (physical16632 k) c
    (List.all_eq_true.mp checked16632 c mem) h inv below

#print axioms original16632
end

section
open OneFamilyFundedIssuer16767

theorem physical16767 (j : ℕ) : Physical filing16767 j := by
  let B := buyer filing16767 j
  let N : ℕ := 1
  have up : 9*B-1=(176923191257+173946175488*j) := by dsimp[B,buyer,filing16767];omega

  have arm0_0 : Evidence B N (19658132362+19327352832*j) (94909+93312*j) := contact B N 19658132362 19327352832 24 94909 93312 j (by decide +kernel)

  have arm0_1 : Evidence B N (94909+93312*j) 1 := local_interval filing16767 94909 93312 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (176923191257+173946175488*j) (23062886+22674816*j) := contact B N 176923191257 173946175488 24 23062886 22674816 j (by decide +kernel)

  have arm1_1 : Evidence B N (3037087+2985984*j) (23062886+22674816*j) := contact B N 3037087 2985984 5 23062886 22674816 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16767 (k : ℕ) (selected : ∃ c ∈ receipts16767, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16767 k)) : Q P (buyer filing16767 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16767 k (physical16767 k) c
    (List.all_eq_true.mp checked16767 c mem) h inv below

#print axioms original16767
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
