import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer14417
import Collatz.Community.Ledger.OneFamilyFundedIssuer14418
import Collatz.Community.Ledger.OneFamilyFundedIssuer14419
import Collatz.Community.Ledger.OneFamilyFundedIssuer14799
import Collatz.Community.Ledger.OneFamilyFundedIssuer15503
import Collatz.Community.Ledger.OneFamilyFundedIssuer15504
import Collatz.Community.Ledger.OneFamilyFundedIssuer15510

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer14417

theorem physical14417 (j : ℕ) : Physical filing14417 j := by
  let B := buyer filing14417 j
  let N : ℕ := 1
  have up : 9*B-1=(79622580185+65229815808*j) := by dsimp[B,buyer,filing14417];omega

  have arm0_0 : Evidence B N (8846953354+7247757312*j) (24026+19683*j) := contact B N 8846953354 7247757312 28 24026 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (24026+19683*j) 1 := local_interval filing14417 24026 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (79622580185+65229815808*j) (5189615+4251528*j) := contact B N 79622580185 65229815808 25 5189615 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (607471+497664*j) (5189615+4251528*j) := contact B N 607471 497664 8 5189615 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original14417 (k : ℕ) (selected : ∃ c ∈ receipts14417, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing14417 k)) : Q P (buyer filing14417 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing14417 k (physical14417 k) c
    (List.all_eq_true.mp checked14417 c mem) h inv below

#print axioms original14417
end

section
open OneFamilyFundedIssuer14418

theorem physical14418 (j : ℕ) : Physical filing14418 j := by
  let B := buyer filing14418 j
  let N : ℕ := 1
  have up : 9*B-1=(101365852121+65229815808*j) := by dsimp[B,buyer,filing14418];omega

  have arm0_0 : Evidence B N (11262872458+7247757312*j) (30587+19683*j) := contact B N 11262872458 7247757312 28 30587 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (30587+19683*j) 1 := local_interval filing14418 30587 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (101365852121+65229815808*j) (6606791+4251528*j) := contact B N 101365852121 65229815808 25 6606791 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (773359+497664*j) (6606791+4251528*j) := contact B N 773359 497664 8 6606791 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original14418 (k : ℕ) (selected : ∃ c ∈ receipts14418, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing14418 k)) : Q P (buyer filing14418 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing14418 k (physical14418 k) c
    (List.all_eq_true.mp checked14418 c mem) h inv below

#print axioms original14418
end

section
open OneFamilyFundedIssuer14419

theorem physical14419 (j : ℕ) : Physical filing14419 j := by
  let B := buyer filing14419 j
  let N : ℕ := 1
  have up : 9*B-1=(123109124057+65229815808*j) := by dsimp[B,buyer,filing14419];omega

  have arm0_0 : Evidence B N (13678791562+7247757312*j) (37148+19683*j) := contact B N 13678791562 7247757312 28 37148 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (37148+19683*j) 1 := local_interval filing14419 37148 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (123109124057+65229815808*j) (8023967+4251528*j) := contact B N 123109124057 65229815808 25 8023967 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (939247+497664*j) (8023967+4251528*j) := contact B N 939247 497664 8 8023967 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original14419 (k : ℕ) (selected : ∃ c ∈ receipts14419, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing14419 k)) : Q P (buyer filing14419 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing14419 k (physical14419 k) c
    (List.all_eq_true.mp checked14419 c mem) h inv below

#print axioms original14419
end

section
open OneFamilyFundedIssuer14799

theorem physical14799 (j : ℕ) : Physical filing14799 j := by
  let B := buyer filing14799 j
  let N : ℕ := 1
  have up : 9*B-1=(92667390425+65229815808*j) := by dsimp[B,buyer,filing14799];omega

  have arm0_0 : Evidence B N (10296376714+7247757312*j) (37283+26244*j) := contact B N 10296376714 7247757312 26 37283 26244 j (by decide +kernel)

  have arm0_1 : Evidence B N (37283+26244*j) 1 := local_interval filing14799 37283 26244 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (92667390425+65229815808*j) (20384480+14348907*j) := contact B N 92667390425 65229815808 28 20384480 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (1413991+995328*j) (20384480+14348907*j) := contact B N 1413991 995328 12 20384480 14348907 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original14799 (k : ℕ) (selected : ∃ c ∈ receipts14799, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing14799 k)) : Q P (buyer filing14799 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing14799 k (physical14799 k) c
    (List.all_eq_true.mp checked14799 c mem) h inv below

#print axioms original14799
end

section
open OneFamilyFundedIssuer15503

theorem physical15503 (j : ℕ) : Physical filing15503 j := by
  let B := buyer filing15503 j
  let N : ℕ := 1
  have up : 9*B-1=(486676781657+347892350976*j) := by dsimp[B,buyer,filing15503];omega

  have arm0_0 : Evidence B N (54075197962+38654705664*j) (146854+104976*j) := contact B N 54075197962 38654705664 28 146854 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (146854+104976*j) 1 := local_interval filing15503 146854 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (486676781657+347892350976*j) (35685521+25509168*j) := contact B N 486676781657 347892350976 28 35685521 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (4177179+2985984*j) (35685521+25509168*j) := contact B N 4177179 2985984 8 35685521 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15503 (k : ℕ) (selected : ∃ c ∈ receipts15503, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15503 k)) : Q P (buyer filing15503 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15503 k (physical15503 k) c
    (List.all_eq_true.mp checked15503 c mem) h inv below

#print axioms original15503
end

section
open OneFamilyFundedIssuer15504

theorem physical15504 (j : ℕ) : Physical filing15504 j := by
  let B := buyer filing15504 j
  let N : ℕ := 1
  have up : 9*B-1=(301320445913+173946175488*j) := by dsimp[B,buyer,filing15504];omega

  have arm0_0 : Evidence B N (33480049546+19327352832*j) (90923+52488*j) := contact B N 33480049546 19327352832 28 90923 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (90923+52488*j) 1 := local_interval filing15504 90923 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (301320445913+173946175488*j) (29459051+17006112*j) := contact B N 301320445913 173946175488 26 29459051 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (5172507+2985984*j) (29459051+17006112*j) := contact B N 5172507 2985984 7 29459051 17006112 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15504 (k : ℕ) (selected : ∃ c ∈ receipts15504, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15504 k)) : Q P (buyer filing15504 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15504 k (physical15504 k) c
    (List.all_eq_true.mp checked15504 c mem) h inv below

#print axioms original15504
end

section
open OneFamilyFundedIssuer15510

theorem physical15510 (j : ℕ) : Physical filing15510 j := by
  let B := buyer filing15510 j
  let N : ℕ := 1
  have up : 9*B-1=(443190237785+347892350976*j) := by dsimp[B,buyer,filing15510];omega

  have arm0_0 : Evidence B N (49243359754+38654705664*j) (133732+104976*j) := contact B N 49243359754 38654705664 28 133732 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (133732+104976*j) 1 := local_interval filing15510 133732 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (443190237785+347892350976*j) (32496875+25509168*j) := contact B N 443190237785 347892350976 28 32496875 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3803931+2985984*j) (32496875+25509168*j) := contact B N 3803931 2985984 8 32496875 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15510 (k : ℕ) (selected : ∃ c ∈ receipts15510, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15510 k)) : Q P (buyer filing15510 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15510 k (physical15510 k) c
    (List.all_eq_true.mp checked15510 c mem) h inv below

#print axioms original15510
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
