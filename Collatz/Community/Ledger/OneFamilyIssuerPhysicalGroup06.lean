import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer15511
import Collatz.Community.Ledger.OneFamilyFundedIssuer15554
import Collatz.Community.Ledger.OneFamilyFundedIssuer15629
import Collatz.Community.Ledger.OneFamilyFundedIssuer15632
import Collatz.Community.Ledger.OneFamilyFundedIssuer15634
import Collatz.Community.Ledger.OneFamilyFundedIssuer15636
import Collatz.Community.Ledger.OneFamilyFundedIssuer15657

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer15511

theorem physical15511 (j : ℕ) : Physical filing15511 j := by
  let B := buyer filing15511 j
  let N : ℕ := 1
  have up : 9*B-1=(279577173977+173946175488*j) := by dsimp[B,buyer,filing15511];omega

  have arm0_0 : Evidence B N (31064130442+19327352832*j) (84362+52488*j) := contact B N 31064130442 19327352832 28 84362 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (84362+52488*j) 1 := local_interval filing15511 84362 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (279577173977+173946175488*j) (27333287+17006112*j) := contact B N 279577173977 173946175488 26 27333287 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (4799259+2985984*j) (27333287+17006112*j) := contact B N 4799259 2985984 7 27333287 17006112 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15511 (k : ℕ) (selected : ∃ c ∈ receipts15511, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15511 k)) : Q P (buyer filing15511 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15511 k (physical15511 k) c
    (List.all_eq_true.mp checked15511 c mem) h inv below

#print axioms original15511
end

section
open OneFamilyFundedIssuer15554

theorem physical15554 (j : ℕ) : Physical filing15554 j := by
  let B := buyer filing15554 j
  let N : ℕ := 1
  have up : 9*B-1=(90211916249+86973087744*j) := by dsimp[B,buyer,filing15554];omega

  have arm0_0 : Evidence B N (10023546250+9663676416*j) (40832+39366*j) := contact B N 10023546250 9663676416 29 40832 39366 j (by decide +kernel)

  have arm0_1 : Evidence B N (40832+39366*j) 1 := local_interval filing15554 40832 39366 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (90211916249+86973087744*j) (8819705+8503056*j) := contact B N 90211916249 86973087744 26 8819705 8503056 j (by decide +kernel)

  have arm1_1 : Evidence B N (3097179+2985984*j) (8819705+8503056*j) := contact B N 3097179 2985984 8 8819705 8503056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15554 (k : ℕ) (selected : ∃ c ∈ receipts15554, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15554 k)) : Q P (buyer filing15554 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15554 k (physical15554 k) c
    (List.all_eq_true.mp checked15554 c mem) h inv below

#print axioms original15554
end

section
open OneFamilyFundedIssuer15629

theorem physical15629 (j : ℕ) : Physical filing15629 j := by
  let B := buyer filing15629 j
  let N : ℕ := 1
  have up : 9*B-1=(465917777657+347892350976*j) := by dsimp[B,buyer,filing15629];omega

  have arm0_0 : Evidence B N (51768641962+38654705664*j) (140590+104976*j) := contact B N 51768641962 38654705664 28 140590 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (140590+104976*j) 1 := local_interval filing15629 140590 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (465917777657+347892350976*j) (51245054+38263752*j) := contact B N 465917777657 347892350976 29 51245054 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (3999003+2985984*j) (51245054+38263752*j) := contact B N 3999003 2985984 9 51245054 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15629 (k : ℕ) (selected : ∃ c ∈ receipts15629, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15629 k)) : Q P (buyer filing15629 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15629 k (physical15629 k) c
    (List.all_eq_true.mp checked15629 c mem) h inv below

#print axioms original15629
end

section
open OneFamilyFundedIssuer15632

theorem physical15632 (j : ℕ) : Physical filing15632 j := by
  let B := buyer filing15632 j
  let N : ℕ := 1
  have up : 9*B-1=(639863953145+347892350976*j) := by dsimp[B,buyer,filing15632];omega

  have arm0_0 : Evidence B N (71095994794+38654705664*j) (193078+104976*j) := contact B N 71095994794 38654705664 28 193078 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (193078+104976*j) 1 := local_interval filing15632 193078 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (639863953145+347892350976*j) (70376930+38263752*j) := contact B N 639863953145 347892350976 29 70376930 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5491995+2985984*j) (70376930+38263752*j) := contact B N 5491995 2985984 9 70376930 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15632 (k : ℕ) (selected : ∃ c ∈ receipts15632, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15632 k)) : Q P (buyer filing15632 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15632 k (physical15632 k) c
    (List.all_eq_true.mp checked15632 c mem) h inv below

#print axioms original15632
end

section
open OneFamilyFundedIssuer15634

theorem physical15634 (j : ℕ) : Physical filing15634 j := by
  let B := buyer filing15634 j
  let N : ℕ := 1
  have up : 9*B-1=(683350497017+347892350976*j) := by dsimp[B,buyer,filing15634];omega

  have arm0_0 : Evidence B N (75927833002+38654705664*j) (206200+104976*j) := contact B N 75927833002 38654705664 28 206200 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (206200+104976*j) 1 := local_interval filing15634 206200 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (683350497017+347892350976*j) (75159899+38263752*j) := contact B N 683350497017 347892350976 29 75159899 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5865243+2985984*j) (75159899+38263752*j) := contact B N 5865243 2985984 9 75159899 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15634 (k : ℕ) (selected : ∃ c ∈ receipts15634, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15634 k)) : Q P (buyer filing15634 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15634 k (physical15634 k) c
    (List.all_eq_true.mp checked15634 c mem) h inv below

#print axioms original15634
end

section
open OneFamilyFundedIssuer15636

theorem physical15636 (j : ℕ) : Physical filing15636 j := by
  let B := buyer filing15636 j
  let N : ℕ := 1
  have up : 9*B-1=(596377409273+347892350976*j) := by dsimp[B,buyer,filing15636];omega

  have arm0_0 : Evidence B N (66264156586+38654705664*j) (179956+104976*j) := contact B N 66264156586 38654705664 28 179956 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (179956+104976*j) 1 := local_interval filing15636 179956 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (596377409273+347892350976*j) (65593961+38263752*j) := contact B N 596377409273 347892350976 29 65593961 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5118747+2985984*j) (65593961+38263752*j) := contact B N 5118747 2985984 9 65593961 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15636 (k : ℕ) (selected : ∃ c ∈ receipts15636, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15636 k)) : Q P (buyer filing15636 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15636 k (physical15636 k) c
    (List.all_eq_true.mp checked15636 c mem) h inv below

#print axioms original15636
end

section
open OneFamilyFundedIssuer15657

theorem physical15657 (j : ℕ) : Physical filing15657 j := by
  let B := buyer filing15657 j
  let N : ℕ := 1
  have up : 9*B-1=(517188945113+347892350976*j) := by dsimp[B,buyer,filing15657];omega

  have arm0_0 : Evidence B N (57465438346+38654705664*j) (156061+104976*j) := contact B N 57465438346 38654705664 28 156061 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (156061+104976*j) 1 := local_interval filing15657 156061 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (517188945113+347892350976*j) (37922822+25509168*j) := contact B N 517188945113 347892350976 28 37922822 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (4439067+2985984*j) (37922822+25509168*j) := contact B N 4439067 2985984 8 37922822 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15657 (k : ℕ) (selected : ∃ c ∈ receipts15657, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15657 k)) : Q P (buyer filing15657 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15657 k (physical15657 k) c
    (List.all_eq_true.mp checked15657 c mem) h inv below

#print axioms original15657
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
