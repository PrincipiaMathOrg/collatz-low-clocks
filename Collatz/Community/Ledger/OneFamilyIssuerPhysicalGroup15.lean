import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer18066
import Collatz.Community.Ledger.OneFamilyFundedIssuer18077
import Collatz.Community.Ledger.OneFamilyFundedIssuer18079
import Collatz.Community.Ledger.OneFamilyFundedIssuer18159
import Collatz.Community.Ledger.OneFamilyFundedIssuer18191
import Collatz.Community.Ledger.OneFamilyFundedIssuer18200
import Collatz.Community.Ledger.OneFamilyFundedIssuer18213

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer18066

theorem physical18066 (j : ℕ) : Physical filing18066 j := by
  let B := buyer filing18066 j
  let N : ℕ := 1
  have up : 9*B-1=(115004691737+86973087744*j) := by dsimp[B,buyer,filing18066];omega

  have arm0_0 : Evidence B N (12778299082+9663676416*j) (46270+34992*j) := contact B N 12778299082 9663676416 26 46270 34992 j (by decide +kernel)

  have arm0_1 : Evidence B N (46270+34992*j) 1 := local_interval filing18066 46270 34992 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (115004691737+86973087744*j) (67461650+51018336*j) := contact B N 115004691737 86973087744 25 67461650 51018336 j (by decide +kernel)

  have arm1_1 : Evidence B N (23690235+17915904*j) (67461650+51018336*j) := contact B N 23690235 17915904 8 67461650 51018336 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18066 (k : ℕ) (selected : ∃ c ∈ receipts18066, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18066 k)) : Q P (buyer filing18066 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18066 k (physical18066 k) c
    (List.all_eq_true.mp checked18066 c mem) h inv below

#print axioms original18066
end

section
open OneFamilyFundedIssuer18077

theorem physical18077 (j : ℕ) : Physical filing18077 j := by
  let B := buyer filing18077 j
  let N : ℕ := 1
  have up : 9*B-1=(95213944889+86973087744*j) := by dsimp[B,buyer,filing18077];omega

  have arm0_0 : Evidence B N (10579327210+9663676416*j) (43096+39366*j) := contact B N 10579327210 9663676416 29 43096 39366 j (by decide +kernel)

  have arm0_1 : Evidence B N (43096+39366*j) 1 := local_interval filing18077 43096 39366 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (95213944889+86973087744*j) (111704831+102036672*j) := contact B N 95213944889 86973087744 24 111704831 102036672 j (by decide +kernel)

  have arm1_1 : Evidence B N (19613467+17915904*j) (111704831+102036672*j) := contact B N 19613467 17915904 7 111704831 102036672 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18077 (k : ℕ) (selected : ∃ c ∈ receipts18077, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18077 k)) : Q P (buyer filing18077 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18077 k (physical18077 k) c
    (List.all_eq_true.mp checked18077 c mem) h inv below

#print axioms original18077
end

section
open OneFamilyFundedIssuer18079

theorem physical18079 (j : ℕ) : Physical filing18079 j := by
  let B := buyer filing18079 j
  let N : ℕ := 1
  have up : 9*B-1=(138700488761+86973087744*j) := by dsimp[B,buyer,filing18079];omega

  have arm0_0 : Evidence B N (15411165418+9663676416*j) (62779+39366*j) := contact B N 15411165418 9663676416 29 62779 39366 j (by decide +kernel)

  have arm0_1 : Evidence B N (62779+39366*j) 1 := local_interval filing18079 62779 39366 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (138700488761+86973087744*j) (162723167+102036672*j) := contact B N 138700488761 86973087744 24 162723167 102036672 j (by decide +kernel)

  have arm1_1 : Evidence B N (28571419+17915904*j) (162723167+102036672*j) := contact B N 28571419 17915904 7 162723167 102036672 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18079 (k : ℕ) (selected : ∃ c ∈ receipts18079, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18079 k)) : Q P (buyer filing18079 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18079 k (physical18079 k) c
    (List.all_eq_true.mp checked18079 c mem) h inv below

#print axioms original18079
end

section
open OneFamilyFundedIssuer18159

theorem physical18159 (j : ℕ) : Physical filing18159 j := by
  let B := buyer filing18159 j
  let N : ℕ := 1
  have up : 9*B-1=(1169254211993+695784701952*j) := by dsimp[B,buyer,filing18159];omega

  have arm0_0 : Evidence B N (129917134666+77309411328*j) (595385+354294*j) := contact B N 129917134666 77309411328 32 595385 354294 j (by decide +kernel)

  have arm0_1 : Evidence B N (595385+354294*j) 1 := local_interval filing18159 595385 354294 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1169254211993+695784701952*j) (128603153+76527504*j) := contact B N 1169254211993 695784701952 29 128603153 76527504 j (by decide +kernel)

  have arm1_1 : Evidence B N (30107367+17915904*j) (128603153+76527504*j) := contact B N 30107367 17915904 9 128603153 76527504 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18159 (k : ℕ) (selected : ∃ c ∈ receipts18159, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18159 k)) : Q P (buyer filing18159 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18159 k (physical18159 k) c
    (List.all_eq_true.mp checked18159 c mem) h inv below

#print axioms original18159
end

section
open OneFamilyFundedIssuer18191

theorem physical18191 (j : ℕ) : Physical filing18191 j := by
  let B := buyer filing18191 j
  let N : ℕ := 1
  have up : 9*B-1=(743456838617+695784701952*j) := by dsimp[B,buyer,filing18191];omega

  have arm0_0 : Evidence B N (82606315402+77309411328*j) (299116+279936*j) := contact B N 82606315402 77309411328 26 299116 279936 j (by decide +kernel)

  have arm0_1 : Evidence B N (299116+279936*j) 1 := local_interval filing18191 299116 279936 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (743456838617+695784701952*j) (64609055+60466176*j) := contact B N 743456838617 695784701952 23 64609055 60466176 j (by decide +kernel)

  have arm1_1 : Evidence B N (19143423+17915904*j) (64609055+60466176*j) := contact B N 19143423 17915904 3 64609055 60466176 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18191 (k : ℕ) (selected : ∃ c ∈ receipts18191, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18191 k)) : Q P (buyer filing18191 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18191 k (physical18191 k) c
    (List.all_eq_true.mp checked18191 c mem) h inv below

#print axioms original18191
end

section
open OneFamilyFundedIssuer18200

theorem physical18200 (j : ℕ) : Physical filing18200 j := by
  let B := buyer filing18200 j
  let N : ℕ := 1
  have up : 9*B-1=(2107469342681+1391569403904*j) := by dsimp[B,buyer,filing18200];omega

  have arm0_0 : Evidence B N (234163260298+154618822656*j) (847901+559872*j) := contact B N 234163260298 154618822656 26 847901 559872 j (by decide +kernel)

  have arm0_1 : Evidence B N (847901+559872*j) 1 := local_interval filing18200 847901 559872 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (2107469342681+1391569403904*j) (91573307+60466176*j) := contact B N 2107469342681 1391569403904 24 91573307 60466176 j (by decide +kernel)

  have arm1_1 : Evidence B N (27132831+17915904*j) (91573307+60466176*j) := contact B N 27132831 17915904 3 91573307 60466176 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18200 (k : ℕ) (selected : ∃ c ∈ receipts18200, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18200 k)) : Q P (buyer filing18200 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18200 k (physical18200 k) c
    (List.all_eq_true.mp checked18200 c mem) h inv below

#print axioms original18200
end

section
open OneFamilyFundedIssuer18213

theorem physical18213 (j : ℕ) : Physical filing18213 j := by
  let B := buyer filing18213 j
  let N : ℕ := 1
  have up : 9*B-1=(1471642703081+1391569403904*j) := by dsimp[B,buyer,filing18213];omega

  have arm0_0 : Evidence B N (163515855898+154618822656*j) (592088+559872*j) := contact B N 163515855898 154618822656 26 592088 559872 j (by decide +kernel)

  have arm0_1 : Evidence B N (592088+559872*j) 1 := local_interval filing18213 592088 559872 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1471642703081+1391569403904*j) (485586170+459165024*j) := contact B N 1471642703081 1391569403904 29 485586170 459165024 j (by decide +kernel)

  have arm1_1 : Evidence B N (18946815+17915904*j) (485586170+459165024*j) := contact B N 18946815 17915904 8 485586170 459165024 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18213 (k : ℕ) (selected : ∃ c ∈ receipts18213, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18213 k)) : Q P (buyer filing18213 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18213 k (physical18213 k) c
    (List.all_eq_true.mp checked18213 c mem) h inv below

#print axioms original18213
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
