import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer17568
import Collatz.Community.Ledger.OneFamilyFundedIssuer17979
import Collatz.Community.Ledger.OneFamilyFundedIssuer17981
import Collatz.Community.Ledger.OneFamilyFundedIssuer18027
import Collatz.Community.Ledger.OneFamilyFundedIssuer18054
import Collatz.Community.Ledger.OneFamilyFundedIssuer18058
import Collatz.Community.Ledger.OneFamilyFundedIssuer18065

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer17568

theorem physical17568 (j : ℕ) : Physical filing17568 j := by
  let B := buyer filing17568 j
  let N : ℕ := 1
  have up : 9*B-1=(215638174169+130459631616*j) := by dsimp[B,buyer,filing17568];omega

  have arm0_0 : Evidence B N (23959797130+14495514624*j) (86758+52488*j) := contact B N 23959797130 14495514624 26 86758 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (86758+52488*j) 1 := local_interval filing17568 86758 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (215638174169+130459631616*j) (213457214+129140163*j) := contact B N 215638174169 130459631616 29 213457214 129140163 j (by decide +kernel)

  have arm1_1 : Evidence B N (9871131+5971968*j) (213457214+129140163*j) := contact B N 9871131 5971968 13 213457214 129140163 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17568 (k : ℕ) (selected : ∃ c ∈ receipts17568, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17568 k)) : Q P (buyer filing17568 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17568 k (physical17568 k) c
    (List.all_eq_true.mp checked17568 c mem) h inv below

#print axioms original17568
end

section
open OneFamilyFundedIssuer17979

theorem physical17979 (j : ℕ) : Physical filing17979 j := by
  let B := buyer filing17979 j
  let N : ℕ := 1
  have up : 9*B-1=(852104709881+695784701952*j) := by dsimp[B,buyer,filing17979];omega

  have arm0_0 : Evidence B N (94678301098+77309411328*j) (385682+314928*j) := contact B N 94678301098 77309411328 29 385682 314928 j (by decide +kernel)

  have arm0_1 : Evidence B N (385682+314928*j) 1 := local_interval filing17979 385682 314928 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (852104709881+695784701952*j) (83307311+68024448*j) := contact B N 852104709881 695784701952 26 83307311 68024448 j (by decide +kernel)

  have arm1_1 : Evidence B N (21941019+17915904*j) (83307311+68024448*j) := contact B N 21941019 17915904 6 83307311 68024448 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17979 (k : ℕ) (selected : ∃ c ∈ receipts17979, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17979 k)) : Q P (buyer filing17979 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17979 k (physical17979 k) c
    (List.all_eq_true.mp checked17979 c mem) h inv below

#print axioms original17979
end

section
open OneFamilyFundedIssuer17981

theorem physical17981 (j : ℕ) : Physical filing17981 j := by
  let B := buyer filing17981 j
  let N : ℕ := 1
  have up : 9*B-1=(657980590697+347892350976*j) := by dsimp[B,buyer,filing17981];omega

  have arm0_0 : Evidence B N (73108954522+38654705664*j) (297817+157464*j) := contact B N 73108954522 38654705664 29 297817 157464 j (by decide +kernel)

  have arm0_1 : Evidence B N (297817+157464*j) 1 := local_interval filing17981 297817 157464 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (657980590697+347892350976*j) (192985415+102036672*j) := contact B N 657980590697 347892350976 26 192985415 102036672 j (by decide +kernel)

  have arm1_1 : Evidence B N (33884955+17915904*j) (192985415+102036672*j) := contact B N 33884955 17915904 7 192985415 102036672 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original17981 (k : ℕ) (selected : ∃ c ∈ receipts17981, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing17981 k)) : Q P (buyer filing17981 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing17981 k (physical17981 k) c
    (List.all_eq_true.mp checked17981 c mem) h inv below

#print axioms original17981
end

section
open OneFamilyFundedIssuer18027

theorem physical18027 (j : ℕ) : Physical filing18027 j := by
  let B := buyer filing18027 j
  let N : ℕ := 1
  have up : 9*B-1=(5186416024025+2783138807808*j) := by dsimp[B,buyer,filing18027];omega

  have arm0_0 : Evidence B N (576268447114+309237645312*j) (2347490+1259712*j) := contact B N 576268447114 309237645312 29 2347490 1259712 j (by decide +kernel)

  have arm0_1 : Evidence B N (2347490+1259712*j) 1 := local_interval filing18027 2347490 1259712 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (5186416024025+2783138807808*j) (213915026+114791256*j) := contact B N 5186416024025 2783138807808 32 213915026 114791256 j (by decide +kernel)

  have arm1_1 : Evidence B N (33386523+17915904*j) (213915026+114791256*j) := contact B N 33386523 17915904 10 213915026 114791256 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18027 (k : ℕ) (selected : ∃ c ∈ receipts18027, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18027 k)) : Q P (buyer filing18027 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18027 k (physical18027 k) c
    (List.all_eq_true.mp checked18027 c mem) h inv below

#print axioms original18027
end

section
open OneFamilyFundedIssuer18054

theorem physical18054 (j : ℕ) : Physical filing18054 j := by
  let B := buyer filing18054 j
  let N : ℕ := 1
  have up : 9*B-1=(5007906269657+2783138807808*j) := by dsimp[B,buyer,filing18054];omega

  have arm0_0 : Evidence B N (556434029962+309237645312*j) (48356105+26873856*j) := contact B N 556434029962 309237645312 23 48356105 26873856 j (by decide +kernel)

  have arm0_1 : Evidence B N (32237403+17915904*j) (48356105+26873856*j) := contact B N 32237403 17915904 1 48356105 26873856 j (by decide +kernel)

  have arm1_0 : Evidence B N (5007906269657+2783138807808*j) (2550029+1417176*j) := contact B N 5007906269657 2783138807808 32 2550029 1417176 j (by decide +kernel)

  have arm1_1 : Evidence B N (2550029+1417176*j) 1 := local_interval filing18054 2550029 1417176 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(arm1_0.join arm1_1)⟩

theorem original18054 (k : ℕ) (selected : ∃ c ∈ receipts18054, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18054 k)) : Q P (buyer filing18054 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18054 k (physical18054 k) c
    (List.all_eq_true.mp checked18054 c mem) h inv below

#print axioms original18054
end

section
open OneFamilyFundedIssuer18058

theorem physical18058 (j : ℕ) : Physical filing18058 j := by
  let B := buyer filing18058 j
  let N : ℕ := 1
  have up : 9*B-1=(9554581159865+5566277615616*j) := by dsimp[B,buyer,filing18058];omega

  have arm0_0 : Evidence B N (1061620128874+618475290624*j) (5125477+2985984*j) := contact B N 1061620128874 618475290624 24 5125477 2985984 j (by decide +kernel)

  have arm0_1 : Evidence B N (5125477+2985984*j) 1 := local_interval filing18058 5125477 2985984 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (9554581159865+5566277615616*j) (131360363+76527504*j) := contact B N 9554581159865 5566277615616 32 131360363 76527504 j (by decide +kernel)

  have arm1_1 : Evidence B N (30752859+17915904*j) (131360363+76527504*j) := contact B N 30752859 17915904 9 131360363 76527504 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18058 (k : ℕ) (selected : ∃ c ∈ receipts18058, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18058 k)) : Q P (buyer filing18058 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18058 k (physical18058 k) c
    (List.all_eq_true.mp checked18058 c mem) h inv below

#print axioms original18058
end

section
open OneFamilyFundedIssuer18065

theorem physical18065 (j : ℕ) : Physical filing18065 j := by
  let B := buyer filing18065 j
  let N : ℕ := 1
  have up : 9*B-1=(147619599641+86973087744*j) := by dsimp[B,buyer,filing18065];omega

  have arm0_0 : Evidence B N (16402177738+9663676416*j) (59392+34992*j) := contact B N 16402177738 9663676416 26 59392 34992 j (by decide +kernel)

  have arm0_1 : Evidence B N (59392+34992*j) 1 := local_interval filing18065 59392 34992 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (147619599641+86973087744*j) (86593526+51018336*j) := contact B N 147619599641 86973087744 25 86593526 51018336 j (by decide +kernel)

  have arm1_1 : Evidence B N (30408699+17915904*j) (86593526+51018336*j) := contact B N 30408699 17915904 8 86593526 51018336 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18065 (k : ℕ) (selected : ∃ c ∈ receipts18065, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18065 k)) : Q P (buyer filing18065 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18065 k (physical18065 k) c
    (List.all_eq_true.mp checked18065 c mem) h inv below

#print axioms original18065
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
