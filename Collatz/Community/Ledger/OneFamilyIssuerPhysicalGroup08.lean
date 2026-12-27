import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer15723
import Collatz.Community.Ledger.OneFamilyFundedIssuer15724
import Collatz.Community.Ledger.OneFamilyFundedIssuer15734
import Collatz.Community.Ledger.OneFamilyFundedIssuer15769
import Collatz.Community.Ledger.OneFamilyFundedIssuer15819
import Collatz.Community.Ledger.OneFamilyFundedIssuer15999
import Collatz.Community.Ledger.OneFamilyFundedIssuer16032

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer15723

theorem physical15723 (j : ℕ) : Physical filing15723 j := by
  let B := buyer filing15723 j
  let N : ℕ := 1
  have up : 9*B-1=(612751967513+347892350976*j) := by dsimp[B,buyer,filing15723];omega

  have arm0_0 : Evidence B N (68083551946+38654705664*j) (184897+104976*j) := contact B N 68083551946 38654705664 28 184897 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (184897+104976*j) 1 := local_interval filing15723 184897 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (612751967513+347892350976*j) (44929970+25509168*j) := contact B N 612751967513 347892350976 28 44929970 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (5259291+2985984*j) (44929970+25509168*j) := contact B N 5259291 2985984 8 44929970 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15723 (k : ℕ) (selected : ∃ c ∈ receipts15723, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15723 k)) : Q P (buyer filing15723 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15723 k (physical15723 k) c
    (List.all_eq_true.mp checked15723 c mem) h inv below

#print axioms original15723
end

section
open OneFamilyFundedIssuer15724

theorem physical15724 (j : ℕ) : Physical filing15724 j := by
  let B := buyer filing15724 j
  let N : ℕ := 1
  have up : 9*B-1=(438805792025+347892350976*j) := by dsimp[B,buyer,filing15724];omega

  have arm0_0 : Evidence B N (48756199114+38654705664*j) (132409+104976*j) := contact B N 48756199114 38654705664 28 132409 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (132409+104976*j) 1 := local_interval filing15724 132409 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (438805792025+347892350976*j) (32175386+25509168*j) := contact B N 438805792025 347892350976 28 32175386 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (3766299+2985984*j) (32175386+25509168*j) := contact B N 3766299 2985984 8 32175386 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15724 (k : ℕ) (selected : ∃ c ∈ receipts15724, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15724 k)) : Q P (buyer filing15724 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15724 k (physical15724 k) c
    (List.all_eq_true.mp checked15724 c mem) h inv below

#print axioms original15724
end

section
open OneFamilyFundedIssuer15734

theorem physical15734 (j : ℕ) : Physical filing15734 j := by
  let B := buyer filing15734 j
  let N : ℕ := 1
  have up : 9*B-1=(677981783321+347892350976*j) := by dsimp[B,buyer,filing15734];omega

  have arm0_0 : Evidence B N (75331309258+38654705664*j) (204580+104976*j) := contact B N 75331309258 38654705664 28 204580 104976 j (by decide +kernel)

  have arm0_1 : Evidence B N (204580+104976*j) 1 := local_interval filing15734 204580 104976 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (677981783321+347892350976*j) (49712939+25509168*j) := contact B N 677981783321 347892350976 28 49712939 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (5819163+2985984*j) (49712939+25509168*j) := contact B N 5819163 2985984 8 49712939 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15734 (k : ℕ) (selected : ∃ c ∈ receipts15734, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15734 k)) : Q P (buyer filing15734 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15734 k (physical15734 k) c
    (List.all_eq_true.mp checked15734 c mem) h inv below

#print axioms original15734
end

section
open OneFamilyFundedIssuer15769

theorem physical15769 (j : ℕ) : Physical filing15769 j := by
  let B := buyer filing15769 j
  let N : ℕ := 1
  have up : 9*B-1=(330222000185+173946175488*j) := by dsimp[B,buyer,filing15769];omega

  have arm0_0 : Evidence B N (36691333354+19327352832*j) (99644+52488*j) := contact B N 36691333354 19327352832 28 99644 52488 j (by decide +kernel)

  have arm0_1 : Evidence B N (99644+52488*j) 1 := local_interval filing15769 99644 52488 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (330222000185+173946175488*j) (48426983+25509168*j) := contact B N 330222000185 173946175488 27 48426983 25509168 j (by decide +kernel)

  have arm1_1 : Evidence B N (5668635+2985984*j) (48426983+25509168*j) := contact B N 5668635 2985984 8 48426983 25509168 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15769 (k : ℕ) (selected : ∃ c ∈ receipts15769, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15769 k)) : Q P (buyer filing15769 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15769 k (physical15769 k) c
    (List.all_eq_true.mp checked15769 c mem) h inv below

#print axioms original15769
end

section
open OneFamilyFundedIssuer15819

theorem physical15819 (j : ℕ) : Physical filing15819 j := by
  let B := buyer filing15819 j
  let N : ℕ := 1
  have up : 9*B-1=(165409262873+86973087744*j) := by dsimp[B,buyer,filing15819];omega

  have arm0_0 : Evidence B N (18378806986+9663676416*j) (49912+26244*j) := contact B N 18378806986 9663676416 28 49912 26244 j (by decide +kernel)

  have arm0_1 : Evidence B N (49912+26244*j) 1 := local_interval filing15819 49912 26244 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (165409262873+86973087744*j) (72771695+38263752*j) := contact B N 165409262873 86973087744 27 72771695 38263752 j (by decide +kernel)

  have arm1_1 : Evidence B N (5678875+2985984*j) (72771695+38263752*j) := contact B N 5678875 2985984 9 72771695 38263752 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15819 (k : ℕ) (selected : ∃ c ∈ receipts15819, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15819 k)) : Q P (buyer filing15819 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15819 k (physical15819 k) c
    (List.all_eq_true.mp checked15819 c mem) h inv below

#print axioms original15819
end

section
open OneFamilyFundedIssuer15999

theorem physical15999 (j : ℕ) : Physical filing15999 j := by
  let B := buyer filing15999 j
  let N : ℕ := 1
  have up : 9*B-1=(59397515225+43486543872*j) := by dsimp[B,buyer,filing15999];omega

  have arm0_0 : Evidence B N (6599723914+4831838208*j) (26885+19683*j) := contact B N 6599723914 4831838208 29 26885 19683 j (by decide +kernel)

  have arm0_1 : Evidence B N (26885+19683*j) 1 := local_interval filing15999 26885 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (59397515225+43486543872*j) (13764950+10077696*j) := contact B N 59397515225 43486543872 20 13764950 10077696 j (by decide +kernel)

  have arm1_1 : Evidence B N (4078503+2985984*j) (13764950+10077696*j) := contact B N 4078503 2985984 3 13764950 10077696 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original15999 (k : ℕ) (selected : ∃ c ∈ receipts15999, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing15999 k)) : Q P (buyer filing15999 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing15999 k (physical15999 k) c
    (List.all_eq_true.mp checked15999 c mem) h inv below

#print axioms original15999
end

section
open OneFamilyFundedIssuer16032

theorem physical16032 (j : ℕ) : Physical filing16032 j := by
  let B := buyer filing16032 j
  let N : ℕ := 1
  have up : 9*B-1=(56000128985+43486543872*j) := by dsimp[B,buyer,filing16032];omega

  have arm0_0 : Evidence B N (6222236554+4831838208*j) (16898+13122*j) := contact B N 6222236554 4831838208 28 16898 13122 j (by decide +kernel)

  have arm0_1 : Evidence B N (16898+13122*j) 1 := local_interval filing16032 16898 13122 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (56000128985+43486543872*j) (12977630+10077696*j) := contact B N 56000128985 43486543872 20 12977630 10077696 j (by decide +kernel)

  have arm1_1 : Evidence B N (3845223+2985984*j) (12977630+10077696*j) := contact B N 3845223 2985984 3 12977630 10077696 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original16032 (k : ℕ) (selected : ∃ c ∈ receipts16032, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing16032 k)) : Q P (buyer filing16032 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing16032 k (physical16032 k) c
    (List.all_eq_true.mp checked16032 c mem) h inv below

#print axioms original16032
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
