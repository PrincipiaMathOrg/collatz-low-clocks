import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer18646
import Collatz.Community.Ledger.OneFamilyFundedIssuer18680
import Collatz.Community.Ledger.OneFamilyFundedIssuer18687
import Collatz.Community.Ledger.OneFamilyFundedIssuer18713
import Collatz.Community.Ledger.OneFamilyFundedIssuer18715
import Collatz.Community.Ledger.OneFamilyFundedIssuer18806
import Collatz.Community.Ledger.OneFamilyFundedIssuer18818

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer18646

theorem physical18646 (j : ℕ) : Physical filing18646 j := by
  let B := buyer filing18646 j
  let N : ℕ := 1
  have up : 9*B-1=(5167633977305+2783138807808*j) := by dsimp[B,buyer,filing18646];omega

  have arm0_0 : Evidence B N (574181553034+309237645312*j) (1973522+1062882*j) := contact B N 574181553034 309237645312 34 1973522 1062882 j (by decide +kernel)

  have arm0_1 : Evidence B N (1973522+1062882*j) 1 := local_interval filing18646 1973522 1062882 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (5167633977305+2783138807808*j) (757832375+408146688*j) := contact B N 5167633977305 2783138807808 27 757832375 408146688 j (by decide +kernel)

  have arm1_1 : Evidence B N (199593711+107495424*j) (757832375+408146688*j) := contact B N 199593711 107495424 6 757832375 408146688 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18646 (k : ℕ) (selected : ∃ c ∈ receipts18646, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18646 k)) : Q P (buyer filing18646 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18646 k (physical18646 k) c
    (List.all_eq_true.mp checked18646 c mem) h inv below

#print axioms original18646
end

section
open OneFamilyFundedIssuer18680

theorem physical18680 (j : ℕ) : Physical filing18680 j := by
  let B := buyer filing18680 j
  let N : ℕ := 1
  have up : 9*B-1=(1698586651097+1391569403904*j) := by dsimp[B,buyer,filing18680];omega

  have arm0_0 : Evidence B N (188731850122+154618822656*j) (512546+419904*j) := contact B N 188731850122 154618822656 28 512546 419904 j (by decide +kernel)

  have arm0_1 : Evidence B N (512546+419904*j) 1 := local_interval filing18680 512546 419904 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (1698586651097+1391569403904*j) (295226495+241864704*j) := contact B N 1698586651097 1391569403904 22 295226495 241864704 j (by decide +kernel)

  have arm1_1 : Evidence B N (131211775+107495424*j) (295226495+241864704*j) := contact B N 131211775 107495424 2 295226495 241864704 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18680 (k : ℕ) (selected : ∃ c ∈ receipts18680, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18680 k)) : Q P (buyer filing18680 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18680 k (physical18680 k) c
    (List.all_eq_true.mp checked18680 c mem) h inv below

#print axioms original18680
end

section
open OneFamilyFundedIssuer18687

theorem physical18687 (j : ℕ) : Physical filing18687 j := by
  let B := buyer filing18687 j
  let N : ℕ := 1
  have up : 9*B-1=(31345652108249+22265110462464*j) := by dsimp[B,buyer,filing18687];omega

  have arm0_0 : Evidence B N (3482850234250+2473901162496*j) (227004095+161243136*j) := contact B N 3482850234250 2473901162496 25 227004095 161243136 j (by decide +kernel)

  have arm0_1 : Evidence B N (151336063+107495424*j) (227004095+161243136*j) := contact B N 151336063 107495424 1 227004095 161243136 j (by decide +kernel)

  have arm1_0 : Evidence B N (31345652108249+22265110462464*j) (13467284+9565938*j) := contact B N 31345652108249 22265110462464 37 13467284 9565938 j (by decide +kernel)

  have arm1_1 : Evidence B N (13467284+9565938*j) 1 := local_interval filing18687 13467284 9565938 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(arm1_0.join arm1_1)⟩

theorem original18687 (k : ℕ) (selected : ∃ c ∈ receipts18687, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18687 k)) : Q P (buyer filing18687 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18687 k (physical18687 k) c
    (List.all_eq_true.mp checked18687 c mem) h inv below

#print axioms original18687
end

section
open OneFamilyFundedIssuer18713

theorem physical18713 (j : ℕ) : Physical filing18713 j := by
  let B := buyer filing18713 j
  let N : ℕ := 1
  have up : 9*B-1=(202548306990041+133590662774784*j) := by dsimp[B,buyer,filing18713];omega

  have arm0_0 : Evidence B N (22505367443338+14843406974976*j) (108655379+71663616*j) := contact B N 22505367443338 14843406974976 24 108655379 71663616 j (by decide +kernel)

  have arm0_1 : Evidence B N (108655379+71663616*j) 1 := local_interval filing18713 108655379 71663616 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (202548306990041+133590662774784*j) (522134723+344373768*j) := contact B N 202548306990041 133590662774784 36 522134723 344373768 j (by decide +kernel)

  have arm1_1 : Evidence B N (162983067+107495424*j) (522134723+344373768*j) := contact B N 162983067 107495424 11 522134723 344373768 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18713 (k : ℕ) (selected : ∃ c ∈ receipts18713, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18713 k)) : Q P (buyer filing18713 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18713 k (physical18713 k) c
    (List.all_eq_true.mp checked18713 c mem) h inv below

#print axioms original18713
end

section
open OneFamilyFundedIssuer18715

theorem physical18715 (j : ℕ) : Physical filing18715 j := by
  let B := buyer filing18715 j
  let N : ℕ := 1
  have up : 9*B-1=(310750791887321+178120883699712*j) := by dsimp[B,buyer,filing18715];omega

  have arm0_0 : Evidence B N (34527865765258+19791209299968*j) (316468991+181398528*j) := contact B N 34527865765258 19791209299968 31 316468991 181398528 j (by decide +kernel)

  have arm0_1 : Evidence B N (187537179+107495424*j) (316468991+181398528*j) := contact B N 187537179 107495424 4 316468991 181398528 j (by decide +kernel)

  have arm1_0 : Evidence B N (310750791887321+178120883699712*j) (150199150+86093442*j) := contact B N 310750791887321 178120883699712 40 150199150 86093442 j (by decide +kernel)

  have arm1_1 : Evidence B N (150199150+86093442*j) 1 := local_interval filing18715 150199150 86093442 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(arm1_0.join arm1_1)⟩

theorem original18715 (k : ℕ) (selected : ∃ c ∈ receipts18715, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18715 k)) : Q P (buyer filing18715 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18715 k (physical18715 k) c
    (List.all_eq_true.mp checked18715 c mem) h inv below

#print axioms original18715
end

section
open OneFamilyFundedIssuer18806

theorem physical18806 (j : ℕ) : Physical filing18806 j := by
  let B := buyer filing18806 j
  let N : ℕ := 1
  have up : 9*B-1=(2634480903973337+1424967069597696*j) := by dsimp[B,buyer,filing18806];omega

  have arm0_0 : Evidence B N (292720100441482+158329674399744*j) (3577278143+1934917632*j) := contact B N 292720100441482 158329674399744 29 3577278143 1934917632 j (by decide +kernel)

  have arm0_1 : Evidence B N (2384852095+1289945088*j) (3577278143+1934917632*j) := contact B N 2384852095 1289945088 1 3577278143 1934917632 j (by decide +kernel)

  have arm1_0 : Evidence B N (2634480903973337+1424967069597696*j) (848904872+459165024*j) := contact B N 2634480903973337 1424967069597696 39 848904872 459165024 j (by decide +kernel)

  have arm1_1 : Evidence B N (848904872+459165024*j) 1 := local_interval filing18806 848904872 459165024 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(arm1_0.join arm1_1)⟩

theorem original18806 (k : ℕ) (selected : ∃ c ∈ receipts18806, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18806 k)) : Q P (buyer filing18806 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18806 k (physical18806 k) c
    (List.all_eq_true.mp checked18806 c mem) h inv below

#print axioms original18806
end

section
open OneFamilyFundedIssuer18818

theorem physical18818 (j : ℕ) : Physical filing18818 j := by
  let B := buyer filing18818 j
  let N : ℕ := 1
  have up : 9*B-1=(186790916083193+178120883699712*j) := by dsimp[B,buyer,filing18818];omega

  have arm0_0 : Evidence B N (20754546231466+19791209299968*j) (95114050+90699264*j) := contact B N 20754546231466 19791209299968 32 95114050 90699264 j (by decide +kernel)

  have arm0_1 : Evidence B N (95114050+90699264*j) 1 := local_interval filing18818 95114050 90699264 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (186790916083193+178120883699712*j) (15408476075+14693280768*j) := contact B N 186790916083193 178120883699712 31 15408476075 14693280768 j (by decide +kernel)

  have arm1_1 : Evidence B N (8116398919+7739670528*j) (15408476075+14693280768*j) := contact B N 8116398919 7739670528 7 15408476075 14693280768 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18818 (k : ℕ) (selected : ∃ c ∈ receipts18818, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18818 k)) : Q P (buyer filing18818 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18818 k (physical18818 k) c
    (List.all_eq_true.mp checked18818 c mem) h inv below

#print axioms original18818
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
