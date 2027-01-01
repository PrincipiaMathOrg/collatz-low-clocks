import Collatz.Community.Ledger.OneFamilySparse15280Intervals
import Collatz.Community.Ledger.OneFamilySparse15280Phase

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem pullback (a r residue j : ℕ)
    (form : 176+256*r = a+94143178827*residue)
    (table : (List.range 256).all (fun i => decide ((a+94143178827*i)%256=176 → i=residue)) = true)
    (phase : (a+94143178827*j)%256=176) :
    a+94143178827*j = 176+256*(r+94143178827*(j/256)) := by
  have div := Nat.mod_add_div j 256
  have split : a+94143178827*j =
      (a+94143178827*(j%256)) + 256*(94143178827*(j/256)) := by omega
  have small : (a+94143178827*(j%256))%256=176 := by
    rw [split] at phase
    simpa using phase
  have mem : j%256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq := of_decide_eq_true (List.all_eq_true.mp table _ mem)
  have value : j%256 = residue := eq small
  omega

private theorem on_row {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (a r residue j : ℕ)
    (form : 176+256*r = a+94143178827*residue)
    (table : (List.range 256).all (fun i => decide ((a+94143178827*i)%256=176 → i=residue)) = true)
    (eligible : ∀ q, TriplingAgreementBelowWith V P (buyer (176+256*(r+94143178827*q))) →
        Q P (buyer (176+256*(r+94143178827*q))))
    (below : TriplingAgreementBelowWith V P (buyer (a+94143178827*j))) :
    Q P (buyer (a+94143178827*j)) := by
  by_cases live : S (buyer (a+94143178827*j))
  · have addr := pullback a r residue j form table (phase _ live)
    rw [addr] at below ⊢
    exact eligible (j/256) below
  · change ¬ sparse Nat.size paperRequests (buyer (a+94143178827*j))=true at live
    have off := Bool.eq_false_iff.mpr live
    let b := buyer (a+94143178827*j)
    have pos : 0 < b := by dsimp [b, buyer]; omega
    have price : V b = 9*196609*b := by simp [b, V, rank, off]
    have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (show 196609*b ≤ V b by rw [price]; omega)
    have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0 < 9*b-1 by omega)
      (show 196609*(9*b-1) ≤ V b by rw [price]; omega)
    exact lo.trans hi.symm

theorem original_40690708265 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (40690708265+94143178827*j)) → Q P (buyer (40690708265+94143178827*j)) :=
  on_row inv 40690708265 19649528070 53 j (by decide +kernel) (by decide +kernel) (eligible_19649528070 inv)

#print axioms original_40690708265

theorem original_28848533400 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (28848533400+94143178827*j)) → Q P (buyer (28848533400+94143178827*j)) :=
  on_row inv 28848533400 26590458628 72 j (by decide +kernel) (by decide +kernel) (eligible_26590458628 inv)

#print axioms original_28848533400

theorem original_75096796169 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (75096796169+94143178827*j)) → Q P (buyer (75096796169+94143178827*j)) :=
  on_row inv 75096796169 55087618911 149 j (by decide +kernel) (by decide +kernel) (eligible_55087618911 inv)

#print axioms original_75096796169

theorem original_54018098790 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (54018098790+94143178827*j)) → Q P (buyer (54018098790+94143178827*j)) :=
  on_row inv 54018098790 58315001380 158 j (by decide +kernel) (by decide +kernel) (eligible_58315001380 inv)

#print axioms original_54018098790

theorem original_70563518982 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (70563518982+94143178827*j)) → Q P (buyer (70563518982+94143178827*j)) :=
  on_row inv 70563518982 70147529281 190 j (by decide +kernel) (by decide +kernel) (eligible_70147529281 inv)

#print axioms original_70563518982

theorem original_37972448055 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (37972448055+94143178827*j)) → Q P (buyer (37972448055+94143178827*j)) :=
  on_row inv 37972448055 74800928710 203 j (by decide +kernel) (by decide +kernel) (eligible_74800928710 inv)

#print axioms original_37972448055

end CollatzConjecture.OneFamilySparse15280
