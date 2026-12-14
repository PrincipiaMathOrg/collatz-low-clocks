import Collatz.Community.Ledger.FifthCarryAxis
import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture.FifthRankReplacement
open FifthCarryAxis (b d)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Hit (x : ℕ) : Prop := x%17846465180606059534306246656=2468080437824737657782053074
instance (x : ℕ) : Decidable (Hit x) := by unfold Hit;infer_instance

theorem hit_iff {x : ℕ} : Hit x ↔ ∃ t,x=b t := by
  constructor
  · intro yes
    refine ⟨x/17846465180606059534306246656,?_⟩
    unfold Hit at yes;unfold b;omega
  · rintro ⟨t,rfl⟩
    unfold Hit b;omega

theorem donor_off (t : ℕ) : ¬Hit (d t) := by
  have sep : RebookedCrossedCuts.separated 217411281963312367150738 1572081206902992767287296
    2468080437824737657782053074 17846465180606059534306246656 := by decide +kernel
  exact RebookedCrossedCuts.excludes sep t

def weight (W : ℕ→ℕ) (r x : ℕ) : ℕ := if Hit x then W x+r*x else W x

theorem outside (W : ℕ→ℕ) (r : ℕ) {x : ℕ} (off : ¬Hit x) : weight W r x=W x := if_neg off

theorem base_interval (W : ℕ→ℕ) (r : ℕ) {x : ℕ} (base : x<b 0) : weight W r x=W x := by
  apply outside
  rintro hit
  obtain ⟨t,rfl⟩:=hit_iff.mp hit
  unfold b at base
  omega

theorem other_rows (W : ℕ→ℕ) (r : ℕ) {x : ℕ} (other : x%576≠82) : weight W r x=W x := by
  apply outside
  rintro hit
  obtain ⟨t,rfl⟩:=hit_iff.mp hit
  exact other (FifthCarryAxis.edge_b t).2.2.2.2

theorem old_le (W : ℕ→ℕ) (r x : ℕ) : W x≤weight W r x := by
  unfold weight
  split <;> omega

theorem at_donor (W : ℕ→ℕ) (r t : ℕ) : weight W r (d t)=W (d t) := by
  simp only [weight,if_neg (donor_off t)]

theorem at_caller (W : ℕ→ℕ) (r t : ℕ) : weight W r (b t)=W (b t)+r*b t := by
  simp only [weight,if_pos (hit_iff.mpr ⟨t,rfl⟩)]

theorem strict (W : ℕ→ℕ) {r : ℕ} (pos : 0<r) (t : ℕ) : W (b t)<weight W r (b t) := by
  rw [at_caller]
  have bp : 0<b t := by unfold b;omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos pos bp)

/-- Every former purchase can use its original caller and quantified budget. -/
theorem replay {W : ℕ→ℕ} {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (cost : ∀ t,W (d t)<W (b t)) (r x : ℕ) (next : TriplingAgreementBelowWith (weight W r) P x) :
    TriplingAgreementBelowWith W P x := by
  intro y yp unit before
  have ceiling := before.trans_le (old_le W r x)
  by_cases yes : Hit y
  · obtain ⟨t,rfl⟩:=hit_iff.mp yes
    obtain ⟨_,_,_,_,_,dp,dr,_⟩:=FifthCarryAxis.source t
    apply FifthCarryAxis.purchase inv t
    apply next _ dp dr
    rw [at_donor]
    exact (cost t).trans ceiling
  · apply next y yp unit
    simpa only [weight,if_neg yes] using ceiling

theorem unraised {W : ℕ→ℕ} {P : ℕ→Prop} (r : ℕ) {x : ℕ} (off : ¬Hit x)
    (prior : TriplingAgreementBelowWith W P x) : TriplingAgreementBelowWith (weight W r) P x := by
  intro y yp unit smaller
  apply prior y yp unit
  have keep : weight W r x=W x := by simp only [weight,if_neg off]
  exact (old_le W r y).trans_lt (smaller.trans_eq keep)

def Prior (W : ℕ→ℕ) (guard P : ℕ→Prop) : Prop :=
  ∀ h,guard h → TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1))

def Remaining (W : ℕ→ℕ) (guard P : ℕ→Prop) (r : ℕ) : Prop :=
  ∀ h,guard h → ¬Hit (82+288*h) →
    TriplingAgreementBelowWith (weight W r) P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1))

theorem transfer {W : ℕ→ℕ} {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (cost : ∀ t,W (d t)<W (b t)) (guard : ℕ→Prop) (r : ℕ) : Prior W guard P ↔ Remaining W guard P r := by
  constructor
  · intro old h inside _ smaller
    exact old h inside (replay inv cost r _ smaller)
  · intro updated h inside old
    by_cases on : Hit (82+288*h)
    · obtain ⟨t,form⟩:=hit_iff.mp on
      rw [form] at old ⊢
      obtain ⟨_,_,_,_,_,dp,dr,_⟩:=FifthCarryAxis.source t
      exact FifthCarryAxis.purchase inv t (old _ dp dr (cost t))
    · exact updated h inside on (unraised r on old)

#print axioms donor_off
#print axioms base_interval
#print axioms other_rows
#print axioms strict
#print axioms replay
#print axioms unraised
#print axioms transfer
end CollatzConjecture.FifthRankReplacement
