import Collatz.Community.Ledger.Row314BoardTernaryIssuerClosed
import Collatz.Community.Ledger.Row314BoardTernaryIssuerKeep
import Collatz.Community.Ledger.Row314BoardT22Family
import Collatz.Community.Ledger.Row314CompFiveLocate

namespace CollatzConjecture.Row314BoardTernaryIssuerFamilies
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314BoardOriginalRemaining (Family Required)
open Row314BoardTernaryIssuerTest (buyers classify comp comp_value source)
open Row314NestedSiblingRule (Mark)

/-- A mark would require Keep at the very same issuer and parameter chosen for this terminal. -/
theorem unmarked {f : Form} (mf : f∈buyers) (j : ℕ) (extra : ℕ → Prop) :
    ¬Mark extra (value f j) := by
  rintro ⟨_,h,_,res,clock,⟨z,picked,used,_⟩,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨p,mp,index,w,param⟩ := classify Row314BoardTernaryIssuerClosed.complete used mf rfl
  obtain ⟨other,chosen,lookup,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : other=z := Option.some.inj (chosen.symm.trans picked)
  subst other
  rw [index] at lookup
  have form := source mp lookup
  have address : parent h = value (comp p.source p.phase) w := by
    calc
      parent h = 2098+2304*(h/8) := by change 82+288*h=_; omega
      _ = value z.claim.form z.parameter := physical.symm
      _ = _ := by rw [comp_value,form,param]
  rw [address] at keep
  exact Row314BoardTernaryIssuerKeep.no_keep mp w keep

private theorem excluded {P : ℕ → Prop} {f : Form} {j u : ℕ}
    (foot : f∈Row314BoardTernaryFoot.buyers) (mark : f∈buyers)
    (addr : parent (2*u)=value f j) : Required P u := by
  intro _ cb _ _ _
  have off : ¬Row314FootRank.Foot (parent (2*u)) := by
    rw [addr]
    exact Row314BoardTernaryFoot.outside foot j
  have hit := Row314NestedOutsideShield.marked_of_outside cb off
  rw [addr] at hit
  exact (unmarked mark j _ hit).elim

theorem t11 (P : ℕ → Prop) : Family P 24 := by
  intro j
  change Required P (23948451+50331648*j)
  apply excluded (f:=⟨13794307858,28991029248⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(23948451+50331648*j))=13794307858+28991029248*j
  omega

theorem t21 (P : ℕ → Prop) : Family P 26 := by
  intro j
  change Required P (7171235+150994944*j)
  apply excluded (f:=⟨4130631442,86973087744⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(7171235+150994944*j))=4130631442+86973087744*j
  omega

theorem t32 (P : ℕ → Prop) : Family P 29 := by
  intro j
  change Required P (107834531+452984832*j)
  apply excluded (f:=⟨62112689938,260919263232⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(107834531+452984832*j))=62112689938+260919263232*j
  omega

theorem t52 (P : ℕ → Prop) : Family P 33 := by
  intro j
  change Required P (711814307+4076863488*j)
  apply excluded (f:=⟨410005040914,2348273369088⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(711814307+4076863488*j))=410005040914+2348273369088*j
  omega

/-- Four more complete, disjoint original rows leave precisely 26 representatives. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 24 → i ≠ 26 → i ≠ 27 → i ≠ 29 → i ≠ 30 →
        i ≠ 31 → i ≠ 32 → i ≠ 33 → Family P i := by
  rw [Row314BoardT22Family.remaining_iff inv]
  constructor
  · exact fun all i _ _ h27 _ h30 h31 h32 _ => all i h27 h30 h31 h32
  · intro rest i h27 h30 h31 h32
    by_cases h24 : i=24
    · exact h24 ▸ t11 P
    by_cases h26 : i=26
    · exact h26 ▸ t21 P
    by_cases h29 : i=29
    · exact h29 ▸ t32 P
    by_cases h33 : i=33
    · exact h33 ▸ t52 P
    exact rest i h24 h26 h27 h29 h30 h31 h32 h33

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => i ≠ 24 ∧ i ≠ 26 ∧ i ≠ 27 ∧ i ≠ 29 ∧
      i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 32 ∧ i ≠ 33)).card = 26 := by decide +kernel

#print axioms unmarked
#print axioms t11
#print axioms remaining_iff
#print axioms remaining_count
end CollatzConjecture.Row314BoardTernaryIssuerFamilies
