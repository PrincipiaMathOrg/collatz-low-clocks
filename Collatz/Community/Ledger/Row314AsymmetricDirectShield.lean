import Collatz.Community.Ledger.Row314AsymmetricDirect

namespace CollatzConjecture.Row314AsymmetricDirectShield

open Row314AsymmetricDirect (Cell Named zeroCell oneCell sixCell)
open Row314CommonRank (parent Guard)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open ThreeHeightSixGateCertificates (Form Gate value)
open OriginalPaidRayResidual (Merged)
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 10000000

private def sourceForm : Form := ⟨1793458,1119744⟩
private def sourceGate : Gate := ⟨⟨3869499538,2415919104⟩,28,true⟩
private def cheapTicket : Row314FootOne.Ticket := ⟨⟨⟨4779442,3981312⟩,14,false⟩,0,1⟩

private theorem carry_shield {b t u : ℕ}
    (cheapAddress : value sourceForm t=value cheapTicket.gate.form u)
    (address : b=value sourceGate.form t) : Shield b := by
  have cheap : CheapSix (value sourceForm t) := by
    refine Or.inl ⟨by simp only [sourceForm,value]; omega,
      Row314IndependentOwnOne.replace729_146, Row314TwoFamilyIndependentOne.Used.breplace729_146,
      cheapTicket, by simp [Row314IndependentOwnOne.replace729_146,cheapTicket], u, cheapAddress⟩
  have mem : sourceGate∈Row314FootRank.b243_146 := by simp [Row314FootRank.b243_146,sourceGate]
  have legacy : Row314RebookCompSix.LegacyH1 b := by
    refine ⟨?_,_, Row314FootRank.CompanionBook.of243_146, by decide +kernel, sourceGate, mem, ?_⟩
    · rw [address]; simp only [sourceGate,value]; omega
    · rw [address]; simp [value,Nat.add_mod]
  exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨_,cheap,sourceForm,Row314FootRank.b243_146,
    Row314CarrySix.Book.b243_146,sourceGate,mem,t,rfl,address⟩)

inductive SourcePhase : Cell → ℕ → Prop where
  | zero (w : ℕ) : SourcePhase zeroCell (78200+131072*w)
  | one (w : ℕ) : SourcePhase oneCell (34509+131072*w)
  | six (w : ℕ) : SourcePhase sixCell (36025+131072*w)

theorem named {f : Cell} {v : ℕ} (hit : SourcePhase f v) : Named f := by
  cases hit
  · exact .zero
  · exact .one
  · exact .six

theorem source_shield {f : Cell} {v : ℕ} (hit : SourcePhase f v) : Shield (f.buyer.value v) := by
  cases hit with
  | zero w =>
    apply carry_shield (t:=91315512+153055008*w) (u:=25682487+43046721*w)
    all_goals simp only [zeroCell,TriplingLowerAffineForm.value,sourceForm,cheapTicket,sourceGate,value] <;> omega
  | one w =>
    apply carry_shield (t:=40297176+153055008*w) (u:=11333580+43046721*w)
    all_goals simp only [oneCell,TriplingLowerAffineForm.value,sourceForm,cheapTicket,sourceGate,value] <;> omega
  | six w =>
    apply carry_shield (t:=3407507352+12397455648*w) (u:=958361442+3486784401*w)
    all_goals simp only [sixCell,TriplingLowerAffineForm.value,sourceForm,cheapTicket,sourceGate,value] <;> omega

abbrev index (f : Cell) (v : ℕ) : ℕ := (f.buyer.value v-82)/288

private theorem ownOne_address {f : Cell} {v : ℕ} (hit : SourcePhase f v) :
    parent (index f v) = f.buyer.value v ∧ index f v%2=0 := by
  cases hit <;>
    simp only [index,parent,zeroCell,oneCell,sixCell,TriplingLowerAffineForm.value] <;> omega

theorem guard {f : Cell} {v : ℕ} (hit : SourcePhase f v) : Guard (index f v) := by
  have even := (ownOne_address hit).2
  rintro (own | comp | ⟨g,w,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*index f v at own
    omega
  · change (128 : ℕ) ∣ 56+216*index f v at comp
    omega
  · obtain ⟨k,hk⟩ : (4 : ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11)=256*k at hk
    rw [hk,Nat.mul_assoc] at eq
    change 3*(82+288*index f v)=278+256*(k*w) at eq
    omega

theorem shield_index {f : Cell} {v : ℕ} (hit : SourcePhase f v) : Shield (parent (index f v)) := by
  rw [(ownOne_address hit).1]
  exact source_shield hit

theorem cofactor {f : Cell} {v : ℕ} (hit : SourcePhase f v) :
    (f.buyer.value v-82)/576%6291456=426425 := by
  cases hit <;> simp only [zeroCell,oneCell,sixCell,TriplingLowerAffineForm.value] <;> omega

private theorem not_cheap {h : ℕ} (phase : h%3456=2290) : ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,hit⟩
  rcases hit with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p <;> omega

private theorem not_splice {h : ℕ} (phase : h%3456=2290) : ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,hit⟩
  rcases hit with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p | p <;> omega

private theorem not_interior0 {h : ℕ} (phase : h%3456=2290) : ¬Row314JointInterior.Part0 h := by
  intro hit
  change Row314JointInterior.Part0 h at hit
  unfold Row314JointInterior.Part0 at hit
  rcases hit with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p <;> omega

private theorem not_interior1 {h : ℕ} (phase : h%3456=2290) : ¬Row314JointInterior.Part1 h := by
  intro hit
  change Row314JointInterior.Part1 h at hit
  unfold Row314JointInterior.Part1 at hit
  rcases hit with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    | p | p | p | p | p | p | p <;> omega

private theorem old_cuts {h : ℕ} (phase : h%3456=2290) :
    ¬Row314CompSixCuts.Six h ∧ ¬Row314TwoFamilyIndependentFootprints.Checked h := by
  constructor
  · rintro ⟨t,p⟩
    rcases p with p | p | p | p | p | p <;> omega
  · intro ck
    rcases ck with a | b | c | ⟨t,eq,_⟩
    · exact not_cheap phase a
    · exact not_splice phase b
    · rcases c with c | c | c
      · exact not_interior0 phase c
      · exact not_interior1 phase c
      · unfold Row314JointInterior.Part2 at c; omega
    · omega

theorem explicit {f : Cell} {v : ℕ} (hit : SourcePhase f v) :
    Row314TwoFamilyIndependentFootprints.Explicit (index f v) := by
  have even := (ownOne_address hit).2
  have phase : index f v%3456=2290 := by
    cases hit <;> simp only [index,zeroCell,oneCell,sixCell,TriplingLowerAffineForm.value] <;> omega
  exact ⟨Or.inl ⟨even,shield_index hit⟩,by omega,(old_cuts phase).1,(old_cuts phase).2⟩

theorem zero_not_merged : ¬Merged (zeroCell.buyer.value (78200+131072*2)) := by
  apply not_merged_of_phases (s:=306)
  exact Or.inl (by decide +kernel)

theorem one_not_merged : ¬Merged (oneCell.buyer.value (34509+131072*2)) := by
  apply not_merged_of_phases (s:=306)
  exact Or.inr (by decide +kernel)

theorem six_not_merged : ¬Merged (sixCell.buyer.value (36025+131072*4)) := by
  apply not_merged_of_phases (s:=307)
  exact Or.inr (by decide +kernel)

#print axioms source_shield
#print axioms guard
#print axioms cofactor
#print axioms explicit
end CollatzConjecture.Row314AsymmetricDirectShield
