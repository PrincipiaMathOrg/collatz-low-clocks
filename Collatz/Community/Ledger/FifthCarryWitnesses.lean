import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.FifthCarryAxis
namespace CollatzConjecture.FifthCarryWitnesses
open FifthCarryAxis (b d pb pd kb kd)
open Row314FootRank (b243_65 b81_37)
open Row314IndependentOwnOne (replace729_146)
open Row314JointOwnOne (tickets729_499)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

theorem old_b (t : ℕ) : Row314RebookedFootprints.Shield (b t) := by
  obtain ⟨eq,_,_,_,row⟩:=FifthCarryAxis.edge_b t
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  refine ⟨row,b243_65,.of243_65,by decide +kernel,b243_65[4]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change b t%15116544=19172818%15116544
  rw [eq];simp

theorem carry_b (t : ℕ) : Row314CarrySix.Edge (pb t) (b t) := by
  obtain ⟨g,p,_,_,_⟩:=FifthCarryAxis.edge_b t
  exact ⟨_,_,Row314CarrySix.Book.b243_65,b243_65[4]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),FifthCarryAxis.ib t,p,g⟩

theorem cheap_b (t : ℕ) : SixDonor (pb t) := by
  obtain ⟨_,_,receipt,six,_⟩:=FifthCarryAxis.edge_b t
  exact ⟨six,replace729_146,Row314TwoFamilyIndependentOne.Used.breplace729_146,
    replace729_146[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),kb t,receipt⟩

theorem shield_b {R : ℕ→Prop} (t : ℕ) (cheap : R (pb t)) :
    Row314CarrySixShield.Shield R (b t) :=
  .seed (old_b t) (Or.inr ⟨pb t,cheap,carry_b t⟩)

theorem old_d (t : ℕ) : Row314RebookedFootprints.Shield (d t) := by
  obtain ⟨eq,_,_,_,row⟩:=FifthCarryAxis.edge_d t
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  refine ⟨row,b81_37,.of81_37,by decide +kernel,b81_37[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change d t%663552=968338%663552
  rw [eq];simp

theorem carry_d (t : ℕ) : Row314CarrySix.Edge (pd t) (d t) := by
  obtain ⟨g,p,_,_,_⟩:=FifthCarryAxis.edge_d t
  exact ⟨_,_,Row314CarrySix.Book.b81_37,b81_37[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),FifthCarryAxis.id t,p,g⟩

theorem cheap_d (t : ℕ) : SixDonor (pd t) := by
  obtain ⟨_,_,receipt,six,_⟩:=FifthCarryAxis.edge_d t
  exact ⟨six,tickets729_499,Row314TwoFamilyIndependentOne.Used.btickets729_499,
    tickets729_499[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),kd t,receipt⟩

theorem shield_d {R : ℕ→Prop} (t : ℕ) (cheap : R (pd t)) :
    Row314CarrySixShield.Shield R (d t) :=
  .seed (old_d t) (Or.inr ⟨pd t,cheap,carry_d t⟩)


theorem shield (t : ℕ) : Shield (b t) ∧ Shield (d t) :=
  ⟨shield_b t (R:=CheapSix) (Or.inl (cheap_b t)),shield_d t (R:=CheapSix) (Or.inl (cheap_d t))⟩

#print axioms carry_d
#print axioms carry_b
#print axioms cheap_b
#print axioms cheap_d
#print axioms shield
end CollatzConjecture.FifthCarryWitnesses
