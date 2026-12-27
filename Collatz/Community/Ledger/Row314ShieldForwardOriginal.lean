import Collatz.Community.Ledger.Row314ShieldForwardLaws
import Collatz.Community.Ledger.Row314ShieldPeriodOriginal
import Collatz.Community.Ledger.Row314CriticalOriginal
namespace CollatzConjecture.Row314ShieldForwardOriginal
open ThreeHeightSixGateCertificates (Form value)
open Row314ShieldTrees (mem select onRay_iff)
open Row314ShieldPeriodRules (Image)
open Row314ShieldPeriodData
open Row314ShieldForwardLaws
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314ConditionalInterior (Transition)
open private directTable sixTable from Collatz.Community.Ledger.Row314ShieldNamedInputs

private theorem valid_named {cut p : ℕ} {t : Row314ShieldTrees.Tree Form}
    (allFits : Row314ShieldTrees.any (fun f => decide (¬Fits cut p f)) t=false) {f : Form}
    (inside : mem f t) : Fits cut p f := by
  by_contra bad
  have h : Row314ShieldTrees.any (fun f => decide (¬Fits cut p f)) t=true := by
    exact (select _ _).mpr ⟨f,inside,decide_eq_true bad⟩
  rw [allFits] at h
  cases h

theorem direct : Forward Row314RepriceLower.DirectImages seedP := by
  have bound : Row314ShieldTrees.any (fun f => decide (¬Fits ownCut seedP f)) directTable=false := by decide +kernel
  refine convert (A:=Row314RepriceLower.DirectImages) (p:=seedP) (B:=fun n=>∃ f,mem f directTable ∧ ∃t,n=value f t) ?_ ?_
  · intro n
    rw [←Row314ShieldNamedInputs.direct_iff]
    simp only [Row314ShieldNamedInputs.direct,select,onRay_iff]
  · exact some_at (fun g h=>reaches g (valid_named bound h))

theorem images : Forward Row314TwoFamilyLower.SixImages sixP := by
  have bound : Row314ShieldTrees.any (fun f => decide (¬Fits sixCut sixP f)) sixTable=false := by decide +kernel
  refine convert (A:=Row314TwoFamilyLower.SixImages) (p:=sixP) (B:=fun n=> n%4608=946 ∧ ∃ f,mem f sixTable ∧ ∃t,n=value f t) ?_ ?_
  · intro n
    rw [←Row314ShieldNamedInputs.six_iff]
    simp only [Row314ShieldNamedInputs.six,Bool.and_eq_true,decide_eq_true_eq,select,onRay_iff]
  · exact both (phase (by decide +kernel)) (some_at (fun g h=>reaches g (valid_named bound h)))

theorem cheap : Forward CheapSix sixP := by
  have u : Forward Row314TwoFamilyIndependentOne.SixDonor sixP := by
    apply both (phase (by decide +kernel))
    exact convert (fun n => (Row314ShieldOriginalLookup.used_iff n).symm) used
  exact either u (either (both (phase (by decide +kernel)) bare) images)

theorem starts : Forward (Row314ShieldCarryCriterion.seed CheapSix) seedP :=
  both (phase (by decide +kernel)) (either direct (incoming CheapSix cheap))

def via (n : ℕ) := ∃ b, Row314ShieldCarryCriterion.seed CheapSix b ∧ Transition b n

private theorem via_repr (n : ℕ) : via n ↔ ∃f,∃rs,Row314ConditionalInterior.Registered f rs ∧
    ∃r∈rs, n%576=82 ∧ Image (Row314ShieldCarryCriterion.seed CheapSix) f r.gate.form n := by
  constructor
  · rintro ⟨b,src,one,f,rs,reg,r,inside,t,rfl,rfl⟩
    exact ⟨f,rs,reg,r,inside,one,t,rfl,src⟩
  · rintro ⟨f,rs,reg,r,inside,one,t,rfl,src⟩
    exact ⟨_,src,one,f,rs,reg,r,inside,t,rfl,rfl⟩

theorem next : Forward via ownP := by
  apply convert via_repr
  apply unrestricted
  intro f
  apply some_at
  intro rs reg
  apply some_at
  intro r inside
  have entry := of_decide_eq_true (List.all_eq_true.mp (interior_census reg) r inside)
  rcases entry with ⟨c,s⟩|valid
  · have empty (n) : ¬(n%576=82 ∧ Image (Row314ShieldCarryCriterion.seed CheapSix) f r.gate.form n) := by
      rintro ⟨one,t,rfl,_⟩
      have eq : value r.gate.form t%576 = r.gate.form.constant%576 := by simp [value,Nat.add_mod,Nat.mul_mod,s]
      exact c (eq.symm.trans one)
    exact fun n h => (empty n h).elim
  · exact both (phase (by decide +kernel)) (image_of_valid starts _ _ valid)

theorem shield : Forward Shield ownP := by
  refine convert (A:=Shield) (p:=ownP) (B:=fun n=>Row314ShieldCarryCriterion.seed CheapSix n ∨ via n) ?_ ?_
  · intro n
    change Row314CarrySixShield.Shield CheapSix n ↔ _
    rw [Row314ShieldCarryCriterion.shield_iff]
    constructor
    · rintro (h | ⟨s,t⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,s,t⟩
    · rintro (h | ⟨b,s,t⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(Row314FiniteShield.predecessor_eq t).symm ▸ s,
          (Row314FiniteShield.predecessor_eq t).symm ▸ t⟩
  · exact either (enlarge starts (by decide +kernel)) next

/-- A true Shield persists along its entire natural progression, even before the periodic cutoff. -/
theorem all_lifts (n k : ℕ) (hit : Shield n) : Shield (n+ownP*k) := cycle shield n k hit

/-- One negative evaluation on the eventual tail excludes the whole original residue. -/
theorem excluded (r t : ℕ) (large : ownCut≤r+ownP*t) (absent : ¬Shield (r+ownP*t)) :
    ∀ j : ℕ, ¬Shield (r+ownP*j) := by
  intro j h
  have later := all_lifts (r+ownP*j) t h
  have moved := (Row314ShieldPeriodOriginal.every_lift (r+ownP*t) j large).mpr
  apply absent
  apply moved
  change Shield ((r+ownP*t)+ownP*j)
  rw [show (r+ownP*t)+ownP*j=(r+ownP*j)+ownP*t by omega]
  exact later
#print axioms all_lifts
#print axioms excluded
end CollatzConjecture.Row314ShieldForwardOriginal
