import Collatz.Community.Ledger.Row314ShieldPeriodComposition
import Collatz.Community.Ledger.Row314CriticalOriginal
namespace CollatzConjecture.Row314ShieldPeriodOriginal
open ThreeHeightSixGateCertificates (Form value)
open Row314ShieldTrees (Tree mem select onRay_iff)
open Row314ShieldPeriodRules
open Row314ShieldPeriodData
open Row314ShieldPeriodComposition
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

theorem direct : PeriodicAbove Row314RepriceLower.DirectImages ownCut seedP := by
  have bound : Row314ShieldTrees.any (fun f => decide (¬Fits ownCut seedP f)) directTable=false := by decide +kernel
  apply convert (B:=fun n=>∃ f,mem f directTable ∧ ∃t,n=value f t)
  · intro n
    rw [←Row314ShieldNamedInputs.direct_iff]
    simp only [Row314ShieldNamedInputs.direct,select,onRay_iff]
  · exact some_at (fun g h=>reaches g (valid_named bound h))

theorem images : PeriodicAbove Row314TwoFamilyLower.SixImages sixCut sixP := by
  have bound : Row314ShieldTrees.any (fun f => decide (¬Fits sixCut sixP f)) sixTable=false := by decide +kernel
  apply convert (B:=fun n=> n%4608=946 ∧ ∃ f,mem f sixTable ∧ ∃t,n=value f t)
  · intro n
    rw [←Row314ShieldNamedInputs.six_iff]
    simp only [Row314ShieldNamedInputs.six,Bool.and_eq_true,decide_eq_true_eq,select,onRay_iff]
  · exact both (phase (by decide +kernel)) (some_at (fun g h=>reaches g (valid_named bound h)))

theorem cheap : PeriodicAbove CheapSix sixCut sixP := by
  have u : PeriodicAbove Row314TwoFamilyIndependentOne.SixDonor sixCut sixP := by
    apply both (phase (by decide +kernel))
    exact convert (fun n => (Row314ShieldOriginalLookup.used_iff n).symm) used
  exact either u (either (both (phase (by decide +kernel)) bare) images)

theorem starts : PeriodicAbove (Row314ShieldCarryCriterion.seed CheapSix) ownCut seedP :=
  both (phase (by decide +kernel)) (either direct (incoming CheapSix cheap))

def via (n : ℕ) := ∃ b, Row314ShieldCarryCriterion.seed CheapSix b ∧ Transition b n

private theorem via_repr (n : ℕ) : via n ↔ ∃f,∃rs,Row314ConditionalInterior.Registered f rs ∧
    ∃r∈rs, n%576=82 ∧ Image (Row314ShieldCarryCriterion.seed CheapSix) f r.gate.form n := by
  constructor
  · rintro ⟨b,src,one,f,rs,reg,r,inside,t,rfl,rfl⟩
    exact ⟨f,rs,reg,r,inside,one,t,rfl,src⟩
  · rintro ⟨f,rs,reg,r,inside,one,t,rfl,src⟩
    exact ⟨_,src,one,f,rs,reg,r,inside,t,rfl,rfl⟩

theorem next : PeriodicAbove via ownCut ownP := by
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
    exact fun n _ => ⟨fun h=>(empty n h).elim,fun h=>(empty _ h).elim⟩
  · exact both (phase (by decide +kernel)) (image_of_valid starts _ _ valid)

theorem shield : PeriodicAbove Shield ownCut ownP := by
  apply convert (B:=fun n=>Row314ShieldCarryCriterion.seed CheapSix n ∨ via n)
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
  · exact either (enlarge starts (by rfl) (by decide +kernel)) next

theorem every_lift (n k : ℕ) (large : 72327838184402969769120658 ≤ n) :
    Shield n ↔ Shield (n + (2^64*3^36)*k) := iterate shield n k large

#print axioms cheap
#print axioms starts
#print axioms shield
#print axioms every_lift
end CollatzConjecture.Row314ShieldPeriodOriginal
