import Collatz.Community.Ledger.Row314ShieldCarryBooks
import Collatz.Community.Ledger.Row314ShieldUsedBooks
import Collatz.Community.Ledger.Row314ShieldNamedInputs
import Collatz.Community.Ledger.Row314ShieldGateSlopes
import Collatz.Community.Ledger.Row314ShieldCarryCriterion
import Collatz.Community.Ledger.Row314TransitionDecision

namespace CollatzConjecture.Row314ShieldOriginalLookup
open Row314ShieldTrees
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314ShieldNamedInputs (direct six direct_iff six_iff)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314FiniteShield (predecessor)

def used (n : ℕ) : Bool :=
  any (fun rs => rs.any (fun r => onRay n r.gate.form)) Row314ShieldUsedBooks.charts

theorem used_iff (n : ℕ) : used n=true ↔ ∃ rs, Row314TwoFamilyIndependentOne.Used rs ∧
    ∃ r∈rs,∃ t,n=value r.gate.form t := by
  simp only [used,select,List.any_eq_true,onRay_iff]
  constructor
  · rintro ⟨rs,h,rest⟩
    exact ⟨rs,read Row314ShieldUsedBooks.sound h,rest⟩
  · rintro ⟨rs,h,rest⟩
    exact ⟨rs,Row314ShieldUsedBooks.listed h,rest⟩

def incoming (test : ℕ → Bool) (n : ℕ) : Bool :=
  any (fun q => q.2.any (fun g =>
    onRay n g.form && test (value q.1 (index n g.form)))) Row314ShieldCarryBooks.charts

theorem incoming_iff (test : ℕ → Bool) (n : ℕ) : incoming test n=true ↔
    ∃ b,test b=true ∧ Row314CarrySix.Edge b n := by
  simp only [incoming,select,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨f,gs⟩,inside,g,member,ray,cheap⟩
    have h : Row314CarrySix.Book f gs := Row314ShieldTrees.read (P:=fun q : Form × List Gate => Row314CarrySix.Book q.1 q.2) (a:=(f,gs)) Row314ShieldCarryBooks.sound inside
    exact ⟨_,cheap,f,gs,h,g,member,index n g.form,rfl,of_decide_eq_true ray⟩
  · rintro ⟨_,cheap,f,gs,book,g,member,t,rfl,rfl⟩
    refine ⟨⟨f,gs⟩,Row314ShieldCarryBooks.listed book,g,member,(onRay_iff _ _).mpr ⟨t,rfl⟩,?_⟩
    simpa only [recover _ _ (Row314ShieldGateSlopes.positive book member)] using cheap

def cheapSix (n : ℕ) : Bool :=
  (decide (n%4608=946) && (used n || incoming (fun _ => true) n)) || six n

theorem cheapSix_iff (n : ℕ) : cheapSix n=true ↔ CheapSix n := by
  simp only [cheapSix,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,used_iff,incoming_iff,
    true_and,six_iff,CheapSix,Row314TwoFamilyIndependentOne.SixDonor]
  constructor
  · rintro (⟨p,a|a⟩ | img)
    · exact Or.inl ⟨p,a⟩
    · exact Or.inr (Or.inl ⟨p,a⟩)
    · exact Or.inr (Or.inr img)
  · rintro (⟨p,a⟩ | ⟨p,a⟩ | img)
    · exact Or.inl ⟨p,Or.inl a⟩
    · exact Or.inl ⟨p,Or.inr a⟩
    · exact Or.inr img

def starts (n : ℕ) : Bool := decide (n%576=82) && (direct n || incoming cheapSix n)

theorem starts_iff (n : ℕ) : starts n=true ↔ Row314ShieldCarryCriterion.seed CheapSix n := by
  simp [starts,Bool.and_eq_true,Bool.or_eq_true,direct_iff,incoming_iff,cheapSix_iff,Row314ShieldCarryCriterion.seed]

def check (n : ℕ) : Bool := starts n ||
  (Row314TransitionDecision.check (predecessor n) n && starts (predecessor n))

theorem check_iff (n : ℕ) : check n=true ↔ Row314TwoFamilyIndependentFootprints.Shield n := by
  change check n=true ↔ Row314CarrySixShield.Shield CheapSix n
  rw [Row314ShieldCarryCriterion.shield_iff]
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,starts_iff,Row314TransitionDecision.check_iff,and_comm]

#print axioms used_iff
#print axioms incoming_iff
#print axioms cheapSix_iff
#print axioms check_iff
end CollatzConjecture.Row314ShieldOriginalLookup
