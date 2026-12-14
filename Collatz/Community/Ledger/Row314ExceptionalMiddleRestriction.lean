import Collatz.Community.Ledger.Row314ExceptionalMiddleOwner
import Collatz.Community.Ledger.Row314ExceptionalSelectedFoot

/-! An exact description of the exceptional footprint in the H1 menu.
Both the index and the initiating physical caller are determined. In the
converse direction the selector and terminal are realized and the
original rank pays the owner, excluding Residual. -/
namespace CollatzConjecture.Row314ExceptionalMiddleRestriction
open Row314CommonRank (parent Paid)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314ExceptionalMiddleOwner (phase sole unique_gate owner stock paid)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def rare : Ray := (7037861819407215174034,7083549724304467820544)
def image : Ray := (5927663903122,5015306502144)

def test (r : Ray) : Bool := disjoint r.1 r.2 image || decide (r = rare)

def Occurs (r : Ray) (w h : ℕ) : Prop :=
  Keep (parent h) ∧ In phase (parent h) ∧ r.1 + r.2*w = 8 * parent h + 2

private theorem transfer {b : ℕ} (inc : In sole b) : In image (8*b+2) := by
  change b % 626913312768 = 740957987890 % 626913312768 at inc
  change (8*b+2) % 5015306502144 = 5927663903122 % 5015306502144
  omega

theorem exact_owner {r : Ray} (valid : test r = true) (w h : ℕ) :
    Occurs r w h ↔ r = rare ∧ ∃ t : ℕ, w = 804104 + 1594323*t ∧ h = owner t := by
  constructor
  · rintro ⟨held,idx,contact⟩
    have inside : In image (r.1 + r.2*w) := by
      rw [contact]
      exact transfer (unique_gate idx held)
    have which : r = rare := by
      rcases Bool.or_eq_true_iff.mp valid with miss|hit
      · exact (disjoint_sound miss w inside).elim
      · exact of_decide_eq_true hit
    subst r
    have ok : pull rare.1 rare.2 image [(804104,1594323)] = true := by decide +kernel
    obtain ⟨p,mem,res⟩ := pull_sound ok inside
    simp only [List.mem_singleton] at mem
    subst p
    have modW : w % 1594323 = 804104 := res
    have val : w = 804104 + 1594323*(w/1594323) := by omega
    refine ⟨rfl,w/1594323,val,?_⟩
    have real : rare.1 + rare.2*w = 8 * parent (owner (w/1594323)) + 2 := by
      have eq := Row314ExceptionalSelectedFoot.physical (w/1594323)
      change rare.1 + rare.2*(804104+1594323*(w/1594323)) =
        8 * parent (owner (w/1594323)) + 2 at eq
      rw [← val] at eq
      exact eq
    unfold parent at real contact
    omega
  · rintro ⟨rfl,t,rfl,rfl⟩
    refine ⟨Row314ExceptionalSelectedFoot.kept t,?_,Row314ExceptionalSelectedFoot.physical t⟩
    change parent (owner t) % 56623104 = 9282610 % 56623104
    unfold parent owner
    omega

theorem selected_and_paid {r : Ray} {w h : ℕ} (valid : test r = true) (hit : Occurs r w h) :
    Row314CostedPointed.terminal h (r.1 + r.2*w) ∧ Paid stock h ∧ ¬ Row314BatchPointed.Residual h := by
  obtain ⟨rfl,t,rfl,rfl⟩ := (exact_owner valid w h).mp hit
  exact ⟨Row314ExceptionalSelectedFoot.terminal t, paid t, Row314ExceptionalMiddleOwner.no_residual t⟩

#print axioms exact_owner
#print axioms selected_and_paid
end CollatzConjecture.Row314ExceptionalMiddleRestriction
