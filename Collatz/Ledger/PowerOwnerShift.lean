import Collatz.Ledger.PowerOwnerTariff

/-!
# Which old comparisons can change when a terminal gets its ordinary price?

A link is taken between active comparisons, not between arbitrary route
nodes. Off the chosen marks it fixes the old input. Each shifted demand
has exactly one old source, and its new input was inactive at the old
prices. This is the set whose payment a repricing argument must supply.
-/
namespace CollatzConjecture.PowerOwnerShift
open PowerOwnerTariff (weight unit Affordable Covered Changed raised kept off distinct callback)
open Row314CommonRank (parent Guard Below)
open Row314ResidualBuyerRank (Source)
open Row314CriticalOriginal (old L lp original_distinct)
open Row314CriticalTransfer (Active Link Valid exists_link)
open PowerThreadPair (Marked)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 22000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

variable {X : ℕ → Prop} {b d h : ℕ}

theorem fixed (act : Active old b) (stay : ¬Changed X b) : Link (weight X) b old b := by
  obtain ⟨v,P,inv,low,bad⟩:=act
  have step : Below (weight X) P b := by
    intro c p u lt
    rw [kept stay] at lt
    exact low c p u ((PowerOwnerTariff.monotone X c).trans_lt lt)
  exact ⟨v,v,⟨P,inv,step,low,bad⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

theorem same_iff (a : Affordable X) (cov : Covered X) (e : Link (weight X) d old b) :
    d=b ↔ ¬Changed X b := by
  constructor
  · rintro rfl
    exact off cov e.active
  exact fun stay => e.flip.unique (fixed e.flip.active stay).flip (distinct a)

theorem old_inactive (cov : Covered X) (e : Link (weight X) d old b)
    (move : d≠b) : ¬Active old d := by
  intro act
  exact move ((fixed act (off cov e.active)).unique e original_distinct)

theorem strict (cov : Covered X) (e : Link (weight X) d old b)
    (q : Changed X b) : b < old d ∧ old d=weight X d ∧ weight X d < L*b := by
  have stay := off cov e.active
  have ne : d≠b := by rintro rfl;exact stay q
  have oldlt : old b < old d := by
    apply lt_of_le_of_ne e.flip.first_cost
    intro eq
    apply old_inactive cov e ne
    obtain ⟨P,inv,lower,higher,bad⟩:=e.separated
    exact ⟨e.first,P,inv,fun c p u lt => higher c p u (lt.trans_eq eq.symm),bad⟩
  have newlt : weight X d < weight X b := by
    apply lt_of_le_of_ne e.first_cost
    intro eq
    apply off cov _ q
    obtain ⟨P,inv,l,r,bad⟩:=e.separated
    have n : Below (weight X) P b := fun c p u lt => l c p u (lt.trans_eq eq.symm)
    exact ⟨e.second,P,inv,n,fun ok => bad ((e.agreement inv l r).mpr ok)⟩
  exact ⟨(unit q.2).symm.trans_lt oldlt,(kept stay).symm,newlt.trans_eq (raised q)⟩

def Shift (X : ℕ → Prop) (b d : ℕ) : Prop :=
  Changed X b ∧ ¬Changed X d ∧ ¬Active old d ∧
    ( (Marked d ∧ ¬X d ∧ weight X d=d ∧ b<d ∧ d<L*b) ∨
      (¬Marked d ∧ Shield d ∧ weight X d=L*d ∧ d<b ∧ b<L*d) )

theorem moved (a : Affordable X) (cov : Covered X) (e : Link (weight X) d old b)
    (ne : d≠b) : Shift X b d := by
  have stay := off cov e.active
  have q : Changed X b := of_not_not (fun no => ne ((same_iff a cov e).mpr no))
  obtain ⟨lt,eq,hi⟩:=strict cov e q
  rw [eq] at lt
  refine ⟨q,stay,old_inactive cov e ne,?_⟩
  by_cases m : Marked d
  · have v := eq.symm.trans (unit m)
    exact .inl ⟨m,fun c => stay ⟨c,m⟩,v,lt.trans_eq v,v.symm.trans_lt hi⟩
  obtain ⟨h,rfl,_,cb⟩:=callback a e.active
  have one := (Row314CostedPointed.only_height_one cb).1
  have sh : Shield (parent h) := by
    rcases (cb.resolve_right m).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    unfold parent at one
    omega
  have v := eq.symm.trans (Row314CriticalOriginal.at_shield one sh m)
  exact .inr ⟨m,sh,v,Nat.lt_of_mul_lt_mul_left (v.symm.trans_lt hi),lt.trans_eq v⟩

theorem active_iff (a : Affordable X) (cov : Covered X) (d : ℕ) :
    Active (weight X) d ↔ (Active old d ∧ ¬Changed X d) ∨
      ∃ b, Link (weight X) d old b ∧ Shift X b d := by
  constructor
  · intro act
    obtain ⟨b,e,_⟩:=exists_link act original_distinct
    by_cases eq : d=b
    · subst b
      exact .inl ⟨e.flip.active,off cov act⟩
    exact .inr ⟨b,e,moved a cov e eq⟩
  rintro (⟨act,stay⟩|⟨b,e,_⟩)
  · exact (fixed act stay).active
  exact e.active

theorem unique (a : Affordable X) :
    Source h ↔ ∃! d, Link (weight X) d old (parent h) := by
  constructor
  · intro src
    obtain ⟨d,l,u⟩:=exists_link (PowerDirectMatch.exact_source.mp src) (distinct a)
    exact ⟨d,l.flip,fun _ j => u _ j.flip⟩
  rintro ⟨d,l,_⟩
  exact PowerDirectMatch.exact_source.mpr l.flip.active

#print axioms fixed
#print axioms same_iff
#print axioms old_inactive
#print axioms strict
#print axioms moved
#print axioms active_iff
#print axioms unique
end CollatzConjecture.PowerOwnerShift
