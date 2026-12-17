import Collatz.Ledger.PowerDepth12Cut

/-!
# Discount selected height-five comparisons and only their actual calls

The key at an ordinary point is capped by the released price. A chosen
height-five point x can be used at K*x. When that cap actually lowers
the price, the only further bids are at its own terminal inputs and
those bids are K*x-1. We break ties without disturbing any strict bid.
-/
namespace CollatzConjecture.PowerOwnerBids
open Row314CommonRank (parent Below Guard)
open Row314CostedPointed (cap K terminal)
open Row314OwnTwoLift (OwnOne)
open Row314CriticalTransfer (Active Inv Valid Link Distinct)
open PowerOwnerRelease (price)
open PowerThreadPair (Marked)
open PowerOwnerTariff (Changed)
open ThreeLowPairRank (Q)
open private five from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxHeartbeats 48000000
set_option maxRecDepth 62000
set_option exponentiation.threshold 8192

variable {U : ℕ → Prop} {h b c d x v : ℕ} {P : ℕ → Prop}

def Selected (U : ℕ → Prop) (h : ℕ) :=
  U (parent h) ∧ h%8=7 ∧ K*parent h<price (parent h)

def Request (U : ℕ → Prop) (h d : ℕ) :=
  Selected U h ∧ terminal h d ∧ OwnOne d ∧ d≤cap*parent h

def Bid (U : ℕ → Prop) (b v : ℕ) :=
  v=price b ∨ (∃ h, b=parent h ∧ Selected U h ∧ v=K*b) ∨
    (∃ h, Request U h b ∧ v=K*parent h-1)

private theorem exists_bid (U : ℕ → Prop) (b : ℕ) : ∃ v, Bid U b v :=
  ⟨price b,.inl rfl⟩

noncomputable def key (U : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_bid U b)

noncomputable def weight (U : ℕ → Prop) (b : ℕ) : ℕ :=
  (key U b)^2 + min b (key U b)

theorem chosen (U : ℕ → Prop) (b : ℕ) : Bid U b (key U b) := by
  classical
  exact Nat.find_spec (exists_bid U b)

theorem best (p : Bid U b v) : key U b ≤ v := by
  classical
  exact Nat.find_min' (exists_bid U b) p

theorem ceiling (U : ℕ → Prop) (b : ℕ) : key U b ≤ price b := best (.inl rfl)

theorem strict (small : key U b<key U d) : weight U b < weight U d := by
  have upper := min_le_right b (key U b)
  have lower := Nat.pow_le_pow_left (show key U b+1 ≤ key U d from small) 2
  rw [show (key U b+1)^2=(key U b)^2+2*key U b+1 by ring] at lower
  unfold weight
  omega

theorem to_key (le : weight U b ≤ weight U d) : key U b ≤ key U d :=
  le_of_not_gt (fun back => (strict back).not_ge le)

theorem limit (req : Request U h d) : d<K*parent h := by
  have positive : 0<parent h := by unfold parent;omega
  rw [K,Nat.succ_mul]
  exact req.2.2.2.trans_lt (Nat.lt_add_of_pos_right positive)

theorem selection (sel : Selected U h) : key U (parent h)=K*parent h := by
  apply le_antisymm (best (.inr (.inl ⟨h,rfl,sel,rfl⟩)))
  rcases chosen U (parent h) with stay|⟨i,eq,_,same⟩|⟨i,r,_⟩
  · exact sel.2.2.le.trans stay.ge
  · exact same.ge
  have one:=r.2.2.1.1
  have five:=sel.2.1
  unfold parent at one
  omega

theorem offer (allowed : U x) (five : x%2304=2098) : key U x≤K*x := by
  obtain ⟨h,rfl,f⟩ : ∃ h, x=parent h ∧ h%8=7 := by
    refine ⟨x/288,?_⟩
    unfold parent
    omega
  by_cases large : K*parent h < price (parent h)
  · exact (selection (U:=U) ⟨allowed,f,large⟩).le
  exact (ceiling _ _).trans (le_of_not_gt large)

theorem cheaper (r : Request U h d) : weight U d < weight U (parent h) := by
  apply strict
  rw [selection r.1]
  have cap := best (U:=U) (b:=d) (v:=K*parent h-1) (.inr (.inr ⟨h,r,rfl⟩))
  have pos := limit r
  omega

theorem owner (sel : Selected U h) (inv : Inv P) :
    Below (weight U) P (parent h) → Q P (parent h) := by
  intro low
  apply five inv sel.2.1
  intro d edge own size
  have row:=own.1
  exact low d (by omega) (by omega) (cheaper ⟨sel,edge,own,size⟩)

theorem not_owner (sel : Selected U h) : ¬Active (weight U) (parent h) := by
  rintro ⟨_,P,inv,low,bad⟩
  exact bad (owner sel inv low)

theorem stay (act : Active (weight U) d) (eq : key U d=price d) :
    Link (weight U) d price d := by
  obtain ⟨v,P,inv,low,bad⟩:=act
  have prior : Below price P d := by
    intro b pos one lt
    apply low b pos one
    exact strict ((ceiling U b).trans_lt (lt.trans_eq eq.symm))
  exact ⟨v,v,⟨P,inv,low,prior,bad⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

def Cut (U : ℕ → Prop) (d : ℕ) :=
  ∃ h, Request U h d ∧ key U d=K*parent h-1 ∧ key U d<price d

theorem cases_at (act : Active (weight U) d) :
    (key U d=price d ∧ Link (weight U) d price d) ∨ Cut U d := by
  by_cases eq : key U d=price d
  · exact .inl ⟨eq,stay act eq⟩
  rcases chosen U d with normal|⟨h,rfl,sel,_⟩|⟨h,req,bid⟩
  · exact (eq normal).elim
  · exact (not_owner sel act).elim
  exact .inr ⟨h,req,bid,lt_of_le_of_ne (ceiling _ _) eq⟩

theorem address (act : Active (weight U) d) :
    d%576=82 ∧ d≤key U d := by
  rcases cases_at act with ⟨eq,l⟩|⟨h,r,v,_⟩
  · obtain ⟨row,same|high⟩:=PowerOwnerTariff.class_price PowerOwnerRelease.affordable l.flip.active
    · change price d=d at same
      exact ⟨row,by rw [eq,same]⟩
    change price d=Row314CriticalOriginal.L*d at high
    rw [eq,high]
    exact ⟨row,Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp⟩
  have lt:=limit r
  exact ⟨r.2.2.1.1,by omega⟩

theorem distinct (U : ℕ → Prop) : Distinct (weight U) := by
  intro c d a b eq
  have keys := le_antisymm (to_key eq.le) (to_key eq.ge)
  unfold weight at eq
  rw [min_eq_left (address a).2,min_eq_left (address b).2,keys] at eq
  exact Nat.add_left_cancel eq

theorem guarded (act : Active (weight U) d) :
    ∃ h, d=parent h ∧ Guard h := by
  rcases cases_at act with ⟨_,link⟩|⟨h,r,_⟩
  · obtain ⟨h,e,g,_⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable link.flip.active
    exact ⟨h,e,g⟩
  exact ownOne_admissible d r.2.2.1

#print axioms chosen
#print axioms best
#print axioms ceiling
#print axioms strict
#print axioms to_key
#print axioms limit
#print axioms selection
#print axioms offer
#print axioms cheaper
#print axioms owner
#print axioms not_owner
#print axioms stay
#print axioms cases_at
#print axioms address
#print axioms distinct
#print axioms guarded
end CollatzConjecture.PowerOwnerBids
