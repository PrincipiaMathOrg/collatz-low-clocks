import Collatz.Ledger.PowerBidFrontier

/-!
# Direct bids triggered by an actual released comparison

Every bid comes from a comparison active at the previous price. Its
amount is determined by that very comparison. In particular, bids on
the calls of a unit-price buyer are allowed, even at larger physical
addresses. Scaling leaves room to break ties by the address.
-/
namespace CollatzConjecture.PowerDirectBid
open Row314CommonRank (parent Below Guard)
open Row314OwnTwoLift (OwnOne)
open Row314CriticalTransfer (Active Valid Inv Link Distinct)
open Row314CriticalOriginal (L lp)
open PowerOwnerRelease (price)
open PowerBidDisplacement (Only Path Exchange)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

abbrev M : ℕ := 2^72
def Offer (R : ℕ → ℕ → Prop) (v d : ℕ) :=
  Active price v ∧ R v d ∧ OwnOne d ∧ d < M*v

def Bid (R : ℕ → ℕ → Prop) (d k : ℕ) :=
  k=M*price d ∨ ∃ v, Offer R v d ∧ k=M*price v-1

private theorem exists_bid (R : ℕ → ℕ → Prop) (d : ℕ) : ∃ k, Bid R d k :=
  ⟨_,.inl rfl⟩

noncomputable def key (R : ℕ → ℕ → Prop) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_bid R d)

noncomputable def weight (R : ℕ → ℕ → Prop) (d : ℕ) : ℕ :=
  key R d ^ 2 + min d (key R d)

variable {R : ℕ → ℕ → Prop} {b d v k : ℕ} {P : ℕ → Prop}

theorem chosen (R : ℕ → ℕ → Prop) (d : ℕ) : Bid R d (key R d) := by
  classical
  exact Nat.find_spec (exists_bid R d)

theorem best (p : Bid R d k) : key R d ≤ k := by
  classical
  exact Nat.find_min' (exists_bid R d) p

theorem ceiling (R : ℕ → ℕ → Prop) (d : ℕ) : key R d ≤ M*price d :=
  best (.inl rfl)

theorem strict (lt : key R b < key R d) : weight R b < weight R d := by
  have up:=min_le_right b (key R b)
  have lo:=Nat.pow_le_pow_left (show key R b+1 ≤ key R d from lt) 2
  rw [show (key R b+1)^2=(key R b)^2+2*key R b+1 by ring] at lo
  unfold weight
  omega

theorem to_key (le : weight R b ≤ weight R d) : key R b ≤ key R d :=
  le_of_not_gt (fun back => (strict back).not_ge le)

theorem band (a : Active price b) : b ≤ price b ∧ price b ≤ L*b := by
  have h:=Nat.le_mul_of_pos_left b lp
  obtain ⟨_,e|e⟩:=PowerOwnerTariff.class_price PowerOwnerRelease.affordable a
  · change price b=b at e
    exact ⟨e.ge,e.trans_le h⟩
  change price b=L*b at e
  exact ⟨h.trans_eq e.symm,e.le⟩

theorem same (blocked : ∀ v, ¬Offer R v b) : key R b = M*price b := by
  rcases chosen R b with e|⟨v,p,_⟩
  · exact e
  exact (blocked _ p).elim

theorem stay (a : Active (weight R) b) (eq : key R b=M*price b) :
    Link (weight R) b price b := by
  obtain ⟨p,P,inv,low,bad⟩:=a
  have prior : Below price P b := by
    intro c pos one lt
    apply low c pos one
    apply strict
    rw [eq]
    exact (ceiling R c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  exact ⟨p,p,⟨P,inv,low,prior,bad⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

theorem inherits (blocked : ∀ v, ¬Offer R v b) (a : Active (weight R) b) :
    Active price b := (stay a (same blocked)).flip.active

theorem address (a : Active (weight R) d) : d%576=82 ∧ d≤key R d := by
  rcases chosen R d with e|⟨v,p,f⟩
  · have act:=(stay a e).flip.active
    have hx:=(PowerOwnerTariff.class_price PowerOwnerRelease.affordable act).1
    rw [e]
    exact ⟨hx,(band act).1.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  have lt:=p.2.2.2.trans_le (Nat.mul_le_mul_left M (band p.1).1)
  exact ⟨p.2.2.1.1,by omega⟩

theorem distinct (R : ℕ → ℕ → Prop) : Distinct (weight R) := by
  intro b d a p e
  have k:=le_antisymm (to_key e.le) (to_key e.ge)
  unfold weight at e
  rw [min_eq_left (address a).2,min_eq_left (address p).2,k] at e
  exact Nat.add_left_cancel e

theorem guarded (a : Active (weight R) d) : ∃ h, d=parent h ∧ Guard h := by
  rcases chosen R d with e|⟨v,p,_⟩
  · obtain ⟨h,g,gd,_⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable
      (stay a e).flip.active
    exact ⟨h,g,gd⟩
  exact ownOne_admissible d p.2.2.1

theorem cheaper (blocked : ∀ x, ¬Offer R x v) (p : Offer R v d) :
    weight R d < weight R v := by
  apply strict
  rw [same blocked]
  have k : key R d ≤ M*price v-1 := best (.inr ⟨v,p,rfl⟩)
  have pos : 0<M*price v := Nat.mul_pos (by decide) (p.1.1.1.trans_le (band p.1).1)
  omega

theorem settle (blocked : ∀ x, ¬Offer R x v)
    (solve : Active price v → ∀ P, Row314CriticalTransfer.Inv P → (∀ d, Offer R v d → Q P d) → Q P v) :
    ¬Active (weight R) v := by
  intro a
  have pre:=inherits blocked a
  obtain ⟨_,P,inv,low,bad⟩:=a
  apply bad (solve pre P inv ?_)
  intro d o
  have one:=o.2.2.1.1
  exact low d (by omega) (by omega) (cheaper blocked o)

#print axioms chosen
#print axioms best
#print axioms ceiling
#print axioms strict
#print axioms to_key
#print axioms band
#print axioms same
#print axioms stay
#print axioms inherits
#print axioms address
#print axioms distinct
#print axioms guarded
#print axioms cheaper
#print axioms settle
end CollatzConjecture.PowerDirectBid
