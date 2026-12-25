import Collatz.Ledger.PowerRayTable
import Collatz.Ledger.PowerBidDisplacement
import Collatz.Community.Ledger.Row314OwnTwoLift

/-!
# Apply an affine transfer to an existing well-founded rank

The input can itself be the output of a previous transfer. Only actual
active callers trigger bids. Every comparison at the initial residue
is settled, and every new active position has the target residue and
an actual supporting call with a uniquely determined cheapest bidder.
-/
namespace CollatzConjecture.PowerRayPrice
open Row314CommonRank (parent Below Guard)
open Row314OwnTwoLift (OwnOne)
open Row314CriticalTransfer (Active Valid Inv Link Distinct)
open PowerBidDisplacement (Only Path Exchange)
open PowerRayTable (Sheet Allowed)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 56000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

abbrev M : ℕ := 2^128

structure Level where
  cost : ℕ → ℕ
  sep : Distinct cost
  shape : ∀ ⦃b⦄, Active cost b → OwnOne b ∧ b≤cost b

structure Plan where
  previous : Level
  sheet : Sheet
  apart : sheet.initial ≠ sheet.spec.target
  limit : sheet.spec.factor ≤ M
  places : 1152 ∣ sheet.spec.modulus
  row : sheet.spec.target%1152=658

def Offer (R : Plan) (v d : ℕ) :=
  Active R.previous.cost v ∧ R.sheet.Call v d ∧ OwnOne d ∧ d < M*v

def Bid (R : Plan) (d k : ℕ) :=
  k=M*R.previous.cost d ∨ ∃ v, Offer R v d ∧ k=M*R.previous.cost v-1

private theorem exists_bid (R : Plan) (d : ℕ) : ∃ k, Bid R d k :=
  ⟨_,.inl rfl⟩

noncomputable def key (R : Plan) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_bid R d)

noncomputable def weight (R : Plan) (d : ℕ) : ℕ :=
  key R d ^ 2 + min d (key R d)

variable {R : Plan} {b d v k : ℕ} {P : ℕ → Prop}

theorem chosen (R : Plan) (d : ℕ) : Bid R d (key R d) := by
  classical
  exact Nat.find_spec (exists_bid R d)

theorem best (p : Bid R d k) : key R d ≤ k := by
  classical
  exact Nat.find_min' (exists_bid R d) p

theorem ceiling (R : Plan) (d : ℕ) : key R d ≤ M*R.previous.cost d :=
  best (.inl rfl)

theorem strict (lt : key R b < key R d) : weight R b < weight R d := by
  have up:=min_le_right b (key R b)
  have lo:=Nat.pow_le_pow_left (show key R b+1 ≤ key R d from lt) 2
  rw [show (key R b+1)^2=(key R b)^2+2*key R b+1 by ring] at lo
  unfold weight
  omega

theorem to_key (le : weight R b ≤ weight R d) : key R b ≤ key R d :=
  le_of_not_gt (fun back => (strict back).not_ge le)

theorem same (blocked : ∀ v, ¬Offer R v b) : key R b = M*R.previous.cost b := by
  rcases chosen R b with e|⟨v,p,_⟩
  · exact e
  exact (blocked _ p).elim

theorem stay (a : Active (weight R) b) (eq : key R b=M*R.previous.cost b) :
    Link (weight R) b R.previous.cost b := by
  obtain ⟨p,P,inv,low,bad⟩:=a
  have prior : Below R.previous.cost P b := by
    intro c pos one lt
    apply low c pos one
    apply strict
    rw [eq]
    exact (ceiling R c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  exact ⟨p,p,⟨P,inv,low,prior,bad⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

theorem inherits (blocked : ∀ v, ¬Offer R v b) (a : Active (weight R) b) :
    Active R.previous.cost b := (stay a (same blocked)).flip.active

theorem address (a : Active (weight R) d) : OwnOne d ∧ d≤key R d := by
  rcases chosen R d with e|⟨v,p,f⟩
  · have act:=(stay a e).flip.active
    rw [e]
    exact ⟨(R.previous.shape act).1,(R.previous.shape act).2.trans
      (Nat.le_mul_of_pos_left _ (by decide))⟩
  have lt:=p.2.2.2.trans_le (Nat.mul_le_mul_left M (R.previous.shape p.1).2)
  exact ⟨p.2.2.1,by omega⟩

theorem distinct (R : Plan) : Distinct (weight R) := by
  intro b d a p e
  have k:=le_antisymm (to_key e.le) (to_key e.ge)
  unfold weight at e
  rw [min_eq_left (address a).2,min_eq_left (address p).2,k] at e
  exact Nat.add_left_cancel e

theorem cheaper (blocked : ∀ x, ¬Offer R x v) (p : Offer R v d) :
    weight R d < weight R v := by
  apply strict
  rw [same blocked]
  have k : key R d ≤ M*R.previous.cost v-1 := best (.inr ⟨v,p,rfl⟩)
  have pos : 0<M*R.previous.cost v := Nat.mul_pos (by decide) (p.1.1.1.trans_le (R.previous.shape p.1).2)
  omega

theorem settle (blocked : ∀ x, ¬Offer R x v)
    (solve : Active R.previous.cost v → ∀ P, Row314CriticalTransfer.Inv P → (∀ d, Offer R v d → Q P d) → Q P v) :
    ¬Active (weight R) v := by
  intro a
  have pre:=inherits blocked a
  obtain ⟨_,P,inv,low,bad⟩:=a
  apply bad (solve pre P inv ?_)
  intro d o
  have one:=o.2.2.1.1
  exact low d (by omega) (by omega) (cheaper blocked o)

theorem shape (a : Active (weight R) d) : OwnOne d ∧ d≤weight R d := by
  obtain ⟨r,lt⟩:=address a
  unfold weight
  rw [min_eq_left lt]
  exact ⟨r,Nat.le_add_left _ _⟩

noncomputable def nextLevel (R : Plan) : Level :=
  ⟨weight R,distinct R,fun _ a => shape a⟩

theorem own (p : Allowed R.sheet.spec v d) : OwnOne d := by
  have row : d%1152=658 := by rw [←Nat.mod_mod_of_dvd d R.places,p.1,R.row]
  exact ⟨by omega,p.2.2.1⟩

theorem start (a : Active R.previous.cost v) (call : R.sheet.Call v d) : Offer R v d := by
  have p:=R.sheet.at_call call
  exact ⟨a,call,own (R:=R) p,p.2.1.trans_le (Nat.mul_le_mul_right _ R.limit)⟩

theorem eliminate (row : v%R.sheet.spec.modulus=R.sheet.initial) :
    ¬Active (weight R) v := by
  apply settle
  · intro y offer
    exact R.apart (row.symm.trans (R.sheet.at_call offer.2.1).1)
  intro a P inv all
  exact R.sheet.whole row inv (fun _ call => all _ (start a call))

theorem paid (row : v%R.sheet.spec.modulus=R.sheet.initial)
    (valid : Valid v) (inv : Inv P) (low : Below (weight R) P v) : Q P v := by
  by_contra bad
  exact eliminate (R:=R) row ⟨valid,P,inv,low,bad⟩

theorem inherit_or_called (a : Active (weight R) d) :
    Active R.previous.cost d ∨ ∃ v, Offer R v d ∧ Allowed R.sheet.spec v d := by
  rcases chosen R d with eq|⟨v,o,_⟩
  · exact .inl (stay a eq).flip.active
  exact .inr ⟨v,o,R.sheet.at_call o.2.1⟩

theorem restrict (R : Plan)
    (old : ∀ v, Active R.previous.cost v →
      v%R.sheet.spec.modulus=R.sheet.initial ∨ v%R.sheet.spec.modulus=R.sheet.spec.target)
    (a : Active (weight R) d) : d%R.sheet.spec.modulus=R.sheet.spec.target := by
  rcases inherit_or_called a with last|⟨v,o,p⟩
  · exact (old d last).resolve_left (fun z => eliminate z a)
  exact p.1

variable {u : ℕ}

def Sponsor (R : Plan) (d v : ℕ) :=
  Offer R v d ∧ key R d=M*R.previous.cost v-1 ∧ ∀ u, Offer R u d → R.previous.cost v≤R.previous.cost u

theorem unique (s : Sponsor R d v) (t : Sponsor R d u) : v=u :=
  R.previous.sep s.1.1 t.1.1 (le_antisymm (s.2.2 _ t.1) (t.2.2 _ s.1))

theorem sponsor (offer : Offer R v d) (eq : key R d=M*R.previous.cost v-1) :
    Sponsor R d v := by
  refine ⟨offer,eq,?_⟩
  intro u other
  have low : key R d≤M*R.previous.cost u-1 := best (.inr ⟨u,other,rfl⟩)
  unfold M at eq low
  omega

def Receipt (R : Plan) (b d : ℕ) :=
  R.previous.cost b<R.previous.cost d ∧ weight R d < weight R b ∧
    ∃! v, Sponsor R d v ∧ (v=b ∨ R.previous.cost v < R.previous.cost b)

theorem receipt (p : Path R.previous.cost (weight R) b d) : Receipt R b d := by
  have high:=p.rise R.previous.sep
  have low:=p.fall (distinct R)
  have lim:=(to_key low.le).trans (ceiling R b)
  refine ⟨high,low,?_⟩
  rcases chosen R d with eq|⟨v,o,eq⟩
  · exact ((Nat.mul_lt_mul_of_pos_left high (show 0<M by decide)).not_ge (eq.ge.trans lim)).elim
  have s:=sponsor o eq
  refine ⟨v,⟨s,?_⟩,fun u h => unique h.1 s⟩
  have small : R.previous.cost v≤R.previous.cost b := by unfold M at eq lim;omega
  exact small.eq_or_lt.imp_left (R.previous.sep o.1 p.endpoints.1)

theorem link (l : Link (weight R) d R.previous.cost b) :
    d=b ∨ Receipt R b d := by
  by_cases eq : d=b
  · exact .inl eq
  exact .inr (receipt (.last ⟨l.flip,Ne.symm eq⟩))

def Move (R : Plan) (b d : ℕ) :=
  Exchange R.previous.cost (weight R) b d ∧ Receipt R b d

theorem removed : Only R.previous.cost (weight R) b ↔ ∃! d, Move R b d := by
  rw [PowerBidDisplacement.forward R.previous.sep (distinct R)]
  constructor
  · rintro ⟨d,p,q⟩
    exact ⟨d,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨d,p,q⟩
  exact ⟨d,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

theorem gained : Only (weight R) R.previous.cost d ↔ ∃! b, Move R b d := by
  rw [PowerBidDisplacement.backward R.previous.sep (distinct R)]
  constructor
  · rintro ⟨b,p,q⟩
    exact ⟨b,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨b,p,q⟩
  exact ⟨b,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

theorem first (r : Receipt R b d) (min : ∀ v z, Offer R v z → R.previous.cost b≤R.previous.cost v) :
    Sponsor R d b := by
  obtain ⟨v,⟨p,e|lt⟩,_⟩:=r.2.2
  · exact e ▸ p
  exact (lt.not_ge (min v d p.1)).elim

theorem earlier (r : Receipt R b d) (off : ¬R.sheet.Call b d) :
    ∃ v, Sponsor R d v ∧ R.previous.cost v<R.previous.cost b := by
  obtain ⟨v,⟨p,e|lt⟩,_⟩:=r.2.2
  · exact (off (e ▸ p.1.2.1)).elim
  exact ⟨v,p,lt⟩

theorem matched (a : Active (weight R) d) :
    ∃! b, Link (weight R) d R.previous.cost b ∧ (d=b ∨ Receipt R b d) := by
  obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link a R.previous.sep
  exact ⟨b,⟨l,link l⟩,fun y t => u y t.1⟩

theorem loss (old : Active R.previous.cost v)
    (row : v%R.sheet.spec.modulus=R.sheet.initial) :
    ∃! d, Move R v d := removed.mp ⟨old,eliminate row⟩

#print axioms chosen
#print axioms best
#print axioms ceiling
#print axioms strict
#print axioms to_key
#print axioms same
#print axioms stay
#print axioms inherits
#print axioms address
#print axioms distinct
#print axioms cheaper
#print axioms settle
#print axioms shape
#print axioms own
#print axioms start
#print axioms eliminate
#print axioms paid
#print axioms inherit_or_called
#print axioms restrict
#print axioms unique
#print axioms sponsor
#print axioms receipt
#print axioms link
#print axioms removed
#print axioms gained
#print axioms first
#print axioms earlier
#print axioms matched
#print axioms loss
end CollatzConjecture.PowerRayPrice
