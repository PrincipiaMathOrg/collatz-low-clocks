import Collatz.Ledger.PowerDirectBid

/-!
# True changes at the direct price

Each new position bears the cheapest actual bid for that position.
Its sponsor was active before the change and is no more expensive
than the old address it displaced. The minimum sponsor therefore
sponsors its own displacement.
-/
namespace CollatzConjecture.PowerDirectCharge
open PowerDirectBid (M key weight Offer chosen ceiling to_key best distinct)
open PowerBidDisplacement (Only Path Exchange)
open PowerOwnerRelease (price)
open Row314CriticalTransfer (Active Link)
set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

variable {R : ℕ → ℕ → Prop} {b d v u : ℕ}

def Sponsor (R : ℕ → ℕ → Prop) (d v : ℕ) :=
  Offer R v d ∧ key R d=M*price v-1 ∧ ∀ u, Offer R u d → price v≤price u

theorem unique (s : Sponsor R d v) (t : Sponsor R d u) : v=u :=
  PowerOwnerRelease.distinct s.1.1 t.1.1 (le_antisymm (s.2.2 _ t.1) (t.2.2 _ s.1))

theorem sponsor (offer : Offer R v d) (eq : key R d=M*price v-1) :
    Sponsor R d v := by
  refine ⟨offer,eq,?_⟩
  intro u other
  have low : key R d≤M*price u-1 := best (.inr ⟨u,other,rfl⟩)
  unfold M at eq low
  omega

def Receipt (R : ℕ → ℕ → Prop) (b d : ℕ) :=
  price b<price d ∧ weight R d < weight R b ∧
    ∃! v, Sponsor R d v ∧ (v=b ∨ price v < price b)

theorem receipt (p : Path price (weight R) b d) : Receipt R b d := by
  have high:=p.rise PowerOwnerRelease.distinct
  have low:=p.fall (distinct R)
  have lim:=(to_key low.le).trans (ceiling R b)
  refine ⟨high,low,?_⟩
  rcases chosen R d with eq|⟨v,o,eq⟩
  · exact ((Nat.mul_lt_mul_of_pos_left high (show 0<M by decide)).not_ge (eq.ge.trans lim)).elim
  have s:=sponsor o eq
  refine ⟨v,⟨s,?_⟩,fun u h => unique h.1 s⟩
  have small : price v≤price b := by unfold M at eq lim;omega
  exact small.eq_or_lt.imp_left (PowerOwnerRelease.distinct o.1 p.endpoints.1)

theorem link (l : Link (weight R) d price b) :
    d=b ∨ Receipt R b d := by
  by_cases eq : d=b
  · exact .inl eq
  exact .inr (receipt (.last ⟨l.flip,Ne.symm eq⟩))

def Move (R : ℕ → ℕ → Prop) (b d : ℕ) :=
  Exchange price (weight R) b d ∧ Receipt R b d

theorem removed : Only price (weight R) b ↔ ∃! d, Move R b d := by
  rw [PowerBidDisplacement.forward PowerOwnerRelease.distinct (distinct R)]
  constructor
  · rintro ⟨d,p,q⟩
    exact ⟨d,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨d,p,q⟩
  exact ⟨d,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

theorem gained : Only (weight R) price d ↔ ∃! b, Move R b d := by
  rw [PowerBidDisplacement.backward PowerOwnerRelease.distinct (distinct R)]
  constructor
  · rintro ⟨b,p,q⟩
    exact ⟨b,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨b,p,q⟩
  exact ⟨b,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

theorem first (r : Receipt R b d) (min : ∀ v z, Offer R v z → price b≤price v) :
    Sponsor R d b := by
  obtain ⟨v,⟨p,e|lt⟩,_⟩:=r.2.2
  · exact e ▸ p
  exact (lt.not_ge (min v d p.1)).elim

theorem earlier (r : Receipt R b d) (off : ¬R b d) :
    ∃ v, Sponsor R d v ∧ price v<price b := by
  obtain ⟨v,⟨p,e|lt⟩,_⟩:=r.2.2
  · exact (off (e ▸ p.1.2.1)).elim
  exact ⟨v,p,lt⟩

#print axioms unique
#print axioms sponsor
#print axioms receipt
#print axioms link
#print axioms removed
#print axioms gained
#print axioms first
#print axioms earlier
end CollatzConjecture.PowerDirectCharge
