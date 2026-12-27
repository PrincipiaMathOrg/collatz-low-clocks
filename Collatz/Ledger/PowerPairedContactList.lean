import Collatz.Ledger.PowerPairedContactCut

/-!
# A physical purchase for the whole list of internal targets

Removing factors of nine from n+5 costs no paid edge. The resulting B
price is inside the actual uniform ceiling at every one of the directed
outputs and every chosen middle, even the high off-ray choices.
-/
namespace CollatzConjecture.PowerPairedContact
open PowerCofactorJoins (A B left turn right)
open PowerAdjacentRoom (Anchor Output)
open PowerAdjacentRules (Slot dst rule)
open PowerPairedLists (Cross Goal Chosen Prices)
open PowerTwinPrice (Site)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 5500000
set_option maxRecDepth 66000

variable {P : ℕ → Prop} {d b a y x z h r k l j m w u c e f n p v s : ℕ}
  {t : Slot → ℕ}

theorem lap (i : Inv P) (q : 0<s) : P (8*s-5) ↔ P (9*s-5) := by
  have a:=PowerTriplingBand.step i (x:=8*s-5) (by omega)
  rw [PowerTriplingBand.next,show (9*(8*s-5)+5)/8=9*s-5 by omega] at a
  exact a

theorem laps (i : Inv P) (q : 0<s) (k : ℕ) : P (8^k*s-5) ↔ P (9^k*s-5) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,lap i (show 0<8^k*s by positivity),
      mul_left_comm 9,ih (by omega : 0<9*s),pow_succ,mul_assoc]

def Hit (n p : ℕ) :=
  ∃ k s : ℕ, 0<s ∧ n+5=9^k*s ∧ 2^63*p=8^k*s

theorem Hit.contact (g : Hit n p) : Contact n p := by
  obtain ⟨k,s,q,h,a⟩:=g
  intro P i
  unfold B
  rw [a,laps i q k,← h,Nat.add_sub_cancel]

theorem Hit.bound (g : Hit n p) : 0<p ∧ 2^63*p≤n+5 := by
  obtain ⟨k,s,q,h,a⟩:=g
  have pos : 0<8^k*s := by positivity
  exact ⟨by omega,by rw [a,h];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)⟩

/-- The raw paired edge at any of the five chosen indices. -/
theorem chosen_hit (q : v+1=2^62*s) : Hit (6*v+1) (3*s) := by
  exact ⟨0,6*v+6,by omega,by omega,by omega⟩

def Internal (x z m : ℕ) (t : Slot → ℕ) (w u c e f n : ℕ) :=
  Output x z m t n ∨ ∃ v, Chosen w u c e f v ∧ n=6*v+1

theorem slot_bound (r : Slot) : (rule r).cap≤65536 := by
  rcases r with ⟨_|_|_,_|_⟩ <;> decide

theorem Internal.bound (g : Internal x z m t w u c e f n)
    (anc : Anchor d b a y x z t m) (lx : x≤203*m) (lz : z≤769*m)
    (pr : Prices m x t w u c e f) : n+5≤74016*m := by
  have hi:=anc.price.high
  rcases g with (rfl|rfl|rfl|rfl|rfl|rfl|⟨r,rfl⟩)|⟨v,q,rfl⟩
  all_goals try omega
  · have c₁:=anc.price.cap r
    have c₂:=Nat.mul_le_mul_right m (slot_bound r)
    unfold dst
    split <;> omega
  have lw:=pr.upper
  have lu:=pr.high.upper
  have lc:=pr.rays.upper
  have le:=pr.rays.left.2.1
  have lf:=pr.rays.right.2.1
  unfold Chosen at q
  omega

theorem panel (site : Site d b a y x z h r k l j)
    (anc : Anchor d b a y x z t m) (lx : x≤203*m) (lz : z≤769*m)
    (pr : Prices m x t w u c e f)
    (o : Internal x z m t w u c e f n) (g : Hit n p) :
    Cross d b a y x z m t w u c e f ∨ ∃ v, Remaining d b a y m w p v := by
  have q:=g.bound
  have a₁:=anc.price.high
  have out : Goal x z m y t w u c e f n := o.imp_right Or.inr
  exact scale_cut site (by omega) out g.contact q.1 (q.2.trans (o.bound anc lx lz pr))

/-- A turn may also have a left address. We keep the two turn proofs
independent of the address used to name d. -/
def Sector (d b a : ℕ) :=
  a=d ∨ ∃ v, 0<v ∧ (d=turn v ∨ b=turn v ∨ d=right v)

theorem cross (site : Site d b a y x z h r k l j)
    (anc : Anchor d b a y x z t m) (lx : x≤203*m) (lz : z≤769*m)
    (pr : Prices m x t w u c e f)
    (o : Internal x z m t w u c e f n) (g : Hit n p) (group : Sector d b a) :
    Cross d b a y x z m t w u c e f := by
  have a₁:=anc.price.high
  have q:=g.bound
  have l₁:=q.2.trans (o.bound anc lx lz pr)
  have out : Goal x z m y t w u c e f n := o.imp_right Or.inr
  rcases group with eq|⟨v,k₁,eq|eq|eq⟩
  · exact forward site (by omega) out g.contact q.1 l₁ eq
  · exact at_turn site (by omega) out g.contact q.1 (by unfold A;omega) k₁ (.inl eq)
  · exact at_turn site (by omega) out g.contact q.1 (by unfold A;omega) k₁ (.inr eq)
  rcases panel site anc lx lz pr o g with done|⟨w₀,h₀⟩
  · exact done
  have m₁:=h₀.buyer
  have m₂:=h₀.pos
  unfold left at m₁
  unfold right at eq
  omega

theorem chosen (site : Site d b a y x z h r k l j)
    (anc : Anchor d b a y x z t m) (lx : x≤203*m) (lz : z≤769*m)
    (pr : Prices m x t w u c e f) (ch : Chosen w u c e f v)
    (q : 2^62 ∣ v+1) (group : Sector d b a) :
    Cross d b a y x z m t w u c e f := by
  obtain ⟨s,eq⟩:=q
  exact cross site anc lx lz pr (.inr ⟨v,ch,rfl⟩) (chosen_hit eq) group

#print axioms lap
#print axioms laps
#print axioms Hit.contact
#print axioms Hit.bound
#print axioms chosen_hit
#print axioms slot_bound
#print axioms Internal.bound
#print axioms panel
#print axioms cross
#print axioms chosen
end CollatzConjecture.PowerPairedContact
