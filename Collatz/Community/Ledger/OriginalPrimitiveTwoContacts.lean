import Collatz.Community.Ledger.OriginalPrimitiveRowTransfer

/-! # Two consecutive primitive edges with funded lower meetings

The three lower arms meet at one value at clocks 45, 56 and 67. That
value lies strictly inside the least label's wallet. Both upper-arm
returns have clock eleven.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoContacts
open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (Primitive RowLive)
open OriginalSinglePairReduction (upper Coupled)
open TriplingMersenneSupport (S)
open OriginalTwoDonorInterval (Affordable)
local notation "T" => shortcutStep
set_option maxRecDepth 16000
set_option Elab.async false

abbrev binarySeed : ℕ := 632988715690
abbrev b₀ : ℕ := 632988715690
abbrev c₀ : ℕ := 592757608474
abbrev d₀ : ℕ := 555083485210
def B (v : ℕ) := b₀+(2^45*3^16)*v
def C (v : ℕ) := c₀+(2^56*3^9)*v
def D (v : ℕ) := d₀+(2^67*9)*v

private theorem affine (n q i y a v : ℕ) (dv : 2^i∣q)
    (hit : T^[i] n=y) (rate : shortcutSlope i n*(q/2^i)=a) :
    T^[i] (n+q*v)=y+a*v := by
  have shape : q*v=2^i*((q/2^i)*v) := by rw [←Nat.mul_assoc,Nat.mul_div_cancel' dv]
  rw [shape,shortcutIterate_add_pow,hit,←Nat.mul_assoc,rate]

def common (v : ℕ) := 2323312+3^33*v

theorem clocks (v : ℕ) :
    T^[45] (B v)=common v ∧ T^[56] (C v)=common v ∧ T^[67] (D v)=common v := by
  exact ⟨affine b₀ (2^45*3^16) 45 2323312 (3^33) v (by decide +kernel) (by decide +kernel) (by decide +kernel),
    affine c₀ (2^56*3^9) 56 2323312 (3^33) v (by decide +kernel) (by decide +kernel) (by decide +kernel),
    affine d₀ (2^67*9) 67 2323312 (3^33) v (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem smallest_wallet (v : ℕ) : 0<common v ∧ 196609*common v<D v := by
  unfold common D d₀
  omega

/-- The exact primitive equation, both physical memberships, the literal
two-arm meetings, and their common lower wallet. -/
structure Edge (P C i : ℕ) : Prop where
  balance : Primitive P C
  smaller : C<P
  large : 154≤C
  parent_profile : P%144=10
  child_profile : C%144=10
  parent_live : RowLive P
  child_live : RowLive C
  parent_sparse : S P
  child_sparse : S C
  upper_return : T^[11] (upper C)=upper P
  lower_meeting : T^[i] P=T^[i+11] C
  positive : 0<T^[i] P
  paid : 196609*T^[i] P<C

theorem Edge.coupled {P C i : ℕ} (h : Edge P C i) : Coupled P C :=
  .inl ⟨⟨i,i+11,h.lower_meeting⟩,0,11,h.upper_return.symm⟩

theorem Edge.wallets {P C i : ℕ} (h : Edge P C i) : Affordable C P ∧ Affordable C C :=
  ⟨OriginalRowZeroInheritedCallback.affordable_of_forward (i:=i) rfl h.positive h.paid.le,
   OriginalRowZeroInheritedCallback.affordable_of_forward h.lower_meeting.symm h.positive h.paid.le⟩

theorem Edge.rank {P C i : ℕ} (h : Edge P C i) :
    OneFamilyChainEndToEnd.V C < OneFamilyChainEndToEnd.V P := by
  have c : OneFamilyChainEndToEnd.V C=C := TriplingOneFamilySparseRequests.rank_at_sparse h.child_sparse
  have p : OneFamilyChainEndToEnd.V P=P := TriplingOneFamilySparseRequests.rank_at_sparse h.parent_sparse
  rw [c,p]
  exact h.smaller

private theorem physical {P C i : ℕ} (bal : Primitive P C) (sm : C<P) (lo : 154≤C)
    (pp : P%144=10) (cp : C%144=10) (res : C%1024=26) (old : RowLive P)
    (meet : T^[i] P=T^[i+11] C) (pos : 0<T^[i] P) (price : 196609*T^[i] P<C) :
    Edge P C i := by
  obtain ⟨young,parent,child,high⟩:=OriginalPrimitiveRowTransfer.transfer bal sm lo pp cp res old
  exact ⟨bal,sm,lo,pp,cp,old,young,parent,child,high,meet,pos,price⟩

set_option maxHeartbeats 2500000 in
theorem head : ∀ i≤47, 2^i ≤ shortcutSlope i (rowSource binarySeed) := by
  have tab : ∀ i : Fin 48, 2^i.val ≤ shortcutSlope i.val (rowSource binarySeed) := by decide +kernel
  exact fun i h=>tab ⟨i,by omega⟩

/-- The same middle label supplies the child of the first edge and
the parent of the second. -/
theorem edges (v : ℕ) (live : RowLive (B v)) :
    Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 := by
  obtain ⟨b,c,d⟩:=clocks v
  have first : Edge (B v) (C v) 45 := by
    apply physical (old:=live)
    · unfold Primitive B C b₀ c₀;omega
    · unfold B C b₀ c₀;omega
    · unfold C c₀;omega
    · unfold B b₀;omega
    · unfold C c₀;omega
    · unfold C c₀;omega
    · exact b.trans c.symm
    · rw [b];exact (smallest_wallet v).1
    · rw [b];unfold C c₀ common;omega
  refine ⟨first,?_⟩
  apply physical (old:=first.child_live)
  · unfold Primitive C D c₀ d₀;omega
  · unfold C D c₀ d₀;omega
  · unfold D d₀;omega
  · unfold C c₀;omega
  · unfold D d₀;omega
  · unfold D d₀;omega
  · exact c.trans d.symm
  · rw [c];exact (smallest_wallet v).1
  · rw [c];exact (smallest_wallet v).2

#print axioms head
#print axioms clocks
#print axioms edges
end CollatzConjecture.OriginalPrimitiveTwoContacts
