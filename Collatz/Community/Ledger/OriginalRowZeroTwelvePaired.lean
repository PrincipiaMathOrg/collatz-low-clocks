import Collatz.Community.Ledger.OriginalRowZeroTwelveReturn

/-! # Literal two-arm descent on Fable's twelve-step source return

On a binary neighborhood the lower arms reach 1+27x and 1+x, at clocks
13 and 24. At x=237 modulo 512, nine further ordinary steps join them.
Inserting seventeen laps of the 1,2 cycle before these nine steps puts
the common endpoint inside the wallet of even the smaller input. Both
binary neighborhoods preserve full-horizon occupancy of their sources.
-/
namespace CollatzConjecture.OriginalRowZeroTwelvePaired

open Function
open OriginalRowZeroTwelveReturn (B C Step)
open OriginalRowZeroInheritedCallback (rowSource affordable_of_forward)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Coupled Q Invariant)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (rank_at_sparse)
open OriginalTwoDonorInterval (Affordable)
local notation "T" => shortcutStep
set_option Elab.async false

/-- The same nine ordinary steps join this affine pair on one full
binary neighborhood, with unbounded common endpoint. -/
theorem nine (w : ℕ) :
    T^[9] (1+27*(237+512*w))=38+81*w ∧ T^[9] (1+(237+512*w))=38+81*w := by
  have large : 1+27*(237+512*w)=6400+2^9*(27*w) := by omega
  rw [large,show 1+(237+512*w)=238+2^9*w by omega,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show T^[9] 6400=38 by decide +kernel,show T^[9] 238=38 by decide +kernel,
    show shortcutSlope 9 6400=3 by decide +kernel,show shortcutSlope 9 238=81 by decide +kernel]
  constructor <;> omega

private theorem scaled (a b v : ℕ) :
    B (a+2^b*v)=B a+2^(b+4)*(59049*v) ∧
    C (a+2^b*v)=C a+2^(b+15)*(27*v) := by
  unfold B C;rw [pow_add,pow_add];constructor <;> ring

private theorem fixed {a b y l h M : ℕ} (v : ℕ)
    (parent : T^[b+4] (B a)=y ∧ shortcutSlope (b+4) (B a)=l)
    (child : T^[b+15] (C a)=y ∧ shortcutSlope (b+15) (C a)=h)
    (gain : l*59049=M ∧ h*27=M) :
    T^[b+4] (B (a+2^b*v))=y+M*v ∧ T^[b+15] (C (a+2^b*v))=y+M*v := by
  obtain ⟨eb,ec⟩:=scaled a b v
  rw [eb,ec,shortcutIterate_add_pow,shortcutIterate_add_pow,parent.1,parent.2,child.1,child.2,
    ←Nat.mul_assoc,←Nat.mul_assoc,gain.1,gain.2]
  exact ⟨rfl,rfl⟩

def short (v : ℕ) := 164899+2^18*v
def paid (v : ℕ) := 3960361371698723+2^52*v

theorem short_clock (v : ℕ) :
    T^[22] (B (short v))=81234857+129140163*v ∧
    T^[33] (C (short v))=81234857+129140163*v :=
  fixed (a:=164899) (b:=18) (l:=2187) (h:=4782969) v (by decide +kernel) (by decide +kernel) (by decide)

theorem paid_clock (v : ℕ) :
    T^[56] (B (paid v))=14665527945858593+16677181699666569*v ∧
    T^[67] (C (paid v))=14665527945858593+16677181699666569*v :=
  fixed (a:=3960361371698723) (b:=52) (l:=282429536481) (h:=617673396283947) v
    (by decide +kernel) (by decide +kernel) (by decide)

theorem price (v : ℕ) : 196609*(14665527945858593+16677181699666569*v)<C (paid v) := by
  unfold C paid;omega

structure Reduction (u : ℕ) : Prop extends Step u where
  lower : Meet (B u) (C u)

theorem Reduction.straight {u : ℕ} (h : Reduction u) : Coupled (B u) (C u) :=
  .inl ⟨h.lower,0,11,h.upper_return.symm⟩

theorem Reduction.meeting {u : ℕ} (h : Reduction u) :
    Meet (B u) (upper (B u)) ↔ Meet (C u) (upper (C u)) := h.straight.meeting

theorem Reduction.rank {u : ℕ} (h : Reduction u) : V (C u)<V (B u) := by
  have child : V (C u)=C u := rank_at_sparse h.child_sparse
  have parent : V (B u)=B u := rank_at_sparse h.parent_sparse
  rw [child,parent];exact h.smaller

private theorem child_admitted (u : ℕ) : 0<C u ∧ C u%9=1 := by unfold C;omega

/-- One strictly lower original gate supplies the parent for every
invariant; the two ordinary contacts give the full equivalence. -/
theorem Reduction.callback {u : ℕ} (h : Reduction u) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (B u)) : Q P (B u) := by
  obtain ⟨cp,ca⟩:=child_admitted u
  have gate : Q P (C u) := below (C u) cp ca (Reduction.rank h)
  exact (h.straight.agreement inv).mpr gate

private theorem head {a b : ℕ}
    (tab : ∀ i : Fin (7+b), 2^i.val≤ shortcutSlope i.val (rowSource (B a))) :
    ∀ i≤6+b, 2^i≤ shortcutSlope i (rowSource (B a)) := fun i hi=>tab ⟨i,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem short_head : ∀ i≤6+18, 2^i≤ shortcutSlope i (rowSource (B 164899)) :=
  head (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem paid_head : ∀ i≤6+52, 2^i≤ shortcutSlope i (rowSource (B 3960361371698723)) :=
  head (by decide +kernel)

theorem cofinal_short (s r L : ℕ) :
    ∃ v>L, short v ≡ r [MOD 3^s] ∧ Reduction (short v) := by
  obtain ⟨v,large,ph,step⟩:=OriginalRowZeroTwelveReturn.cofinal_binary 18 164899 s r L short_head
  obtain ⟨left,right⟩:=short_clock v
  exact ⟨v,large,ph,step,22,33,left.trans right.symm⟩

/-- In every ternary neighborhood, cofinally many genuine pairs have
a strict one-child original-rank reduction and both lower arms reach
the same wallet inside even the child's own budget. -/
theorem cofinal_paid (s r L : ℕ) :
    ∃ v>L, paid v ≡ r [MOD 3^s] ∧ Reduction (paid v) := by
  obtain ⟨v,large,ph,step⟩:=OriginalRowZeroTwelveReturn.cofinal_binary 52 3960361371698723 s r L paid_head
  obtain ⟨left,right⟩:=paid_clock v
  exact ⟨v,large,ph,step,56,67,left.trans right.symm⟩

theorem wallets (v : ℕ) : Affordable (C (paid v)) (B (paid v)) ∧ Affordable (C (paid v)) (C (paid v)) := by
  obtain ⟨left,right⟩:=paid_clock v
  exact ⟨affordable_of_forward left (by omega) (price v).le,affordable_of_forward right (by omega) (price v).le⟩

#print axioms nine
#print axioms cofinal_short
#print axioms cofinal_paid
#print axioms wallets
#print axioms Reduction.callback
end CollatzConjecture.OriginalRowZeroTwelvePaired
