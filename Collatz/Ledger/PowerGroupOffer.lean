import Collatz.Ledger.PowerFreeShift
import Collatz.Ledger.PowerPositiveContact

/-!
# A simultaneous offer on the three families

A single progression of shifts works on consecutive intervals, for
all three kinds, all indices through M and all larger indices obtained
by an arbitrary perturbation at the stated precision. The resulting
labels agree for *every* ordinary invariant.
-/
namespace CollatzConjecture.PowerGroupOffer
open PowerFreeShift (Often rich affine Free)
open PowerNormalizedDoors (Kind)
open PowerCofactorJoins (left turn right)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4800000
set_option maxRecDepth 52000

variable {a b u v k j i M W : ℕ} {P : ℕ → Prop}

theorem line {D : ℕ → ℕ} (p : b<a)
    (e : ∀ n, 0<n → D n=a*n-b) (s : 0<u) :
    Often (fun k J => ∀ z, Free (D (3^k*u+2^J*z))) := by
  apply (affine rich (Nat.mul_pos (show 0<a by omega) s) b).weaken
  intro k J f z
  have l : b≤a*u*3^k := p.le.trans ((Nat.le_mul_of_pos_right _ s).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have g:=f (a*z)
  rw [e _ (by positivity),Nat.mul_add,show a*(2^J*z)=2^J*(a*z) by ring,
    show a*(3^k*u)=a*u*3^k by ring]
  rw [show a*u*3^k+2^J*(a*z)-b=a*u*3^k-b+2^J*(a*z) by omega]
  exact g

theorem one (s : 0<u) : Often (fun k J =>
    ∀ z, ∀ D : Kind, Free (D.buyer (3^k*u+2^J*z))) := by
  have L:=line (D:=left) (a:=294912*2^65) (b:=294912*7-7570) (by decide)
    (fun n p => by unfold left;omega) s
  have R:=line (D:=right) (a:=294912*2^65) (b:=294912*3-7570) (by decide)
    (fun n p => by unfold right;omega) s
  have T:=line (D:=turn) (a:=294912*2^63*9) (b:=294912*7-7570) (by decide)
    (fun n p => by unfold turn;omega) s
  apply (L.both (T.both R)).weaken
  rintro k J ⟨l,t,r⟩ z (_|_|_)
  · exact l z
  · exact t z
  exact r z

def Group (M W k J : ℕ) :=
  ∀ i, i≤W → ∀ u, 0<u → u≤M → ∀ z, ∀ D : Kind,
    Free (D.buyer (3^(k+i)*u+2^J*z))

theorem simultaneous (M W : ℕ) : Often (Group M W) := by
  have b : Often (fun k J => ∀ u, 0<u → u≤3^W*M → ∀ z, ∀ D : Kind,
      Free (D.buyer (3^k*u+2^J*z))) :=
    Often.range (A:=fun u k J => ∀ z, ∀ D : Kind, Free (D.buyer (3^k*u+2^J*z)))
      (fun _ p => one p) _
  apply b.weaken
  intro k J f i l u p m z D
  rw [pow_add,Nat.mul_assoc]
  exact f _ (by positivity)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) m) z D

def Assume (P : ℕ → Prop) (M W k J : ℕ) :=
  ∀ i, i≤W → ∀ u, 0<u → u≤M → ∀ z, ∀ D : Kind,
    Q P (D.buyer (3^(k+i)*u+2^J*z))

theorem Group.grants (g : Group M W k j) (inv : Inv P) : Assume P M W k j :=
  fun i l u p m z D => g i l u p m z D P inv

#print axioms line
#print axioms one
#print axioms simultaneous
#print axioms Group.grants
end CollatzConjecture.PowerGroupOffer
