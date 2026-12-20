import Collatz.Ledger.PowerWindowDense
import Collatz.Ledger.PowerDoorDrop

/-!
# Simultaneous temporary grants at a trit shift

The bit lifting in PowerWindowDense is used on whole families of
positive affine buyers. The common precision also allows infinitely
many extra indices. All agreements here use ordinary steps only.
-/
namespace CollatzConjecture.PowerFreeShift
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible every)
open PowerWindowDense (rotate even_power)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open PowerLeftRay (iterate)
set_option maxHeartbeats 4200000
set_option maxRecDepth 56000

/-- Every progression of shifts contains a progression working at
one precision, and at every higher precision. -/
def Often (F : ℕ → ℕ → Prop) :=
  ∀ p r : ℕ, 0<p → ∃ h s J : ℕ, 0<h ∧ ∀ t j, J≤j → F (r+p*(s+h*t)) j

variable {F G : ℕ → ℕ → Prop} {a b p r n x y : ℕ}

theorem Often.weaken (f : Often F) (w : ∀ k j, F k j → G k j) : Often G := by
  intro p r l
  obtain ⟨h,s,J,t,m⟩:=f p r l
  exact ⟨h,s,J,t,fun z j i => w _ _ (m z j i)⟩

theorem Often.both (f : Often F) (g : Often G) :
    Often (fun k j => F k j ∧ G k j) := by
  intro p r l
  obtain ⟨h,s,J,t,m⟩:=f p r l
  obtain ⟨v,u,I,b,w⟩:=g (p*h) (r+p*s) (by positivity)
  refine ⟨h*v,s+h*u,max I J,by positivity,fun z j d => ⟨?_,?_⟩⟩
  · rw [show s+h*u+h*v*z=s+h*(u+v*z) by ring]
    exact m _ _ (le_trans (le_max_right _ _) d)
  rw [show r+p*(s+h*u+h*v*z)=r+p*s+p*h*(u+v*z) by ring]
  exact w _ _ (le_trans (le_max_left _ _) d)

theorem Often.range {A : ℕ → ℕ → ℕ → Prop} (f : ∀ a, 0<a → Often (A a)) (N : ℕ) :
    Often (fun k j => ∀ a, 0<a → a≤N → A a k j) := by
  induction N with
  | zero => exact fun _ _ _ => ⟨1,0,0,by decide,fun _ _ _ _ _ _ => by omega⟩
  | succ N ih =>
    apply (ih.both (f (N+1) (by omega))).weaken
    intro k j q a ha l
    by_cases b : a≤N
    · exact q.1 a ha b
    rw [show a=N+1 by omega]
    exact q.2

/-- A proposition available on a whole dyadic subprogression of
every positive dyadic progression. -/
def Rich (A : ℕ → Prop) :=
  ∀ d n : ℕ, 0<n → ∃ e c : ℕ, c < 2^e ∧ ∀ z, A (n+2^d*(c+2^e*z))

def Free (n : ℕ) := ∀ P : ℕ → Prop, Inv P → Q P n

theorem rich : Rich Free := by
  intro d n pos
  let X : Arm := ⟨n,1,by decide⟩
  let Y : Arm := ⟨9*n-1,9,by decide⟩
  have m : Compatible X Y := ⟨2,0,by change 3^2*1=3^0*9; decide⟩
  obtain ⟨e,c,b,f⟩:=every m d 0 1 (by decide)
  refine ⟨e,c,b,fun z P i => ?_⟩
  let u:=2^d*(c+2^e*z)
  have hit : shortcutStep^[e+d] (n+u)=shortcutStep^[e+d] (9*n-1+9*u) := by
    simpa only [val,X,Y,mul_one,zero_add,one_mul,u] using f z
  rw [show 9*n-1+9*u=9*(n+u)-1 by omega] at hit
  change P (n+u) ↔ P (9*(n+u)-1)
  rw [iterate i (e+d) (n+u),hit]
  exact (iterate i _ _).symm

theorem start (p r b : ℕ) (l : 0<p) (v : 0<a) : b < a*3^(r+p*b) := by
  have g : b≤p*b := Nat.le_mul_of_pos_left _ l
  exact lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_left (show 2≤3 by decide) b).trans
      ((Nat.pow_le_pow_right (by decide) (show b≤r+p*b by omega)).trans
        (Nat.le_mul_of_pos_left _ v)))

/-- The perturbation is applied to the actual buyer, after scaling.
In particular the resulting statement has no upper bound on z. -/
theorem affine {A : ℕ → Prop} (m : Rich A) (v : 0<a) (b : ℕ) :
    Often (fun k J => ∀ z, A (a*3^k-b+2^J*z)) := by
  intro p r l
  let R:=r+p*b
  have gt : b<a*3^R:=start p r b l v
  obtain ⟨d,o,w,q⟩:=Nat.exists_eq_two_pow_mul_odd (show a*3^R≠0 by omega)
  obtain ⟨j,g⟩:=even_power l
  obtain ⟨e,c,t,f⟩:=m (d+j) (a*3^R-b) (by omega)
  obtain ⟨s,_,h⟩:=rotate g ((by decide : Odd (3:ℕ)).pow) w e c t
  refine ⟨2*2^e,b+2*s,d+j+e,by positivity,fun u J B z => ?_⟩
  obtain ⟨y,Y⟩:=h u
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le B
  have eq : a*3^(r+p*(b+2*s+2*2^e*u))=a*3^R+2^(d+j)*(c+2^e*y) := by
    rw [show r+p*(b+2*s+2*2^e*u)=R+2*p*(s+2^e*u) by unfold R;ring,
      pow_add,←Nat.mul_assoc,q,pow_mul,Nat.mul_assoc,Y,pow_add]
    ring
  rw [eq,show a*3^R+2^(d+j)*(c+2^e*y)-b=a*3^R-b+2^(d+j)*(c+2^e*y) by omega]
  convert f (y+2^i*z) using 1
  rw [pow_add _ (d+j+e),pow_add _ (d+j) e]
  ring

#print axioms Often.both
#print axioms Often.range
#print axioms rich
#print axioms affine
end CollatzConjecture.PowerFreeShift
