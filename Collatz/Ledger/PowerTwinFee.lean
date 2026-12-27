import Collatz.Ledger.PowerTwinBridge
import Collatz.Ledger.PowerShiftBoundary

/-!
# The reverse comparison at the same physical caller

Both failed indices are smaller as numbers than the caller. For
each one the corresponding comparison is expensive in both ranks.
The two calls have opposite orientations and distinct indices.
-/
namespace CollatzConjecture.PowerTwinPrice
open PowerCofactorPaths (Door)
open PowerTriplingWindow (Test)
open PowerTriplingReturn (Reverse)
open PowerTradedRank (rank)
open PowerTritFirst (Choice)
open PowerReverseFirst (Gap Prior choose witness)
open PowerLeftWalk (price)
open ThreeLowPairRank (Q)
open Row314CriticalTransfer (Inv)
open PowerSixBand (First)
open PowerTriplingBand (Near)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

variable {d b a y x z m c u r v w e : ℕ} {P : ℕ → Prop}

structure Size (d z : ℕ) : Prop where
  all : 1+72*z<d
  left : ∀ t, 0<t → d=PowerCofactorJoins.left t → 20*(1+72*z)<d
  turn : ∀ t, 0<t → d=PowerCofactorJoins.turn t → 22*(1+72*z)<d

theorem size (g : Door d) (i : Inv P) (h : First P m) (a : z ≤ 769*m)
    (f : ¬Q P d) : Size d z := by
  have high:=h.high
  have t:=PowerTritDoors.small (x:=z/4+1) g i h (by omega) f
  refine ⟨by have := t.all;omega,?_,?_⟩
  · intro j p q
    have := t.left j p q
    omega
  intro j p q
  have := t.turn j p q
  omega

structure Fee (d b m z e : ℕ) : Prop where
  odd : z%2=1
  lower : m ≤ 9*z
  upper : z ≤ 769*m
  small : Size d z
  choice : Choice z e
  size : e<d
  buyer : rank d ≤ rank e
  source : PowerDoorOrder.rank b ≤ PowerDoorOrder.rank e
  physical : rank d ≤ price 0 e (9*e-1)
  trit : rank d ≤ price 0 (9*z) (27*z)

theorem fee (g : Door d) (j : Test P d b m u r v w) (f : ¬Q P d) :
    ∃ z e, Fee d b m z e ∧ Reverse P e ∧ Gap P z ∧ Prior P z := by
  obtain ⟨z,b₁,b₂,q,l⟩:=witness j.inv j.ordinary
  obtain ⟨e,k,h⟩:=choose j.inv q
  have s:=size g j.inv j.ordinary b₂ f
  have a:=s.all
  have y₀:=k.indices
  have p:=k.valid.1
  have o:=q.1
  have no : ¬Q P e := fun y => h.1 (y.mpr h.2)
  have pr:=PowerTriplingWindow.price j.left j.right no k.valid
  refine ⟨z,e,⟨o,b₁,b₂,s,k,by omega,pr.1,pr.2,?_,?_⟩,h,q,l⟩
  · exact le_of_not_gt (fun w => no (PowerTradedRank.compare j.inv j.left p (by omega) w))
  exact le_of_not_gt (fun w => q.2.2 ((PowerTradedRank.compare j.inv j.left
    (by omega : 0<9*z) (by omega : 0<27*z) w).mpr q.2.1))

theorem unique_down (g : Gap P z) (l : Prior P z) (h : Gap P x) (r : Prior P x) :
    z=x := by
  rcases lt_trichotomy z x with f|f|f
  · exact (g.2.2 (r z f g.1 g.2.1)).elim
  · exact f
  exact (h.2.2 (l x f h.1 h.2.1)).elim

structure Pair (m x z c e : ℕ) : Prop where
  different : x≠z
  separate : c≠e
  near : Near m (27*x) → z ≤ 3*x
  valuation : z<x → ¬3^7 ∣ z

theorem pair (i : Inv P) (f : First P m) (g : PowerTritFirst.Gap P x)
    (p : PowerTritFirst.Prior P x) (q : Gap P z) (l : Prior P z)
    (s : x ≤ 203*m) (a : Choice x c) (b : Choice z e) : Pair m x z c e := by
  have o:=g.1
  have u:=q.1
  have ne:=PowerReverseFirst.distinct q g
  refine ⟨ne,?_,?_,PowerReverseFirst.before_forward f q s p⟩
  · have h:=a.indices
    have k:=b.indices
    omega
  intro n
  have t:=(PowerTriplingBand.pattern i f n g.2.2).paid
  by_contra! h
  apply g.2.2
  rw [show 27*x=9*(3*x) by omega]
  exact l (3*x) h (by omega) (by rwa [show 27*(3*x)=3*(27*x) by omega])

structure End (m z h r : ℕ) : Prop where
  odd : r%2=1
  base : 2^h*r=27*z+1
  height : 1 ≤ h ∧ h ≤ 14
  bottom : m ≤ r
  inverse : h%2=1 → 3*m+1 ≤ 2*r

theorem endpoint (i : Inv P) (f : First P m) (q : Gap P z) (s : z ≤ 769*m) :
    ∃ h r, End m z h r ∧ ¬P r ∧ P (3^h*r-1) := by
  obtain ⟨h,r,o,t⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : 27*z+1≠0)
  have g:=Nat.odd_iff.mp o
  obtain ⟨a,b,c,e⟩:=PowerReverseFirst.bounded i f q s (by omega) t.symm
  have w:=q.1
  have l : 1 ≤ h := by
    by_contra! k
    rw [show h=0 by omega,pow_zero,one_mul] at t
    omega
  refine ⟨h,r,⟨g,t.symm,⟨l,b⟩,a,?_⟩,c,e⟩
  intro k
  have u : 2^h%3=2 := by
    interval_cases h <;> first | decide | omega
  have y:=congrArg (fun v : ℕ => v%3) t
  rw [Nat.mul_mod (2^h),u] at y
  have j:=PowerSixShort.turn i (x:=(2*r-1)/3) (y:=r) (by omega) (by omega)
  by_contra! v
  exact c (j.mp (f.earlier _ (by omega) (by omega)))

#print axioms size
#print axioms fee
#print axioms unique_down
#print axioms pair
#print axioms endpoint
end CollatzConjecture.PowerTwinPrice
