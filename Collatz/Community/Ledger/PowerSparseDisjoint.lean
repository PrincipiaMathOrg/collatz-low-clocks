import Collatz.Community.Ledger.PowerSparseCycle
import Collatz.Community.Ledger.Row314DirectRelays
import Collatz.Community.Ledger.Row314SparseWindow

/-!
# A pair of ternary rows at the common sparse price

The inverse word from x has constant 37 in 256x=37+9(z-1).
Two changes in the ternary exponent followed by 36 ordinary steps
give the first row. On a subrow a change to phase zero improves
the estimate to the full upper-arm bound. A displaced comparison
must satisfy the applicable bound as well.
-/
namespace CollatzConjecture.PowerSparseDisjoint
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Active Valid Inv Link)
open Row314CommonRank (Below)
open Row314CommonSparse (cost Moved Paid)
open Row314DirectRelays (Survives)
open Row314UnitContacts (Room Near price29)
open Row314OrbitRank (Origin)
open Row314PeriodCut (Short)
open Row314BasinMinimum (Along)
open Row314PositiveFloor (Pool)
open Row314DyadicAnchor (contact)
open Row314Ray29Transfer (B)
open Row314Ray29Window (x y arms exact_size)
open PowerSparseCycle (Funds Window)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 70000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 8192

variable {t b d g u n m w : ℕ} {P : ℕ → Prop}

abbrev z (t : ℕ) := 1041335777476 + 618475290624*t

theorem inverse (i : Inv P) (t : ℕ) : P (x t) ↔ P (z t) :=
  contact i ⟨36609460927,21743271936⟩ ⟨1041335777476,618475290624⟩
    0 8 t (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem budget (l : Below old P (B t)) : Pool P (L*B t) := by
  rw [←price29]
  exact l


theorem preimage_size {j : ℕ} (e : z t=1+3^j*w) :
    0< w ∧ w%2=1 ∧ 3^j*w ≤ z t := by
  have small : 3^j*w ≤ z t := (Nat.le_add_left _ 1).trans_eq e.symm
  have odd : 3^j*w%2=1 := by
    have ht : z t%2=0 := by clear e small;unfold z;omega
    rw [e] at ht
    generalize 3^j*w=v at ht ⊢
    clear e small
    omega
  have m : 3^j%2=1 := by
    rw [Nat.pow_mod,show (3:ℕ)%2=1 by decide,one_pow]
    rfl
  rw [Nat.mul_mod,m,one_mul,Nat.mod_mod] at odd
  exact ⟨by clear e small;omega,odd,small⟩

theorem jump_budget (e : z t=1+3^41*w) :
    0< w ∧ 3^42*w ≤ 88*B t ∧ 0 < 3*w ∧ 3^43*w ≤ 88*B t := by
  obtain ⟨p,_,le⟩:=preimage_size e
  have cap : 9*z t ≤ 88*B t := by clear e le;unfold z B;omega
  have a:= (Nat.mul_le_mul_left 9 le).trans cap
  rw [←Nat.mul_assoc] at a
  exact ⟨p,(Nat.mul_le_mul_right _ (by decide +kernel : (3:ℕ)^42 ≤ 9*3^41)).trans a,
    by positivity, a⟩

theorem turn_budget (e : z t=1+3^43*w) :
    0< w ∧ w%2=1 ∧ 3^43*w ≤ B t ∧ 3^43*w ≤ 88*B t ∧ 3*(3^39*w) ≤ 88*B t := by
  obtain ⟨p,odd,le⟩:=preimage_size e
  have cap : z t ≤ B t := by clear e le;unfold z B;omega
  have a:=le.trans cap
  have b:=a.trans (Nat.le_mul_of_pos_left _ (by decide : 0<88))
  refine ⟨p,odd,a,b,?_⟩
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide +kernel : 3*(3:ℕ)^39 ≤ 3^43)).trans b

theorem jump (i : Inv P) (l : Below old P (B t))
    (e : z t=1+3^41*w) : P (x t) ↔ P (1+3^43*w) := by
  obtain ⟨p,r,p3,r3⟩:=jump_budget e
  have q:=PowerCycleBudget.step79 i (budget l) p3
  rw [←Nat.mul_assoc,←Nat.mul_assoc (3^41)] at q
  have start:=inverse i t
  rw [e] at start
  exact start.trans ((PowerCycleBudget.step79 i (budget l) p r).trans (q r3))

theorem turn (i : Inv P) (l : Below old P (B t))
    (e : z t=1+3^43*w) : P (x t) ↔ P (3^39*w) := by
  obtain ⟨p,odd,r,one,zero⟩:=turn_budget e
  have start:=inverse i t
  rw [e] at start
  have a:=PowerCycleBudget.zero i (budget l) p r odd (by decide : 39 ≤ 39) zero 0
  rw [pow_zero,one_mul] at a
  exact start.trans ((PowerCycleBudget.one i (budget l) p r (by decide : 40 ≤ 43) one).trans a.symm)

theorem near (v : Room (B t) g n) (floor : g ≤ 7281)
    (way : Along old (B t) (x t) n) : Near (B t) g := by
  have ex:=exact_size t
  have yroom : Room (B t) g (y t) := by
    refine ⟨ex.2.2.1,ne_of_eq_of_ne ex.2.2.2.2.2.1 (by decide),?_⟩
    exact (Nat.mul_le_mul_right _ floor).trans_lt ex.2.2.2.2.2.2.1
  refine ⟨_,_,v,yroom,?_⟩
  intro P i l
  exact (arms i t).trans (iff_congr (way P i l) Iff.rfl)

abbrev a (u : ℕ) := 1597960055437968017+3^39*u
abbrev c (u : ℕ) := 13755625514494896818+3^41*u
abbrev firstUnit (u : ℕ) := 1857247398240734036894417354+4710128697246244834921603689*u
abbrev secondUnit (u : ℕ) := 65792730411438142146745796+174449211009120179071170507*u

theorem inclusion (u : ℕ) : c u=a (3+9*u) := by unfold c a;omega

theorem first_path (u : ℕ) :
    Along old (B (a u)) (x (a u)) (firstUnit u) := by
  intro P i l
  have e : z (a u)=1+3^41*(27096726561+68719476736*u) := by clear i l;unfold z a;omega
  apply (jump i l e).trans
  rw [show 1+3^43*(27096726561+68719476736*u)=
    8894689287232863797634849750748+22557647034298801239478052585472*u by clear i l;omega]
  exact contact i ⟨8894689287232863797634849750748,22557647034298801239478052585472⟩
    ⟨1857247398240734036894417354,4710128697246244834921603689⟩
    36 0 u (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem second_path (u : ℕ) :
    Along old (B (c u)) (x (c u)) (secondUnit u) := by
  intro P i l
  have e : z (c u)=1+3^43*(25917239641+68719476736*u) := by clear i l;unfold z c;omega
  apply (turn i l e).trans
  rw [show 3^39*(25917239641+68719476736*u)=
    105031043059162232532330600147+278489469559244459746642624512*u by clear i l;omega]
  exact contact i ⟨105031043059162232532330600147,278489469559244459746642624512⟩
    ⟨65792730411438142146745796,174449211009120179071170507⟩
    36 0 u (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem first_room (u : ℕ) : Room (B (a u)) 2557 (firstUnit u) := by
  unfold Room B a firstUnit
  exact ⟨by omega, by omega, by omega⟩

theorem second_room (u : ℕ) : Room (B (c u)) 621378 (secondUnit u) := by
  unfold Room B c secondUnit
  exact ⟨by omega, by omega, by omega⟩

theorem first (u : ℕ) : Near (B (a u)) 2557 :=
  near (first_room u) (by decide) (first_path u)

theorem second (u : ℕ) : Near (B (c u)) 7281 := by
  obtain ⟨p,r,lt⟩:=second_room u
  exact near ⟨p,r,by omega⟩ (by decide) (second_path u)

/-- The sparse transfer works for every pair of small units at full
original price. It also bounds the cost of the replacement if there is one. -/
theorem discharge (price : old b=L*b) (p : b%144≠10)
    (f : 1917≤ g) (n : Near b g) : Paid b := by
  intro P i low
  obtain ⟨x,y,⟨xp,_,a⟩,⟨yp,_,z⟩,e⟩:=n
  have k := Row314CommonSparse.protected_at p
  have v := k.trans (congrArg (1729*·) price)
  exact (e _ i (Row314CommonSparse.earlier k low)).mpr
    ((Row314DirectRelays.at_interval i low v f xp a).trans
      (Row314DirectRelays.at_interval i low v f yp z).symm)

theorem displaced (price : old b=L*b) (p : b%144≠10)
    (f : 1917≤ g) (n : Near b g) (link : Link cost d old b) :
    Moved d ∧ g*d < 1729*b := by
  rcases Row314CommonSparse.shifted link with ⟨e,_⟩|⟨m,_⟩
  · subst d
    obtain ⟨_,P,i,l,bad⟩:=link.active
    exact (bad (discharge price p f n P i l)).elim
  exact ⟨m,Row314DirectRelays.replacement n link m⟩

theorem unique (price : old b=L*b) (p : b%144≠10)
    (f : 1917≤ g) (n : Near b g) (act : Active old b) :
    ∃! d, Link old b cost d ∧ Moved d ∧ g*d < 1729*b := by
  obtain ⟨d,l,h⟩:=Row314CommonSparse.forward act
  exact ⟨d,⟨l,displaced price p f n l.flip⟩,fun _ z => h _ z.1⟩

theorem old_bound (price : old b=L*b) (f : 1917≤ g) (near : Near b g)
    (o : Origin old b n) : g*n < b ∧ ¬Short n := by
  have lt := Row314JointUnit.near_bound o near
  have h := (Nat.mul_le_mul_right n (show 973≤ g by clear price near o lt;omega)).trans lt.le
  exact ⟨lt,Row314PeriodCut.exclude o ((Nat.mul_le_mul_left L h).trans_eq price.symm)⟩

theorem protected29 (t : ℕ) : B t%144≠10 := by unfold B;omega

theorem cheap (u : ℕ) : Paid (B (a u)) :=
  discharge (price29 _) (protected29 _) (by decide : 1917≤2557) (first u)

theorem escape (u : ℕ) : Row314SparseWindow.Exit (a u) :=
  Row314SparseWindow.paid_iff.mp (cheap u)

theorem cost1 (link : Link cost d old (B (a u))) :
    Moved d ∧ 2557*d < 1729*B (a u) :=
  displaced (price29 _) (protected29 _) (by decide : 1917≤2557) (first u) link

theorem cost2 (link : Link cost d old (B (c u))) :
    Moved d ∧ 7281*d < 1729*B (c u) ∧ 4*d < B (c u) := by
  obtain ⟨m,h⟩ := displaced (price29 _) (protected29 _) (by decide : 1917≤7281) (second u) link
  exact ⟨m,h,by clear m link;omega⟩

theorem on_first (o : Origin old (B (a u)) n) :
    2557*n < B (a u) ∧ ¬Short n :=
  old_bound (price29 _) (by decide : 1917≤2557) (first u) o

theorem on_second (o : Origin old (B (c u)) n) :
    7281*n < B (c u) ∧ ¬Short n :=
  old_bound (price29 _) (by decide : 1917≤7281) (second u) o

/-- Every binary cylinder contains arbitrarily late paid parameters
satisfying even the stronger bound on a possible replacement. -/
theorem cofinal (h r N : ℕ) :
    ∃ t, N< t ∧ t ≡ r [MOD 2^h] ∧ Paid (B t) ∧
      ∀ d, Link cost d old (B t) → Moved d ∧ 7281*d < 1729*B t ∧ 4*d < B t := by
  have cp : Nat.Coprime (2^h) (3^41) :=
    ((by decide : Nat.Coprime 2 3).pow_left h).pow_right 41
  let y:=Nat.chineseRemainder cp r 13755625514494896818
  have tern : y.val%3^41=13755625514494896818 := y.property.2
  let u:=y.val/3^41+2^h*N
  have eq : c u=y.val+2^h*(3^41*N) := by
    unfold c u
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^41) (2^h)]
    omega
  have lt : N< c u := by
    have le := Nat.le_mul_of_pos_left N (Nat.two_pow_pos h)
    unfold c u
    omega
  have hit : c u ≡ r [MOD 2^h] := by
    rw [eq]
    have z : 2^h*(3^41*N) ≡ 0 [MOD 2^h] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [add_zero] using (y.property.1.add z)
  exact ⟨c u,lt,hit,by rw [inclusion];exact cheap _,fun _ => cost2⟩

/-- Use either two independent windows, a ternary lower arm and
ordinary short upper arm, or any two ordinary contacts with terminals. -/
def Covers (b : ℕ) :=
  (Funds b b ∧ Window b b ∧ Window b (9*b-1)) ∨
  (Funds b b ∧ b%3^46=1 ∧ ∃ k, 0 < shortcutStep^[k] (9*b-1) ∧
    1917*shortcutStep^[k] (9*b-1) ≤ b) ∨
  (∀ x, x=b ∨ x=9*b-1 → ∃ y i j, shortcutStep^[i] x=shortcutStep^[j] y ∧
    PowerSparseCycle.Terminal b y)

theorem covers (p : 0< b) (c : Covers b) : Paid b := by
  rcases c with ⟨f,l,h⟩|⟨f,k,s,pos,h⟩|rule
  · exact PowerSparseCycle.pair f l h
  · exact PowerSparseCycle.split f p k s pos h
  have arm (x : ℕ) (a : x=b ∨ x=9*b-1) : PowerSparseCycle.Exit b x := by
    obtain ⟨y,i,j,e,h⟩:=rule x a
    exact ⟨y,Row314FundedBasin.of_meets ⟨i,j,e⟩,h⟩
  exact PowerSparseCycle.paid (arm _ (.inl rfl)) (arm _ (.inr rfl))

def Required (d : ℕ) :=
  Survives d ∧ ¬Covers d ∧
    ∀ b g, old b=L*b → b%144≠10 → 1917≤ g → Near b g →
      Link cost d old b → Moved d ∧ g*d < 1729*b

theorem required (a : Active cost d) : Required d := by
  refine ⟨Row314DirectRelays.survives a,?_,fun _ _ => displaced⟩
  obtain ⟨v,P,i,l,bad⟩:=a
  exact fun hit => bad (covers v.1 hit P i l)

def Remaining :=
  (∀ t, Required (B t) → (∀ u, t≠a u) → Row314SparseWindow.Exit t) ∧
    ∀ d, Valid d → Required d → (∀ t, d≠B t) → Paid d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro ok
    have r:=Row314SparseWindow.open_steps_iff.mp ok
    exact ⟨fun t _ _ => r.1 t,fun d v h => r.2 d v h.1.1⟩
  intro remain
  apply Row314DirectRelays.open_steps_iff.mpr
  intro d v _ l
  by_contra miss
  have keep:=required (d:=d) ⟨v,ReachesOne,reachesOne_shortcut_invariant,l,miss⟩
  have pay : Paid d := by
    by_cases row : ∃ t, d=B t
    · obtain ⟨t,rfl⟩:=row
      by_cases group : ∃ u, t=a u
      · obtain ⟨u,rfl⟩:=group
        exact cheap u
      exact Row314SparseWindow.paid_iff.mpr (remain.1 t keep (fun u f => group ⟨u,f⟩))
    exact remain.2 d v keep (fun t f => row ⟨t,f⟩)
  exact miss (pay ReachesOne reachesOne_shortcut_invariant l)

#print axioms inverse
#print axioms budget
#print axioms preimage_size
#print axioms jump_budget
#print axioms turn_budget
#print axioms jump
#print axioms turn
#print axioms near
#print axioms inclusion
#print axioms first_path
#print axioms second_path
#print axioms first_room
#print axioms second_room
#print axioms first
#print axioms second
#print axioms discharge
#print axioms displaced
#print axioms unique
#print axioms old_bound
#print axioms protected29
#print axioms cheap
#print axioms escape
#print axioms cost1
#print axioms cost2
#print axioms on_first
#print axioms on_second
#print axioms cofinal
#print axioms covers
#print axioms required
#print axioms open_steps_iff
end CollatzConjecture.PowerSparseDisjoint
