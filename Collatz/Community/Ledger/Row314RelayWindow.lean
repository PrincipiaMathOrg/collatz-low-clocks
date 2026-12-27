import Collatz.Community.Ledger.Row314RelayPriced
import Collatz.Community.Ledger.Row314FirstCut

/-!
Compare the one-gate price with the least failed unit, and pay every
customer whose two normalized arms both reach cheaper units.
-/
namespace CollatzConjecture.Row314RelayWindow
open Row314CriticalTransfer (Inv Active)
open Row314RelayBounded (Pack Holds Adj)
open Row314RelayPositive (B twice odd_change)
open Row314RelayLattice (F E AtE right)
open Row314RelayCenters (rank cover Ask)
open Row314RelayLimit (Need)
open Row314UnitCore (First High minimum position)
open Row314UnitSingle (Root)
open Row314OrbitSource (Orbit)
open Row314OrbitRank (Origin)
open Row314FirstCut (Genuine Base)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 48000
set_option maxHeartbeats 22000000

variable {P : ℕ → Prop} {t u v n x y d b : ℕ}

def buyer (u : ℕ) := B (E u)
def low (u : ℕ) := 1+177147*u
def high (u : ℕ) := 1+177147*(6*u)
def Prior (P : ℕ → Prop) (u : ℕ) :=
  ∀ v, v%4≠0 → v< u → AtE P v

theorem pack :
    ∃ k : ℕ, 0< k ∧ ∀ t, ∃ xs, Pack Ask t k xs ∧
      ∀ P : ℕ → Prop, Inv P → Holds xs P → Adj t P := by
  obtain ⟨k,a⟩:=Row314RelayPriced.adj
  refine ⟨k+1,Nat.succ_pos _,fun t => ?_⟩
  obtain ⟨xs,h,g⟩:=a t
  exact ⟨_,h.up (Nat.le_succ k),g⟩

noncomputable def K : ℕ := pack.choose
noncomputable def menu (n : ℕ) : List ℕ := (pack.choose_spec.2 (n/2)).choose

theorem pos : 0< K := pack.choose_spec.1
theorem terms (n : ℕ) : Pack Ask (n/2) K (menu n) :=
  (pack.choose_spec.2 (n/2)).choose_spec.1

theorem fail_adj (i : Inv P) (f : First P n) : ¬Adj (n/2) P := by
  have r : n%4=3 := by
    have z:=position i f.large f.unit (by
      rintro ⟨x,p,l,a,e⟩
      exact f.differs (e.trans (f.prior x p a l)))
    omega
  intro a
  let s:=(3*(n/2)+1)/2
  have q : 0< s := by unfold s;omega
  have w : s%3≠0 := by unfold s;omega
  have v : s< n := by unfold s;omega
  have e : 1+3*n=2*(3*(n/2)+2) := by omega
  have j:=(odd_change i (by omega : n%2=1))
  rw [e] at j
  have h : P (3*(n/2)+1) ↔ P s := by
    rw [show 3*(n/2)+1=2*s by unfold s;omega]
    exact twice i s
  exact f.differs (j.trans ((twice i _).trans (a.symm.trans (h.trans (f.prior s q w v)))))

theorem force (i : Inv P) (f : First P n) :
    ∃ v, buyer v ∈ menu n ∧ v%4≠0 ∧ ¬AtE P v ∧ buyer v≤ K*n := by
  have w : ∃ d∈menu n, ¬Q P d := by
    by_contra no
    apply fail_adj i f
    exact (pack.choose_spec.2 (n/2)).choose_spec.2 P i
      (fun d e => Classical.byContradiction fun a => no ⟨d,e,a⟩)
  obtain ⟨d,g,h⟩:=w
  obtain ⟨⟨v,r,rfl⟩,_,p⟩:=(terms n).2 d g
  have l:=f.large
  exact ⟨v,g,r,fun q => h ((right i _).mpr q),p.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem match_price (i : Inv P) (p : Prior P u) (f : First P n) :
    ∃ v, buyer v ∈ menu n ∧ v%4≠0 ∧ u≤ v ∧ ¬AtE P v ∧ buyer v≤ K*n := by
  obtain ⟨v,g,r,h,c⟩:=force i f
  exact ⟨v,g,r,le_of_not_gt (fun l => h (p v r l)),h,c⟩

theorem before (i : Inv P) (p : Prior P u) (f : First P n) : buyer u≤ K*n := by
  obtain ⟨v,_,_,l,_,c⟩:=match_price i p f
  apply le_trans _ c
  unfold buyer B E
  omega

theorem funded (i : Inv P) (p : Prior P u) (a : 0< x) (g : x%3≠0)
    (l : K*x< buyer u) : P x ↔ P 1 := by
  by_contra h
  obtain ⟨n,e,f⟩:=minimum a g h
  exact not_lt_of_ge ((before i p f).trans (Nat.mul_le_mul_left K e)) l

def Small (u x : ℕ) := ∃ z : ℕ, 0< z ∧ z%3≠0 ∧ K*z< buyer u ∧ Orbit x z

theorem cash (i : Inv P) (p : Prior P u) (h : Small u x) : P x ↔ P 1 := by
  obtain ⟨z,a,g,l,o⟩:=h
  exact (o.labels i).trans (funded i p a g l)

theorem pay (i : Inv P) (p : Prior P u) (a : Small u (low u)) (b : Small u (high u)) :
    AtE P u := (cash i p a).trans (cash i p b).symm

def Window (u n : ℕ) := Root n ∧ buyer u≤ K*n ∧
  ((n≤ low u ∧ High n (low u)) ∨ (n≤ high u ∧ High n (high u)))

theorem large (i : Inv P) (f : First P n) (a : x%3≠0) (g : 0< x)
    (d : ¬(P x ↔ P 1)) : n≤ x ∧ High n x := by
  refine ⟨le_of_not_gt fun h => d (f.prior x g a h),?_⟩
  intro z b c l e
  exact d ((e.labels i).trans (f.prior z b c l))

theorem window (i : Inv P) (f : First P n) (p : Prior P u) (d : ¬AtE P u) :
    Window u n := by
  refine ⟨⟨f.large,f.unit,f.clean i⟩,before i p f,?_⟩
  by_cases h : P (low u) ↔ P 1
  · exact .inr (large i f (by unfold high;omega) (by unfold high;omega)
      (fun e => d (h.trans e.symm)))
  exact .inl (large i f (by unfold low;omega) (by unfold low;omega) h)

theorem least (d : ¬AtE P u) : ∃ n, First P n := by
  by_cases h : P (low u) ↔ P 1
  · have e : ¬(P (high u) ↔ P 1) := fun e => d (h.trans e.symm)
    obtain ⟨n,_,f⟩:=minimum (by unfold high;omega) (by unfold high;omega) e
    exact ⟨n,f⟩
  obtain ⟨n,_,f⟩:=minimum (by unfold low;omega) (by unfold low;omega) h
  exact ⟨n,f⟩

theorem active (a : Active rank b) :
    Need Ask b ∧ ∃ u n, b=buyer u ∧ u%4≠0 ∧ Window u n := by
  have t:=Row314RelayCenters.active a
  obtain ⟨u,m,rfl⟩:=t.1
  obtain ⟨P,i,s,no⟩:=a.2
  have e : ¬AtE P u := fun g => no ((right i _).mpr g)
  obtain ⟨n,f⟩:=least e
  exact ⟨t,u,n,rfl,m,window i f ((Row314RelayCenters.budget i m).mp s) e⟩

theorem matched (f : Genuine n) (o : Origin rank b n) :
    ∃ u v, b=buyer u ∧ Window u n ∧ buyer v∈menu n ∧ u≤ v ∧
      buyer v≤ K*n ∧ ¬Q (Base rank b) (buyer v) ∧
      (v=u ∨ ¬Active rank (buyer v)) := by
  have i:=Row314FirstCut.invBase rank b
  obtain ⟨g,bad,other⟩:=Row314FirstCut.simultaneous (Row314RelayLimit.distinct cover) o f
  obtain ⟨u,m,rfl⟩:=(Row314RelayCenters.active (Row314FirstCut.active o)).1
  have p : Prior (Base rank (buyer u)) u :=
    (Row314RelayCenters.budget i m).mp (Row314FirstCut.prior _ _)
  obtain ⟨v,a,_,l,d,c⟩:=match_price i p g
  have e : ¬Q (Base rank (buyer u)) (buyer v) := fun z => d ((right i _).mp z)
  refine ⟨u,v,rfl,window i g p (fun h => bad ((right i _).mpr h)),a,l,c,e,?_⟩
  by_cases w : v=u
  · exact .inl w
  exact .inr (fun y => e (other _ y (by unfold buyer B E;omega)))

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ u n, u%4≠0 → Need Ask (buyer u) → Window u n →
        Prior ReachesOne u → AtE ReachesOne u := by
  rw [Row314RelayCenters.on_parameter]
  constructor
  · intro h u _ m d _
    exact h u m d
  intro h u m d p
  by_contra e
  obtain ⟨n,f⟩:=least e
  exact e (h u n m d (window reachesOne_shortcut_invariant f p e) p)

#print axioms pack
#print axioms pos
#print axioms terms
#print axioms fail_adj
#print axioms force
#print axioms match_price
#print axioms before
#print axioms funded
#print axioms cash
#print axioms pay
#print axioms large
#print axioms window
#print axioms least
#print axioms active
#print axioms matched
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayWindow
