import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314PrimeLimit
open Row314PositiveFloor (Pool Ticket cheap at_center)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314UnitCore (Smaller First)
open Row314OrbitRank (Origin)
open Row314Ray40Price (buyer)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
set_option maxRecDepth 70000
set_option maxHeartbeats 34000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {n b M g s u : ℕ}

theorem ticket43 (u : ℕ) : Ticket (9665136946+2^99*(9*u)) := by
  change Ticket (9665136946+633825300114114700748351602688*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
    Row314JointInterior.b41472_100[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (9665136946+633825300114114700748351602688*(9*u))%603979776=1209420082%603979776
  omega

theorem ticket52 (u : ℕ) : Ticket (498520882+2^109*(9*u)) := by
  change Ticket (498520882+649037107316853453566312041152512*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (498520882+649037107316853453566312041152512*(9*u))%38654705664=39153226546%38654705664
  omega

theorem side (inv : Inv P) (s u : ℕ) :
    P (1+2*3^s*u) ↔ P (2+3^(s+1)*u) := by
  have d : (1+2*3^s*u)%2=1 := by rw [Nat.mul_assoc];omega
  have eq : shortcutStep (1+2*3^s*u)=2+3^(s+1)*u := by
    rw [OneFamilyRetainedSource.step_odd d,pow_succ]
    rw [show 3*(1+2*3^s*u)+1=2*(2+3^s*3*u) by ring]
    omega
  simpa only [eq] using inv (1+2*3^s*u)

theorem transfer43 (inv : Inv P) (funds : Pool P M) (pos : 0 < u)
    (fit : L*(9*(1+2*3^43*u)) ≤ M) :
    P (1+2*3^43*u) ↔ P (1+3^41*u) := by
  have price := cheap funds (ticket43 u) (by norm_num <;> omega) fit
  have h := at_center inv (9*u) 9665136946 99 1 39 2 42 (by decide +kernel) price
  rw [show 3^39*(9*u)=3^41*u by ring,show 3^42*(9*u)=3^(43+1)*u by ring] at h
  exact (side inv 43 u).trans h.symm

theorem transfer52 (inv : Inv P) (funds : Pool P M) (pos : 0 < u)
    (fit : L*(1+2*3^52*u) ≤ M) :
    P (1+2*3^52*u) ↔ P (2+3^46*u) := by
  have price := cheap funds (ticket52 u) (by norm_num <;> omega) fit
  have h := at_center inv (9*u) 498520882 109 2 44 2 51 (by decide +kernel) price
  rw [show 3^44*(9*u)=3^46*u by ring,show 3^51*(9*u)=3^(52+1)*u by ring] at h
  exact (side inv 52 u).trans h.symm

theorem shape (q : Origin old b n) (h : 3^s ∣ n-1) : ∃ u, 0 < u ∧ n=1+2*3^s*u := by
  have hp := q.root.1
  have odd : n%2=1 := by
    rcases Row314UnitSingle.positions q.root with e|e|e|e|e|e <;> omega
  obtain ⟨w,eq⟩ := h
  have m (k : ℕ) : (3^k)%2=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  have even : (3^s*w)%2=0 := by rw [← eq];omega
  rw [Nat.mul_mod,m,one_mul,Nat.mod_mod] at even
  have pos : 0 < w := by
    by_contra! no
    rw [show w=0 by omega,Nat.mul_zero] at eq
    omega
  refine ⟨w/2,by omega,?_⟩
  rw [show 2*3^s*(w/2)=3^s*(2*(w/2)) by ring,show 2*(w/2)=w by omega]
  omega

theorem bound43 (q : Origin old b n) (le : L*(9*n) ≤ old b) : ¬3^43 ∣ n-1 := by
  intro h
  obtain ⟨u,p,rfl⟩ := shape q h
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact f.differs ((transfer43 inv low p le).trans
    (f.prior (1+3^41*u) (by omega) (by norm_num <;> omega) (by norm_num <;> omega)))

theorem bound52 (q : Origin old b n) (le : L*n ≤ old b) : ¬3^52 ∣ n-1 := by
  intro h
  obtain ⟨u,p,rfl⟩ := shape q h
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact f.differs ((transfer52 inv low p le).trans
    (f.prior (2+3^46*u) (by omega) (by norm_num <;> omega) (by norm_num <;> omega)))

theorem listed (q : Origin old b n) (w : Row314UnitContacts.Near b g)
    (price : old b=L*b) (gp : 0 < g) : ¬3^52 ∣ n-1 ∧ (9 ≤ g → ¬3^43 ∣ n-1) := by
  obtain ⟨P,inv,low,bad,f⟩ := q.obstruction
  obtain ⟨x,y,⟨xp,r,l⟩,⟨yp,v,k⟩,eq⟩ := w
  have room (e : ℕ) (le : e ≤ g) : e*n < b := by
    by_contra! no
    have a := no.trans (Nat.mul_le_mul_right n le)
    have lx : x < n := lt_of_not_ge (fun u => (not_le_of_gt l) (a.trans (Nat.mul_le_mul_left g u)))
    have ly : y < n := lt_of_not_ge (fun u => (not_le_of_gt k) (a.trans (Nat.mul_le_mul_left g u)))
    exact bad ((eq P inv low).mpr ((f.prior x xp r lx).trans (f.prior y yp v ly).symm))
  constructor
  · apply bound52 q
    rw [price]
    apply Nat.mul_le_mul_left
    have := room 1 gp
    omega
  intro enough
  apply bound43 q
  rw [price]
  exact Nat.mul_le_mul_left _ (room 9 enough).le

theorem on29 {t : ℕ} (q : Origin old (B t) n) : ¬3^43 ∣ n-1 :=
  (listed q (Row314UnitContacts.near29 t) (Row314UnitContacts.price29 t) (by decide)).2 (by decide)

theorem on40 {t : ℕ} (q : Origin old (buyer t) n) : ¬3^43 ∣ n-1 :=
  (listed q (Row314UnitContacts.near40 t) (original_buyer t) (by decide)).2 (by decide)

#print axioms transfer43
#print axioms transfer52
#print axioms bound43
#print axioms bound52
#print axioms listed
#print axioms on29
#print axioms on40
end CollatzConjecture.Row314PrimeLimit
