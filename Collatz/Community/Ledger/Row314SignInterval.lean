import Collatz.Community.Ledger.Row314FiveSix
import Collatz.Community.Ledger.Row314TwoSigns
import Collatz.Community.Ledger.Row314PhaseUnit
import Collatz.Community.Ledger.Row314OrbitRank

namespace CollatzConjecture.Row314SignInterval
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CriticalHead (Head head_iff)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin assigned)
open Row314PositiveFloor (Pool)
open Row314TwoSigns (Short Paid issue)
open Row314UnitCore (First minimum lift_to_unit)
open Row314Physical224 (Supply)
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open Row314OrbitSource (Orbit)
set_option maxRecDepth 78000
set_option maxHeartbeats 39000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R b n w u : ℕ}

abbrev fee := K*2^1024

def Offer (F : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {R w : ℕ}, Inv P → Pool P R → 0 < w → F*w ≤ R →
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧ (P (243*w-1) ↔ P v) ∧ (P (243*w+1) ↔ P v)

theorem supply {H : ℕ} (pool : Pool P R) (cash : K*2^807*H ≤ R) : Supply P H := by
  intro c live row lt
  apply pool c (by omega) (by omega)
  have bound := Row314TowerZero.cap_live live row ((tariff.bounded c).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)) (Nat.two_pow_pos _)
  rw [←Nat.mul_assoc K] at bound
  exact bound.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by decide +kernel)).trans_le cash)

theorem price : 2^1352 < fee ∧ fee ≤ 2^1353 ∧ fee = L*2^994 := by decide +kernel

/-- Buy the two low signs using only the original prefix of comparisons.
No divisibility assumption on the multiplier is needed. -/
theorem reduce (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (room : fee*w ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧ (P (243*w-1) ↔ P v) ∧ (P (243*w+1) ↔ P v) := by
  have cash : K*(2^856*w) ≤ R := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^856 ≤ fee)).trans room
  have cap : K*2^807*(2^217*w) ≤ R := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^807*2^217 ≤ fee)).trans room
  have span : L*(3^(17+1)*w) ≤ R := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : L*3^(17+1) ≤ fee)).trans room
  have stock := supply pool cap
  obtain ⟨a,d⟩ := Row314FiveSix.seventeen inv stock wp le_rfl
  obtain ⟨v,_,p,u,l,_,left,_,right⟩ :=
    Row314PhaseUnit.reduce inv pool wp cash (by decide : 17 ≤ 17) span
  refine ⟨v,p,u,l,a.trans left,?_⟩
  rw [Nat.add_comm (243*w)]
  exact d.trans right

variable {F : ℕ}

theorem pay (give : Offer F) (inv : Inv P) (pool : Pool P R) (short : Short n w)
    (room : F*w ≤ R) : Paid P n w := by
  obtain ⟨v,p,u,l,m,h⟩ := give inv pool short.1 room
  have := short.2.1
  exact ⟨v,⟨p,u,by omega⟩,m,h⟩

/-- The lower bound on the parameter is exact at the caller. -/
def Window (F b n w : ℕ) : Prop :=
  Short n w ∧ old b < F*w ∧ (Orbit n (243*w-1) ∨ Orbit n (243*w+1))

theorem forced (give : Offer F) (inv : Inv P) (pool : Pool P R) (f : First P n) :
    ∃ w, Short n w ∧ R < F*w ∧ (Orbit n (243*w-1) ∨ Orbit n (243*w+1)) := by
  obtain ⟨w,s,hit⟩ := issue (show Row314UnitSingle.Root n from ⟨f.large,f.unit,f.clean inv⟩)
  refine ⟨w,s,lt_of_not_ge (fun h => ?_),hit⟩
  obtain ⟨v,⟨p,u,l⟩,m,r⟩ := pay give inv pool s h
  have a := f.prior v p u l
  rcases hit with e|e
  · exact f.differs ((e.labels inv).trans (m.trans a))
  exact f.differs ((e.labels inv).trans (r.trans a))

theorem window (give : Offer F) (q : Origin old b n) : ∃ w, Window F b n w := by
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact forced (R:=old b) give inv low f

theorem bound (h : Short n w) (lo : R < F*w) : 7*R < 6*(F*n) := by
  have a := Nat.mul_lt_mul_of_pos_left lo (by decide : 0 < 7)
  have d := Nat.mul_lt_mul_of_pos_left h.2.1 (show 0 < F by
    by_contra! z
    rw [show F=0 by omega,zero_mul] at lo
    omega)
  rw [Nat.mul_left_comm 7] at a
  rw [Nat.mul_left_comm F 6] at d
  exact a.trans d

theorem necessary (give : Offer F) (q : Origin old b n) : 7*old b < 6*(F*n) := by
  obtain ⟨_,s,l,_⟩ := window give q
  exact bound s l

theorem unmarked (give : Offer F) {T : ℕ} (value : F=L*T) (q : Origin old b n) (eq : old b=L*b) : 7*b < 6*(T*n) := by
  have h := necessary give q
  rw [eq,value,Nat.mul_assoc L,Nat.mul_left_comm 7,Nat.mul_left_comm 6] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem interval (give : Offer F) (inv : Inv P) (pool : Pool P R) (p : 0 < u) (unit : u%3≠0)
    (cap : 6*(F*u) ≤ 7*R) : P u ↔ P 1 := by
  by_contra no
  obtain ⟨z,le,f⟩ := minimum p unit no
  obtain ⟨_,s,l,_⟩ := forced give inv pool f
  exact (bound s l).not_ge ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)).trans cap)

theorem all_inputs (give : Offer F) (inv : Inv P) (pool : Pool P R) (p : 0 < u)
    (cap : 3*(F*(3*u+1)) ≤ 7*R) : P u ↔ P 1 := by
  obtain ⟨z,q,v,l,e⟩ := lift_to_unit inv p
  apply e.trans
  apply interval give inv pool q v
  rw [show 6*(F*z) = 3*(F*(2*z)) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)).trans cap

theorem open_steps_iff (give : Offer F) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h n w, Head h → Origin old (parent h) n → Window F (parent h) n w → False) := by
  rw [head_iff]
  constructor
  · intro clear h n _ head q _
    obtain ⟨_,link,_⟩ := q
    exact clear h head link.active
  intro clear h head act
  obtain ⟨n,q,_⟩ := assigned act
  obtain ⟨w,s⟩ := window give q
  exact clear h n w head q s

theorem base : Offer fee := by
  intro P M w i s p l
  exact reduce i s p l

theorem unmarked_bound (q : Origin old b n) (eq : old b=L*b) :
    7*b < 6*(2^994*n) := unmarked base price.2.2 q eq

#print axioms supply
#print axioms base
#print axioms unmarked_bound
#print axioms price
#print axioms reduce
#print axioms pay
#print axioms forced
#print axioms window
#print axioms bound
#print axioms necessary
#print axioms unmarked
#print axioms interval
#print axioms all_inputs
#print axioms open_steps_iff
end CollatzConjecture.Row314SignInterval
