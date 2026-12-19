import Collatz.Ledger.PowerTwoFiftySixthRank
import Collatz.Ledger.PowerGapThree

/-!
# An exact tail formula for all dyadic survivors

The physical ray has B = 7570 + 288·2^k n. At k=81 the two
constant terms both land on 1 in 86 steps. Their slopes have
exponents 48 and 44. Two more dyadic restrictions increase both
exponents by one. This yields an exact criterion for sufficiency
of every level, without invoking an infinite limit of ranks.
-/
namespace CollatzConjecture.PowerRayUniversal
open ThreeLowPairRank (Q)
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open ThreeHeightSixGateCertificates (Form endpoint upper)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 96000
set_option maxHeartbeats 55000000
set_option exponentiation.threshold 10000

variable {P : ℕ → Prop} {s k t n : ℕ}

def buyer (k n : ℕ) := 7570+288*2^k*n
def Ray (P : ℕ → Prop) (k : ℕ) := ∀ n, Q P (buyer k n)
def Pair (P : ℕ → Prop) (s n : ℕ) := P (1+3^(s+4)*n) ↔ P (1+3^s*n)
def Period (P : ℕ → Prop) (s : ℕ) := ∀ n, Pair P s n

theorem old : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Ray ReachesOne 9 := by
  simpa only [Ray,buyer,show 288*2^9=147456 by decide] using
    PowerTwoFiftySixthRank.line_iff

theorem tail (inv : Inv P) (n : ℕ) : Q P (buyer 81 n) ↔ Pair P 44 n := by
  have e:=endpoints_labels inv (f:=⟨7570,288*2^81⟩) (j:=86) (k:=n)
    (by decide +kernel) (by decide +kernel)
  rw [show endpoint ⟨7570,288*2^81⟩ 86=⟨1,3^48⟩ by decide +kernel,
    show endpoint (upper ⟨7570,288*2^81⟩) 86=⟨1,3^44⟩ by decide +kernel] at e
  exact iff_congr e.1 e.2

theorem two (inv : Inv P) (n : ℕ) : P (1+4*n) ↔ P (1+3*n) :=
  (turn inv (x:=1+4*n) (y:=2*(1+3*n)) (by omega) (by omega)).trans (halves inv _)

theorem transport (inv : Inv P) (t n : ℕ) : P (1+4^t*n) ↔ P (1+3^t*n) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [show 4^(t+1)*n=4*(4^t*n) by ring,two inv,
        show 3*(4^t*n)=4^t*(3*n) by ring,ih,show 3^t*(3*n)=3^(t+1)*n by ring]

theorem advance (inv : Inv P) (s t n : ℕ) :
    P (1+3^s*(4^t*n)) ↔ P (1+3^(s+t)*n) := by
  rw [show 3^s*(4^t*n)=4^t*(3^s*n) by ring,transport inv,
    show 3^t*(3^s*n)=3^(s+t)*n by ring]

theorem add_two (inv : Inv P) (t n : ℕ) :
    Q P (buyer (81+2*t) n) ↔ Pair P (44+t) n := by
  have h : buyer (81+2*t) n=buyer 81 (4^t*n) := by
    unfold buyer
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    ring
  rw [h,tail inv]
  unfold Pair
  rw [advance inv,advance inv,show 44+4+t=44+t+4 by omega]

theorem full_level (inv : Inv P) (t : ℕ) :
    Ray P (81+2*t) ↔ Period P (44+t) := forall_congr' (add_two inv t)

theorem intervening (inv : Inv P) (t : ℕ) :
    Ray P (82+2*t) ↔ ∀ n, Pair P (44+t) (2*n) := by
  apply forall_congr'
  intro n
  have h : buyer (82+2*t) n=buyer (81+2*t) (2*n) := by
    unfold buyer
    rw [show 82+2*t=81+2*t+1 by omega,pow_succ]
    ring
  rw [h,add_two inv]

theorem restrict (r : Ray P k) (l : k≤t) : Ray P t := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le l
  intro n
  rw [show buyer (k+d) n=buyer k (2^d*n) by unfold buyer;rw [pow_add];ring]
  exact r _

theorem multiply (P : ℕ → Prop) (s t n : ℕ) : Pair P s (3^t*n) ↔ Pair P (s+t) n := by
  unfold Pair
  rw [show 3^(s+4)*(3^t*n)=3^(s+t+4)*n by ring,
    show 3^s*(3^t*n)=3^(s+t)*n by ring]

theorem later (h : Period P s) (l : s≤t) : Period P t := by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le l
  intro n
  exact (multiply P _ _ _).mp (h _)

theorem any_ray_iff (inv : Inv P) (K : ℕ) :
    (∃ k≥K, Ray P k) ↔ ∃ s, Period P s := by
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨44+k,(full_level inv k).mp (restrict h (by omega))⟩
  rintro ⟨s,h⟩
  exact ⟨81+2*(K+s),by omega,(full_level inv _).mpr (later h (by omega))⟩

def Changes (P : ℕ → Prop) :=
  ∀ r, ∃ s≥r, ∃ n, 0 < n ∧ n%3≠0 ∧ ¬ Pair P s n

theorem core (a : ¬ Pair P s n) :
    ∃ t≥s, ∃ m, 0 < m ∧ m%3≠0 ∧ ¬ Pair P t m := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hn : 0 < n := by
      by_contra! b
      have : n = 0 := by omega
      simp [this,Pair] at a
    by_cases b : n%3=0
    · have g : ¬ Pair P (s+1) (n/3) := by
        rw [←multiply,show 3^1*(n/3)=n by omega]
        exact a
      obtain ⟨t,u,m,v,w,x⟩:=ih (n/3) (by omega) g
      exact ⟨t,by omega,m,v,w,x⟩
    exact ⟨s,le_rfl,n,hn,b,a⟩

theorem changes_iff : Changes P ↔ ¬ ∃ s, Period P s := by
  constructor
  · rintro h ⟨s,a⟩
    obtain ⟨t,l,m,_,_,b⟩ := h s
    exact b (later a l m)
  intro h r
  have g : ¬ ∀ n, Pair P r n := fun x => h ⟨r,x⟩
  obtain ⟨n,a⟩ := not_forall.mp g
  exact core a

def Every := ∀ k, Ray ReachesOne k → (NoNontrivialCycle ∧ NoDivergentOrbit)

theorem all_levels_iff :
    Every ↔ ((∃ s, Period ReachesOne s) → (NoNontrivialCycle ∧ NoDivergentOrbit)) := by
  constructor
  · intro h e
    obtain ⟨k,_,r⟩ := (any_ray_iff invariant 0).mpr e
    exact h k r
  intro h k r
  exact h ((any_ray_iff invariant 0).mp ⟨k,Nat.zero_le k,r⟩)

theorem obstruction_iff :
    Every ↔ (¬ (NoNontrivialCycle ∧ NoDivergentOrbit) → Changes ReachesOne) := by
  rw [all_levels_iff, changes_iff]
  exact not_imp_not.symm

theorem same_minimum (k : ℕ) : Q ReachesOne (buyer k 0) := by
  have h : Q ReachesOne (buyer 81 0) := (tail invariant 0).mpr (by simp [Pair])
  simpa only [buyer,mul_zero] using h


#print axioms old
#print axioms tail
#print axioms two
#print axioms transport
#print axioms advance
#print axioms add_two
#print axioms full_level
#print axioms intervening
#print axioms restrict
#print axioms multiply
#print axioms later
#print axioms any_ray_iff
#print axioms core
#print axioms changes_iff
#print axioms all_levels_iff
#print axioms obstruction_iff
#print axioms same_minimum
end CollatzConjecture.PowerRayUniversal
