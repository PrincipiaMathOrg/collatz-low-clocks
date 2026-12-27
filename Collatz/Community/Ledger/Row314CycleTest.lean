import Collatz.Community.Ledger.Row314CycleBlock
import Collatz.Community.Ledger.Row314CycleDeck
import Collatz.Community.Ledger.Row314CycleBridge
import Collatz.Community.Ledger.Row314SmallCycles

namespace CollatzConjecture.Row314CycleCover
open ThreeHeightSixGateCertificates (Form value)
open Row314PositiveFloor (Pool)
open Row314CriticalOriginal (L)
open Row314CriticalTransfer (Inv)
open Row314SmallCycles (Dip no_dip)
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

def Pay (x : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {R : ℕ}, Inv P → Pool P R → L*(136*x) ≤ R → Dip P 5 x

def input (k r : ℕ) : Form := ⟨2^138*r-1,2^138*k⟩

def Chart (k r : ℕ) : Prop := ∀ t, Pay (2^138*(r+k*t)-1)
variable {b n k r t x : ℕ}

theorem form_eq (q r k t : ℕ) (p : 1 ≤ q*r) :
    q*(r+k*t)-1=value ⟨q*r-1,q*k⟩ t := by
  change q*(r+k*t)-1=q*r-1+q*k*t
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem expand (k r t : ℕ) (h : 0<r) :
    2^138*(r+k*t)-1=value (input k r) t :=
  form_eq _ _ _ _ (Nat.mul_pos (Nat.two_pow_pos _) h)

theorem trits (F : ℕ → Prop) (a : ∀ t, F (r+3*k*t)) (d : ∀ t, F (r+k+3*k*t))
    (e : ∀ t, F (r+2*k+3*k*t)) (t : ℕ) : F (r+k*t) := by
  have step (j s : ℕ) (eq : t=j+3*s) : r+k*t=r+j*k+3*k*s := by rw [eq];ring
  rcases (show t=0+3*(t/3) ∨ t=1+3*(t/3) ∨ t=2+3*(t/3) by omega) with l|l|l
  · rw [step _ _ l,zero_mul,add_zero]
    exact a (t/3)
  · rw [step _ _ l,one_mul]
    exact d (t/3)
  rw [step _ _ l]
  exact e (t/3)

theorem combine (_ : 0 < r) (a : Chart (3*k) r) (d : Chart (3*k) (r+k))
    (e : Chart (3*k) (r+2*k)) : Chart k r :=
  trits (k:=k) (r:=r) (fun z => Pay (2^138*z-1)) a d e

inductive Tree where
  | leaf (i : ℕ)
  | fork (l m h : Tree)

abbrev Test := ℕ → ℕ → ℕ → Bool

def Good (f : Test) : Prop :=
  ∀ {k r i}, 0 < r → f k r i=true → Chart k r

def visit (f : Test) : Tree → ℕ → ℕ → Bool
  | .leaf code, k, r => f k r code
  | .fork l m h, k, r =>
      (visit f l (3*k) r && visit f m (3*k) (r+k)) && visit f h (3*k) (r+2*k)

theorem certify {f : Test} (sound : Good f) (tree : Tree) (p : 0 < r)
    (ok : visit f tree k r=true) : Chart k r := by
  induction tree generalizing k r with
  | leaf i => exact sound p (show f k r i=true from ok)
  | fork l m h il im ih =>
    simp only [visit,Bool.and_eq_true] at ok
    apply combine p
    · exact il p ok.1.1
    · exact im (by omega : 0 < r+k) ok.1.2
    exact ih (by omega : 0 < r+2*k) ok.2

theorem at_residue (q : ℕ) (m : q%3=1) (res : x%3=1) (dv : q ∣ x+1) :
    ∃ t, x=q*(2+3*t)-1 := by
  obtain ⟨w,e⟩ := dv
  have u : (x+1)%3=2 := by omega
  rw [e,Nat.mul_mod,m,one_mul,Nat.mod_mod] at u
  refine ⟨w/3,?_⟩
  rw [show 2+3*(w/3)=w by omega,←e,Nat.add_sub_cancel]

theorem apply_chart (c : Chart 3 2) (res : x%3=1) (dv : 2^138 ∣ x+1) : Pay x := by
  obtain ⟨t,e⟩ := at_residue (2^138) (by decide +kernel) res dv
  rw [e]
  exact c t

#print axioms expand
#print axioms combine
#print axioms certify
#print axioms apply_chart
end CollatzConjecture.Row314CycleCover

namespace CollatzConjecture.Row314CycleTest
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314PositiveFloor (Pool Ticket cheap)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314CycleCover (Chart Good Test Pay input)
open Row314CycleDeck (Permit Deck)
open Row314CycleBlock (Match labels)
open Row314FloorTable (sub)
open Row314SmallCycles (Dip dipC)
open Row314UnitCore (lift_to_unit)
open ThreeLowPairRank (Q)
set_option maxRecDepth 88000
set_option maxHeartbeats 61000000
set_option exponentiation.threshold 8192

def End (x y : Form) : Prop :=
  0 < y.constant ∧
    ((5*(3*y.constant+1) < 2*x.constant ∧ 15*y.slope ≤ 2*x.slope) ∨
     ((y.constant+5)%2^86=0 ∧ y.slope%2^86=0 ∧
       y.constant ≤ 136*x.constant ∧ y.slope ≤ 136*x.slope) ∨
     ((y.constant+17)%2^75=0 ∧ y.slope%2^75=0 ∧
       y.constant+17 ≤ 967*x.constant ∧ y.slope ≤ 967*x.slope))

instance (x y : Form) : Decidable (End x y) := by unfold End;infer_instance

def TestAt (x z y c : Form) (back : Bool) (j i k l : ℕ) : Prop :=
  0 < c.constant ∧ c.constant < 2^30*(136*x.constant) ∧ c.slope ≤ 2^30*(136*x.slope) ∧
  Match z (if back then upper c else c) j i ∧
  Match y (if back then c else upper c) k l

instance (x z y c : Form) (back : Bool) (j i k l : ℕ) : Decidable (TestAt x z y c back j i k l) := by
  unfold TestAt;infer_instance

variable {x z y c : Form} {back : Bool} {j i k l n R : ℕ} {P : ℕ → Prop}

theorem extend_dvd {a m : ℕ} (h : (y.constant+a)%m=0) (s : y.slope%m=0) :
    m ∣ value y n + a := by
  rw [value,Nat.add_right_comm]
  exact dvd_add (Nat.dvd_of_mod_eq_zero h)
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero s) _)

theorem finish (inv : Inv P) (pool : Pool P R) (fit : L*(136*value x n) ≤ R)
    (ok : End x y) (hit : P (value x n) ↔ P (value y n)) :
    Dip P 5 (value x n) := by
  obtain ⟨p,h⟩ := ok
  rcases h with ⟨a,s⟩|⟨a,s,b,d⟩|⟨a,s,b,d⟩
  · have bound := Nat.mul_le_mul_right n s
    have l : 5*(3*value y n+1) < 2*value x n := by
      simp only [value,Nat.mul_assoc] at bound ⊢
      omega
    obtain ⟨u,r,v,small,e⟩ := lift_to_unit inv (show 0 < value y n by unfold value;omega)
    exact ⟨u,r,by omega,v,hit.trans e⟩
  · have bound := Nat.mul_le_mul_right n d
    have l : value y n ≤ 136*value x n := by
      simp only [value,Nat.mul_assoc] at bound ⊢
      omega
    have cash := (Nat.mul_le_mul_left L l).trans fit
    obtain ⟨u,r,w,v,e⟩ := dipC (x:=value y n) inv pool (by rw [one_mul];exact cash)
      (extend_dvd (n:=n) (y:=y) a s)
    exact ⟨u,r,by omega,v,hit.trans e⟩
  have bound := Nat.mul_le_mul_right n d
  have l : value y n+17 ≤ 967*value x n := by
    simp only [value,Nat.mul_assoc] at bound ⊢
    omega
  obtain ⟨u,r,w,v,e⟩ := Row314CycleBridge.dip (x:=value y n) inv pool fit
    (by omega) (extend_dvd (n:=n) (y:=y) a s)
  exact ⟨u,r,by omega,v,hit.trans e⟩

theorem single (inv : Inv P) (pool : Pool P R) (fit : L*(136*value x n) ≤ R)
    (ok : TestAt x z y c back j i k l) (admitC : Ticket (value c n)) :
    P (value z n) ↔ P (value y n) := by
  obtain ⟨cp,cl,sl,m,g⟩ := ok
  have low : value c n < 2^30*(136*value x n) := by
    unfold value
    rw [Nat.mul_add 136,Nat.mul_add (2^30),←Nat.mul_assoc 136 x.slope n,
      ←Nat.mul_assoc (2^30) (136*x.slope) n]
    exact Nat.add_lt_add_of_lt_of_le cl (Nat.mul_le_mul_right n sl)
  have q := cheap pool admitC low fit
  unfold Q at q
  rw [←upper_value c n cp] at q
  have e := labels inv m n
  have f := labels inv g n
  cases back
  · exact e.trans (q.trans f.symm)
  exact e.trans (q.symm.trans f.symm)

/-- The first substitution divides by k. A second substitution may
use just the first few trits. All constants, slopes, clocks and prices
are checked again after decoding. -/
def param (k r q code : ℕ) : Form :=
  let m := 2^((code/2^43)%256)
  ⟨(m*r-(code/2^67)%2^36)/q,m*(k/q)⟩

def target (k r code : ℕ) : Form :=
  let m := 2^((code/2^51)%256)*3^((code/2^64)%8)
  ⟨m*r-(code/2^59)%32,m*k⟩

def stage (d : Deck) (k r q code : ℕ) (z : Form) : Prop :=
  TestAt (input k r) z (target k r code) (sub (d (code%1024)).form (param k r q code))
    (decide ((code/1024)%2=1)) ((code/2^11)%256) ((code/2^19)%256)
    ((code/2^27)%256) ((code/2^35)%256)

instance (d : Deck) (k r q code : ℕ) (z : Form) : Decidable (stage d k r q code z) := by
  unfold stage;infer_instance

theorem step (d : Deck) {k r q code : ℕ} (inv : Inv P) (pool : Pool P R)
    (fit : L*(136*value (input k r) n) ≤ R) (ok : stage d k r q code z) :
    P (value z n) ↔ P (value (target k r code) n) :=
  single inv pool fit ok (Row314CycleDeck.paid d _ _ n)

def run (d : Deck) (k r code : ℕ) : Prop :=
  stage d k r k code (input k r) ∧
    if code/2^103=0 then End (input k r) (target k r code)
    else stage d k r (3^((code/2^206)%8)) (code/2^103) (target k r code) ∧
      End (input k r) (target k r (code/2^103))

instance (d : Deck) (k r code : ℕ) : Decidable (run d k r code) := by
  unfold run;infer_instance

def test (d : Deck) : Test := fun k r code => decide (run d k r code)

theorem sound (d : Deck) : Good (test d) := by
  intro k r code p h t
  rw [Row314CycleCover.expand k r t p]
  intro P R inv pool fit
  have ok : run d k r code := of_decide_eq_true h
  obtain ⟨first,more⟩ := ok
  have hit := step d inv pool fit first
  split at more
  · exact finish inv pool fit more hit
  exact finish inv pool fit more.2 (hit.trans (step d inv pool fit more.1))

#print axioms extend_dvd
#print axioms finish
#print axioms single
#print axioms step
#print axioms sound
end CollatzConjecture.Row314CycleTest
