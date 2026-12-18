import Collatz.Community.Ledger.SmallDepthLowerArmBarrier

namespace CollatzConjecture.SmallDepthPureSlopeBarrier
open SmallDepthLowerArmBarrier (Chart Edge Walk walk_power)

set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

/-- On the fixed dyadic tariff phase this is a lower bound for the multiplier. -/
def lowerFee (a : ℕ) : ℕ :=
  if a%288=244 then (if 2^39 ∣ 56+72*(a/288) then 60831 else 81000)
  else if a%144=91 then 81000
  else if a%288=82 then 243000 else 2097152000

def candidate (target f : ℕ × ℕ) : Prop :=
  f.1%9=1 ∧ f.2%9=0 ∧ lowerFee f.1*f.2≤81000*target.2
instance (target f : ℕ × ℕ) : Decidable (candidate target f) := by delta candidate; infer_instance

def lowerForm (s : Chart) : ℕ × ℕ := (s.a,s.slope)
def upperForm (s : Chart) : ℕ × ℕ := ((s.a+1)/9,s.slope/9)
def checkHere (b : ℕ × ℕ) (s : Chart) : Bool :=
  decide (candidate b (lowerForm s) → lowerForm s=b) &&
    decide ((s.a%9=8 ∧ 2 ≤ s.q ∧ candidate b (upperForm s)) → upperForm s=b)

def scan (b : ℕ × ℕ) (cap : ℕ) : ℕ → Chart → Bool
  | 0, s => if cap<s.p+s.q then true else checkHere b s
  | k+1, s => if cap<s.p+s.q then true else
      checkHere b s && (scan b cap k s.evenPre && (if s.oddAllowed then scan b cap k s.oddPre else true))

private theorem scan_complete {b : ℕ × ℕ} {cap fuel k : ℕ} {s t : Chart}
    (check : scan b cap fuel s=true) (h : Walk k s t) (budget : k≤fuel) (affordable : t.p+t.q≤cap) :
    checkHere b t=true := by
  have bound : ¬cap<s.p+s.q := by have := (walk_power h).2; omega
  induction fuel generalizing s k with
  | zero =>
    have : k=0 := by omega
    subst k
    change s=t at h
    subst s
    simpa only [scan,ite_eq_right bound] using check
  | succ fuel ih =>
    simp only [scan,ite_eq_right bound,Bool.and_eq_true] at check
    cases k with
    | zero => change s=t at h; subst s; exact check.1
    | succ k =>
      obtain ⟨u,first,rest⟩:=h
      have small : k≤fuel := by omega
      have ub : ¬cap<u.p+u.q := by have := (walk_power rest).2; omega
      rcases first with rfl|⟨odd,rfl⟩
      · exact ih check.2.1 rest small ub
      · exact ih (by simpa only [ite_eq_left odd] using check.2.2) rest small ub

/-- These are `z=3884+4096t` and `z=836+4096t` on the two cofactor charts. -/
def parent (i : Fin 2) : ℕ × ℕ := if i=0 then
  (4230938137196298454177939444,4461616295151514883576561664) else
  (8196819288442089461801549812,40154546656363633952189054976)

def terminal (i : Fin 2) : Chart := if i=0 then
  ⟨1261500260918414010365400920395768805435,0,82⟩ else
  ⟨2443970896233181396894066602046835186243,0,84⟩

def cap (i : Fin 2) : ℕ := if i=0 then 95 else 98

private theorem cert_zero : scan (parent 0) (cap 0) (cap 0) (terminal 0)=true := by decide +kernel
private theorem cert_one : scan (parent 1) (cap 1) (cap 1) (terminal 1)=true := by decide +kernel

theorem only_parent (i : Fin 2) {k : ℕ} {s : Chart}
    (steps : Walk k (terminal i) s) (bound : s.p+s.q≤cap i) :
    (candidate (parent i) (lowerForm s) → lowerForm s=parent i) ∧
    ((s.a%9=8 ∧ 2 ≤ s.q ∧ candidate (parent i) (upperForm s)) → upperForm s=parent i) := by
  have small : k≤cap i := by have := (walk_power steps).1; omega
  have good : scan (parent i) (cap i) (cap i) (terminal i)=true := by
    fin_cases i
    · exact cert_zero
    · exact cert_one
  have here:=scan_complete good steps small bound
  simpa only [checkHere,Bool.and_eq_true,decide_eq_true_eq] using here

#print axioms only_parent
end CollatzConjecture.SmallDepthPureSlopeBarrier
