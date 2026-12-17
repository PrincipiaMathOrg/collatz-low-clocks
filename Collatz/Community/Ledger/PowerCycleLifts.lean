import Collatz.Community.Ledger.PowerCycleBudget

/-!
# Extending each completed pair of ordinary orbits to a full progression

The two centers may reach different phases at different times. Their
slope exponents are independent. The coefficient of the buyer may contain
arbitrary additional powers of two or three.
-/
namespace CollatzConjecture.PowerCycleLifts
open Function
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314PositiveFloor (Pool line)
open Row314CommonRank (Below)
open PowerCycleBudget (Zone Contact)
open Row314ResidualBuyerRank (rank Source)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c i j k p q a r w B s x y : ℕ}

def Ready (c k : ℕ) := shortcutStep^[k] c=1 ∨ shortcutStep^[k] c=2

theorem stable (hit : Ready c i) (le : i ≤ k) : Ready c k := by
  induction k, le using Nat.le_induction with
  | base => exact hit
  | succ n _ ih =>
    unfold Ready
    rw [iterate_succ_apply']
    rcases ih with h|h
    · rw [h]
      exact .inr (by decide)
    rw [h]
    exact .inl (by decide)

def pair (c k : ℕ) := Ready c k ∧ Ready (9*c-1) k

theorem combine (l : Ready c i) (u : Ready (9*c-1) j) : pair c (max i j) :=
  ⟨stable l (le_max_left ..),stable u (le_max_right ..)⟩

theorem factors (pos : 0 < c) (done : pair c k) :
    shortcutSlope k c ≤ 2*2^k ∧ shortcutSlope k (9*c-1)*9 ≤ 3*2^k := by
  have raw {n : ℕ} (hit : Ready n k) : shortcutSlope k n*n ≤ 2^k*2 :=
    (shortcutSlope_mul_le_shortcutIterate k n).trans
      (Nat.mul_le_mul_left _ (by unfold Ready at hit;omega))
  have l:=(Nat.mul_le_mul_left (shortcutSlope k c) pos).trans (raw done.1)
  have u:=(Nat.mul_le_mul_left (shortcutSlope k (9*c-1))
    (show 8 ≤ 9*c-1 by omega)).trans (raw done.2)
  omega

/-- Both displacements can have arbitrary powers beyond their common part. -/
theorem zone (done : Ready c k)
    (depth : 81 ≤ a+2*(shortcutOddCount k c+r))
    (room : shortcutSlope k c*(2^a*(3^r*w)) ≤ 88*B) :
    Zone B w (shortcutStep^[k] c+shortcutSlope k c*(2^a*(3^r*w))) := by
  have h : shortcutSlope k c*(2^a*(3^r*w))=2^a*(3^(shortcutOddCount k c+r)*w) := by
    rw [shortcutSlope_eq_three_pow,pow_add]
    ring
  rw [h] at room ⊢
  rcases done with e|e
  · rw [e]
    exact .atOne _ _ (by omega) room
  rw [e]
  exact .atTwo _ _ depth (by omega)

theorem contact (pos : 0 < c) (done : pair c k)
    (e : b=c+2^k*(2^a*(3^r*w))) (wp : 0 < w)
    (depth1 : 81 ≤ a+2*(shortcutOddCount k c+r))
    (depth2 : 81 ≤ a+2*(shortcutOddCount k (9*c-1)+(r+2)))
    (turn : 3^43*w ≤ B) (pay : L*B ≤ old b)
    (left : shortcutSlope k c*(2^a*(3^r*w)) ≤ 88*B)
    (right : shortcutSlope k (9*c-1)*(2^a*(3^(r+2)*w)) ≤ 88*B) :
    Contact b := by
  refine ⟨B,w,shortcutStep^[k] b,shortcutStep^[k] (9*b-1),pay,wp,turn,
    Row314FundedBasin.of_meets ⟨k,0,rfl⟩,Row314FundedBasin.of_meets ⟨k,0,rfl⟩,?_,?_⟩
  · rw [e,shortcutIterate_add_pow]
    exact zone done.1 depth1 left
  have eq : 9*b-1=9*c-1+2^k*(2^a*(3^(r+2)*w)) := by
    rw [e,pow_add,show 2^k*(2^a*(3^r*3^2*w))=9*(2^k*(2^a*(3^r*w))) by ring]
    omega
  rw [eq,shortcutIterate_add_pow]
  exact zone done.2 depth2 right

theorem room (pos : 0 < c) (done : pair c k) (a r w : ℕ) :
    shortcutSlope k c*(2^a*(3^r*w)) ≤ 3*(2^k*(2^a*(3^r*w))) ∧
    shortcutSlope k (9*c-1)*(2^a*(3^(r+2)*w)) ≤ 3*(2^k*(2^a*(3^r*w))) := by
  obtain ⟨l,u⟩:=factors pos done
  constructor
  · rw [← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_add,show 2^a*(3^r*3^2*w)=9*(2^a*(3^r*w)) by ring,
    ← Nat.mul_assoc,← Nat.mul_assoc 3]
  exact Nat.mul_le_mul_right _ u

/-- This form often needs no additional digits. Use the actual two odd counts. -/
theorem full (pos : 0 < c) (done : pair c k)
    (e : b=c+2^k*(2^a*(3^r*w))) (wp : 0 < w)
    (depth1 : 81 ≤ a+2*(shortcutOddCount k c+r))
    (depth2 : 81 ≤ a+2*(shortcutOddCount k (9*c-1)+(r+2)))
    (turn : 3^43*w ≤ b) (fee : L*b ≤ old b) :
    Contact b := by
  obtain ⟨l,u⟩:=room pos done a r w
  exact contact pos done e wp depth1 depth2 turn fee (by omega) (by omega)

theorem full_binary (pos : 0 < c) (done : pair c k)
    (wp : 0 < w) (e : b=c+2^(k+81)*w) (fee : L*b ≤ old b) : Contact b := by
  have f : b=c+2^k*(2^81*(3^0*w)) := by rw [e,pow_add,Nat.mul_assoc];simp
  have turn : 3^43*w ≤ b := by
    have big:=Nat.mul_le_mul_right w
      ((by decide : (3:ℕ)^43 ≤ 2^81).trans
        (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega : 81 ≤ k+81)))
    omega
  exact full pos done f wp (by omega) (by omega) turn fee

/-- Ternary refinement at the original clock on the full-price part. -/
theorem full_ternary (pos : 0 < c) (done : pair c k)
    (wp : 0 < w) (e : b=c+2^k*(3^43*w)) (fee : L*b ≤ old b) : Contact b := by
  have f : b=c+2^k*(2^0*(3^43*w)) := by simpa using e
  have turn : 3^43*w ≤ b := by
    have big:=Nat.le_mul_of_pos_left (3^43*w) (Nat.two_pow_pos k)
    omega
  exact full pos done f wp (by omega) (by omega) turn fee

theorem center (inv : Inv P) (done : pair c k) : Q P c := by
  have rel {n : ℕ} (hit : Ready n k) : P n ↔ P 1 := by
    apply (line inv k n).trans
    rcases hit with e|e
    · rw [e]
    rw [e]
    have base:=inv 1
    rw [show shortcutStep 1=2 by decide] at base
    exact base.symm
  exact (rel done.1).trans (rel done.2).symm

theorem binary (inv : Inv P) (pos : 0 < c)
    (l : Ready c i) (u : Ready (9*c-1) j)
    (e : b=c+2^(max i j+81)*w) (fee : L*b ≤ old b) :
    Below rank P b → Q P b := by
  by_cases wp : 0 < w
  · exact PowerCycleBudget.at_rank inv (full_binary pos (combine l u) wp e fee)
  rw [show b=c by rw [e,show w=0 by omega];simp]
  exact fun _ => center inv (combine l u)

/-- Both phases change 4 to 3 with the same two shortcut operations. -/
theorem laps {d : ℕ} (phase : d=1 ∨ d=2) (s x : ℕ) :
    shortcutStep^[2*s] (d+4^s*x)=d+3^s*x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,Nat.mul_assoc]
    have step : shortcutStep^[2] (d+4*(4^s*x))=d+3*(4^s*x) := by
      have h:=shortcutIterate_add_pow 2 d (4^s*x)
      have e : shortcutStep^[2] d=d ∧ shortcutSlope 2 d=3 := by
        rcases phase with rfl|rfl <;> decide
      rw [e.1,e.2] at h
      exact h
    rw [show 4^s*(4*x)=4*(4^s*x) by ring,step,
      show 3*(4^s*x)=4^s*(3*x) by ring,ih,pow_succ,Nat.mul_assoc]

theorem orbit (done : Ready c k) (s u : ℕ) :
    shortcutStep^[2*s+k] (c+2^k*(4^s*u)) =
      shortcutStep^[k] c+shortcutSlope k c*(3^s*u) := by
  rw [iterate_add_apply,shortcutIterate_add_pow,Nat.mul_left_comm (shortcutSlope k c),
    laps done,Nat.mul_left_comm (3^s)]

theorem reduce (inv : Inv P) (pos : 0 < c) (done : pair c k) (s u : ℕ) :
    Q P (c+2^k*(4^s*u)) ↔ Q P (c+2^k*(3^s*u)) := by
  have same {d : ℕ} (phase : Ready d k) (v : ℕ) :
      P (d+2^k*(4^s*v)) ↔ P (d+2^k*(3^s*v)) := by
    have f:=line inv (2*s+k) (d+2^k*(4^s*v))
    have g:=line inv k (d+2^k*(3^s*v))
    rw [orbit phase] at f
    rw [shortcutIterate_add_pow] at g
    exact f.trans g.symm
  have add (n : ℕ) : 9*(c+2^k*(n*u))-1=9*c-1+2^k*(n*(9*u)) := by
    rw [show 2^k*(n*(9*u))=9*(2^k*(n*u)) by ring]
    omega
  unfold Q
  rw [add,add]
  exact iff_congr (same done.1 u) (same done.2 (9*u))

/-- The fee is charged at the actual buyer after any number of extra laps. -/
theorem lifted (pos : 0 < c) (done : pair c k) (wp : 0 < w)
    (e : b=c+2^k*(4^s*w)) (deep : 43 ≤ s)
    (turn : 3^43*w ≤ B) (pay : L*B ≤ old b)
    (bound : 3*(2^k*(3^s*w)) ≤ 88*B) : Contact b := by
  have eq : 9*b-1=9*c-1+2^k*(4^s*(9*w)) := by
    rw [e,show 2^k*(4^s*(9*w))=9*(2^k*(4^s*w)) by ring]
    omega
  obtain ⟨l,u⟩:=room pos done 0 s w
  simp only [pow_zero,one_mul] at l u
  refine ⟨B,w,shortcutStep^[2*s+k] b,shortcutStep^[2*s+k] (9*b-1),pay,wp,turn,
    Row314FundedBasin.of_meets ⟨2*s+k,0,rfl⟩,Row314FundedBasin.of_meets ⟨2*s+k,0,rfl⟩,?_,?_⟩
  · rw [e,orbit done.1]
    simpa only [pow_zero,one_mul] using
      zone (a:=0) (r:=s) (w:=w) (B:=B) done.1 (by omega)
        (by simp only [pow_zero,one_mul];exact l.trans bound)
  rw [eq,orbit done.2,show 3^s*(9*w)=3^(s+2)*w by rw [pow_add];ring]
  simpa only [pow_zero,one_mul] using
    zone (a:=0) (r:=s+2) (w:=w) (B:=B) done.2 (by omega)
      (by simp only [pow_zero,one_mul];exact u.trans bound)

theorem fee_arithmetic : L*3^851 ≤ 4^854 := by decide +kernel

theorem cheap_contact (pos : 0 < c) (done : pair c k) (wp : 0 < w)
    (e : b=c+2^(k+1708)*w) (fee : b ≤ old b) : Contact b := by
  have q : b=c+2^k*(4^854*w) := by
    rw [e,pow_add,show (2:ℕ)^1708=4^854 by decide +kernel,Nat.mul_assoc]
  let C:=2^k*(3^851*w)
  have turn : 3^43*w ≤ C :=
    (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (by decide : 43 ≤ 851))).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have pay : L*C ≤ old b := by
    calc
      L*C = 2^k*((L*3^851)*w) := by unfold C;ac_rfl
      _ ≤ 2^k*(4^854*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w fee_arithmetic)
      _ ≤ b := by omega
      _ ≤ old b := fee
  have bound : 3*(2^k*(3^854*w)) ≤ 88*C := by
    rw [show (3:ℕ)^854=3^3*3^851 by decide +kernel]
    calc
      _ = 81*C := by unfold C;ring
      _ ≤ 88*C := Nat.mul_le_mul_right _ (by decide)
  exact lifted pos done wp q (by decide) turn pay bound

theorem any_price (inv : Inv P) (pos : 0 < c) (l : Ready c i) (u : Ready (9*c-1) j)
    (e : b=c+2^(max i j+1708)*w) (one : b%576=82) :
    Below rank P b → Q P b := by
  by_cases wp : 0 < w
  · have fee : b ≤ old b := Row314BatchMixedPrice.physical Extra one
    exact PowerCycleBudget.at_rank inv (cheap_contact pos (combine l u) wp e fee)
  rw [show b=c by rw [e,show w=0 by omega];simp]
  exact fun _ => center inv (combine l u)

#print axioms stable
#print axioms combine
#print axioms factors
#print axioms zone
#print axioms contact
#print axioms room
#print axioms full
#print axioms full_binary
#print axioms full_ternary
#print axioms center
#print axioms binary
#print axioms laps
#print axioms orbit
#print axioms reduce
#print axioms lifted
#print axioms fee_arithmetic
#print axioms cheap_contact
#print axioms any_price
end CollatzConjecture.PowerCycleLifts
