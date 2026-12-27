import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow
import Collatz.Community.Ledger.PureOriginalInversePhysicalNow

namespace CollatzConjecture.OriginalInverseAdaptiveRootNow
open OriginalInverseWeightedPhaseNow
open PureIntegerRelayTail (a B)
open private mod6 from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 4000000

/-- Both pure arm endpoints in their original, unprepared form. -/
def g (upper : Bool) : ℕ := if upper then 2 else 0
def D (upper : Bool) : ℕ := if upper then 109 else 12
def Y (upper : Bool) (t : ℕ) : ℕ := 3^g upper*2^a t-D upper
def m0 (upper : Bool) : ℕ := if upper then 24 else 3

theorem power_mod9 (t : ℕ) : (2:ℕ)^a t ≡ 4 [MOD 9] := by
  change (2:ℕ)^a t%9=4%9
  rw [mod6,show a t%6=2 by unfold a;omega]
  decide

theorem endpoint_balance (upper : Bool) (t : ℕ) :
    Y upper t+D upper=3^g upper*2^a t := by
  have hp : (2:ℕ)^7 ≤ 2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  cases upper <;> simp [Y,D,g] <;> omega

theorem endpoint (upper : Bool) (t : ℕ) :
    Y upper t=if upper then 9*B t-1 else B t := by
  have e := endpoint_balance upper t
  have hp : (2:ℕ)^7 ≤ 2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  cases upper <;> simp [Y,D,g,B] at * <;> omega

/-- Constant small initial roots; no grade enumeration. -/
theorem baseline (upper : Bool) (r : ℕ) :
    (2:ℕ)^m0 upper*Y upper r ≡ 3^(g upper+2)-1 [MOD 3^(g upper+2)] ∧
      (2^m0 upper*Y upper r)%3 ≠ 0 := by
  have h : (2:ℕ)^a r%9=4 := power_mod9 r
  have z := Nat.mod_add_div ((2:ℕ)^a r) 9
  have bal := endpoint_balance upper r
  cases upper <;> simp [g,D,m0] at bal ⊢ <;>
    norm_num [Nat.ModEq] at ⊢ <;> omega

/-- Exact period needed to reduce the weighted-lift clock by a factor
eleven. This is a divisibility induction, not a search for an order. -/
private theorem six_period_aux (h : ℕ) :
    ∃ k : ℕ, (2:ℕ)^(6*3^h)=1+3^(h+2)*k := by
  induction h with
  | zero => exact ⟨7,by decide⟩
  | succ h ih =>
    obtain ⟨k,hk⟩ := ih
    let M := (3:ℕ)^(h+2)
    have hm : M=3*3^(h+1) := by dsimp [M];rw [show h+2=h+1+1 by omega,pow_succ];ring
    refine ⟨k+M*k^2+M*3^(h+1)*k^3,?_⟩
    have a1 : 6*(3:ℕ)^(h+1)=(6*3^h)*3 := by rw [pow_succ];ring
    have a2 : (3:ℕ)^(h+1+2)=3*M := by dsimp [M];rw [show h+1+2=h+2+1 by omega,pow_succ];ring
    rw [a1,pow_mul,hk,a2]
    change (1+M*k)^3=1+(3*M)*(k+M*k^2+M*3^(h+1)*k^3)
    rw [hm];ring

private theorem six_period (h : ℕ) :
    (2:ℕ)^(6*3^h) ≡ 1 [MOD 3^(h+2)] := by
  obtain ⟨k,hk⟩ := six_period_aux h
  rw [hk]
  change (1+3^(h+2)*k)%3^(h+2)=1%3^(h+2)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show 3^(h+2) ∣ 3^(h+2)*k from ⟨_,rfl⟩),
    Nat.add_zero,Nat.mod_mod]

/-- Given the coarse ternary depth, construct the inverse-even offset m
with its exact positive root multiplier, not a search over parity words. -/
theorem adaptive_root (upper : Bool) (q r : ℕ) :
    ∃ m R : ℕ, 0 < m ∧ 0 < R ∧ m < 6*3^(g upper+q) ∧
      2^m*Y upper r+1=3^(q+g upper+2)*R := by
  let Q := (3:ℕ)^(g upper+2)
  let P := (3:ℕ)^(q+g upper+2)
  have hQ : 0 < Q := by dsimp [Q];positivity
  have hP : 0 < P := by dsimp [P];positivity
  have hp : P=Q*3^q := by dsimp [P,Q];rw [show q+g upper+2=g upper+2+q by omega,pow_add]
  have pq : 1 ≤ (3:ℕ)^q := by
    have h : 0 < (3:ℕ)^q := by positivity
    exact h
  have hx : P-1=(Q-1)+Q*(3^q-1) := by
    have e : Q*(3^q-1)+Q=Q*3^q := calc
      _ = Q*(3^q-1)+Q*1 := by simp
      _ = Q*((3^q-1)+1) := by rw [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel pq]
    omega
  have mt : (P-1) ≡ (Q-1) [MOD Q] := by
    change (P-1)%Q=(Q-1)%Q
    rw [hx,Nat.add_mod,Nat.mod_eq_zero_of_dvd (show Q ∣ Q*(3^q-1) from ⟨_,rfl⟩),Nat.add_zero,Nat.mod_mod]
  obtain ⟨base,hu⟩ := baseline upper r
  obtain ⟨j,hj,hit⟩ := weighted_lift (g upper) q _ (P-1) hu (base.trans mt.symm)
  let ml := m0 upper+66*3^g upper*j
  let j' := (11*j)%3^q
  let m := m0 upper+6*3^g upper*j'
  have eq : 2^ml*Y upper r=(2^m0 upper*Y upper r)*2^(66*3^g upper*j) := by
    dsimp [ml];rw [pow_add];ring
  have hitL : 2^ml*Y upper r ≡ P-1 [MOD P] := by
    rw [eq]
    simpa only [P,Nat.add_comm q (g upper)] using hit
  have jlt : j'<3^q := Nat.mod_lt _ (by positivity)
  have mdecomp : ml=m+(6*3^(g upper+q))*(11*j/3^q) := by
    have h := Nat.mod_add_div (11*j) (3^q)
    have e : (6:ℕ)*3^g upper*(11*j)=6*3^g upper*(j'+3^q*(11*j/3^q)) := by
      rw [show j'+3^q*(11*j/3^q)=11*j from h]
    dsimp [ml,m]
    rw [pow_add]
    calc
      _ = m0 upper+6*3^g upper*(11*j) := by ring
      _ = m0 upper+6*3^g upper*(j'+3^q*(11*j/3^q)) := congrArg (fun k => m0 upper+k) e
      _ = _ := by ring
  have per : (2:ℕ)^(6*3^(g upper+q)) ≡ 1 [MOD P] := by
    simpa only [P,Nat.add_comm q (g upper)] using six_period (g upper+q)
  have eqmod : 2^ml*Y upper r ≡ 2^m*Y upper r [MOD P] := by
    rw [mdecomp,pow_add,pow_mul]
    have h : (2:ℕ)^m ≡ 2^m [MOD P] := Nat.ModEq.refl _
    have h' : Y upper r ≡ Y upper r [MOD P] := Nat.ModEq.refl _
    simpa only [one_pow,mul_one] using (h.mul (per.pow (11*j/3^q))).mul h'
  have hit' : (2^m*Y upper r)%P=P-1 := by
    have h : (2^m*Y upper r)%P=(P-1)%P := eqmod.symm.trans hitL
    rw [Nat.mod_eq_of_lt (show P-1 < P by omega)] at h
    exact h
  let R := 2^m*Y upper r/P+1
  have decomp := Nat.mod_add_div (2^m*Y upper r) P
  rw [hit'] at decomp
  have root : 2^m*Y upper r+1=P*R := by
    dsimp [R];rw [Nat.mul_add,mul_one];omega
  have mb : m < 6*3^(g upper+q) := by
    have mb0 : m0 upper < 6*3^g upper := by cases upper <;> decide
    have h1 : j'+1 ≤ 3^q := by omega
    have h2 := Nat.mul_le_mul_left (6*3^g upper) h1
    rw [Nat.mul_add,mul_one] at h2
    dsimp [m]
    rw [pow_add,←mul_assoc]
    omega
  refine ⟨m,R,?_,Nat.succ_pos _,mb,root⟩
  dsimp [m];cases upper <;> simp [m0]

/-- Remove the arm's fixed factor of 3 without cancelling a congruence
in the wrong modulus. This expresses the exact weighted lift target. -/
theorem root_target (upper : Bool) (q r m R : ℕ)
    (root : 2^m*Y upper r+1=3^(q+g upper+2)*R) :
    ∃ K : ℕ, 3^g upper*K+1=2^m*D upper ∧
      (2:ℕ)^(m+a r)=K+3^(q+2)*R := by
  have bal := endpoint_balance upper r
  have eq : 2^m*(Y upper r+D upper)=3^g upper*2^(m+a r) := by
    rw [bal,pow_add];ring
  rw [Nat.mul_add] at eq
  have split : (3:ℕ)^(q+g upper+2)=3^g upper*3^(q+2) := by
    rw [show q+g upper+2=g upper+(q+2) by omega,pow_add]
  rw [split] at root
  let W := (2:ℕ)^(m+a r)
  let V := (3:ℕ)^(q+2)*R
  let L := (3:ℕ)^g upper
  have e : L*W+1=L*V+2^m*D upper := by
    dsimp [L,W,V];rw [←mul_assoc];omega
  have hpos : 0 < L := by dsimp [L];positivity
  have dp : 1 ≤ (2:ℕ)^m*D upper := by
    have h : 0 < D upper := by cases upper <;> decide
    have hp : 0 < (2:ℕ)^m*D upper := Nat.mul_pos (Nat.two_pow_pos _) h
    omega
  have le : V ≤ W := by
    by_contra! hn
    have lt := Nat.mul_lt_mul_of_pos_left hn hpos
    omega
  let K := W-V
  have hk : W=K+V := by dsimp [K];omega
  refine ⟨K,?_,hk⟩
  rw [hk,Nat.mul_add] at e
  change L*K+1=2^m*D upper
  omega

#print axioms power_mod9
#print axioms endpoint
#print axioms baseline
#print axioms adaptive_root
#print axioms root_target
end CollatzConjecture.OriginalInverseAdaptiveRootNow
