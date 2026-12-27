import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.SuccessorExactEvenGate
import Collatz.Community.Ledger.PureCurrentIndices

namespace CollatzConjecture.CollatzFirstHitBound
open Function PureExitOdds SuccessorExactEvenGate TriplingNineStackedThree
open private label positive from Collatz.Community.Ledger.HeightThreeCurrentWallet
open private highPow parent_bounds from Collatz.Community.Ledger.PureExitSandwich

set_option exponentiation.threshold 2200
set_option maxHeartbeats 1700000

private theorem left_edge (a x : ℕ) (guard : a≤x) :
    a*(2*shortcutStep x)≤(a+1)*(3^(if Even x then 0 else 1)*x) := by
  by_cases h : Even x
  · have hx := Nat.even_iff.mp h
    have sx : 2*shortcutStep x=x := by
      unfold shortcutStep
      rw [ite_eq_left h]
      omega
    rw [sx,ite_eq_left h,pow_zero,one_mul,Nat.add_mul,one_mul]
    exact Nat.le_add_right _ _
  · have hx : x%2=1 := by rw [Nat.even_iff] at h; omega
    have sx : 2*shortcutStep x=3*x+1 := by
      unfold shortcutStep
      rw [ite_eq_right h]
      omega
    rw [sx,ite_eq_right h,pow_one,Nat.mul_add,Nat.mul_one,Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (by omega) _

/-- A lower guard on the states before the endpoint lets the integer reserve
decrease by one at each step and absorbs every odd-step additive term. -/
theorem buffered (r s x : ℕ) (guard : ∀ i<r, r+s ≤ shortcutStep^[i] x) :
    s*(2^r*shortcutStep^[r] x)≤(r+s)*(3^odds r x*x) := by
  induction r generalizing x with
  | zero => simp [odds]
  | succ r ih =>
    let a:=r+s
    let y:=shortcutStep x
    let z:=shortcutStep^[r] y
    let f:=if Even x then 0 else 1
    let p:=(3:ℕ)^odds r y
    have g0 : r+1+s≤x := by simpa only [iterate_zero_apply] using guard 0 (by omega)
    have tail : ∀ i<r, r+s ≤ shortcutStep^[i] y := by
      intro i hi
      have g := guard (i+1) (by omega)
      rw [iterate_succ_apply] at g
      exact (show r+s≤r+1+s by omega).trans g
    have he : a*(2*y)≤(a+1)*(3^f*x) :=
      left_edge a x ((show r+s≤r+1+s by omega).trans g0)
    have ht : s*(2^r*z)≤a*(p*y) := ih y tail
    rw [iterate_succ_apply,pow_succ,odds,pow_add]
    change s*((2^r*2)*z)≤(r+1+s)*((3^f*p)*x)
    calc
      _ = 2*(s*(2^r*z)) := by ring
      _ ≤ 2*(a*(p*y)) := Nat.mul_le_mul_left 2 ht
      _ = p*(a*(2*y)) := by ring
      _ ≤ p*((a+1)*(3^f*x)) := Nat.mul_le_mul_left p he
      _ = _ := by unfold a;ring

theorem twice (r x : ℕ) (guard : ∀ i<r, 2*r+1 ≤ shortcutStep^[i] x) :
    2^r*shortcutStep^[r] x≤2*(3^odds r x*x) := by
  have cap := buffered r (r+1) x (fun i hi=>
    (show r+(r+1)≤2*r+1 by omega).trans (guard i hi))
  let q:=3^odds r x*x
  have h : (r+1)*(2^r*shortcutStep^[r] x)≤(r+1)*(2*q) := calc
    _ ≤ (r+(r+1))*q := cap
    _ ≤ (2*(r+1))*q := Nat.mul_le_mul_right q (by omega)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h (by omega)

private theorem first_shrink (r x b : ℕ) (pos : 0<x)
    (room : 2^462*(2*r+1)<b)
    (power : 2^463*(3^odds r x*x)<2^r*b) :
    ∃ i≤r, 0<shortcutStep^[i] x ∧ 2^462*shortcutStep^[i] x<b := by
  by_contra failure
  have miss (i : ℕ) (hi : i≤r) (positive : 0<shortcutStep^[i] x) :
      b≤2^462*shortcutStep^[i] x := Nat.le_of_not_gt (fun hit=>failure ⟨i,hi,positive,hit⟩)
  have xp (i : ℕ) : 0<shortcutStep^[i] x := by
    have p : 0<3^odds i x*x := by positivity
    have h:=PureExitOdds.lower i x
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at h
    omega
  have guard : ∀ i<r, 2*r+1 ≤ shortcutStep^[i] x := by
    intro i hi
    have m := miss i hi.le (xp i)
    by_contra! small
    exact (Nat.not_lt_of_ge m) ((Nat.mul_le_mul_left (2^462) small.le).trans_lt room)
  have bd:=twice r x guard
  have endB : (2^462*shortcutStep^[r] x)*2^r<b*2^r := calc
    _ = (2:ℕ)^462*(2^r*shortcutStep^[r] x) := by ring
    _ ≤ 2^462*(2*(3^odds r x*x)) := Nat.mul_le_mul_left _ bd
    _ = 2^463*(3^odds r x*x) := by rw [←Nat.mul_assoc,←pow_succ]
    _ < b*2^r := power.trans_eq (Nat.mul_comm _ _)
  exact (Nat.not_lt_of_ge (miss r le_rfl (xp r))) (Nat.lt_of_mul_lt_mul_right endB)

/-- The guard can be applied with any known tariff margin and any observation
clock. This demands only a first hit somewhere through that clock. -/
theorem firstPay (t r x : ℕ) (pos : 0<x)
    (room : 2^462*(2*r+1)<MixedLateSquare.source t)
    (power : 2^463*(3^odds r x*x)<2^r*MixedLateSquare.source t) :
    ∃ i≤r, rate*ExactEvenGatePrice.last (shortcutStep^[i] x)<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  obtain ⟨i,hi,p,z⟩:=first_shrink r x (MixedLateSquare.source t) pos room power
  rw [PureCurrentIndices.shape t] at z ⊢
  exact ⟨i,hi,budget462 (PureCurrentIndices.centre t) p z⟩

theorem upperFirstPay (t r : ℕ)
    (room : 2^462*(2*r+1)<MixedLateSquare.source t)
    (clock : 29*MixedLateSquare.grade t+
      485*odds r (PureExitSandwich.U (MixedLateSquare.grade t))+306*464≤306*r) :
    ∃ i≤r, rate*ExactEvenGatePrice.last
      (shortcutStep^[i] (PureExitSandwich.U (MixedLateSquare.grade t)))<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  let k:=MixedLateSquare.grade t
  let x:=PureExitSandwich.U k
  let o:=odds r x
  have p : 0<(3:ℕ)^(7*k) := by positivity
  have bounds : 0<x ∧ x≤729*3^(7*k) := by
    unfold x PureExitSandwich.U
    rw [pow_add]
    change 0<3^(7*k)*729-17 ∧ 3^(7*k)*729-17≤729*3^(7*k)
    omega
  have lim : 2^464*3^(7*k+o)≤2^r*2^(11*k) := by
    rw [←pow_add, Nat.add_comm r]
    exact highPow k o r 464 clock
  have p' : 0<(2:ℕ)^463*3^(7*k+o) := by positivity
  refine firstPay t r x bounds.1 room ?_
  calc
    _ ≤ 2^463*(3^o*(729*3^(7*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bounds.2)
    _ = 729*(2^463*3^(7*k+o)) := by rw [pow_add];ring
    _ < 1000*(2^463*3^(7*k+o)) := Nat.mul_lt_mul_of_pos_right (by decide) p'
    _ = 500*(2^464*3^(7*k+o)) := by rw [show (2:ℕ)^464=2^463*2 from pow_succ ..];ring
    _ ≤ 500*(2^r*2^(11*k)) := Nat.mul_le_mul_left _ lim
    _ = 2^r*(500*2^(11*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (parent_bounds k).1

theorem lowerFirstPay (t r : ℕ)
    (room : 2^462*(2*r+1)<MixedLateSquare.source t)
    (clock : 1969*MixedLateSquare.grade t+
      485*odds r (3^(11*MixedLateSquare.grade t+5)-1)+306*463≤306*r) :
    ∃ i≤r, rate*ExactEvenGatePrice.last
      (shortcutStep^[i] (3^(11*MixedLateSquare.grade t+5)-1))<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  let k:=MixedLateSquare.grade t
  let x:=(3:ℕ)^(11*k+5)-1
  let o:=odds r x
  have p : 0<(3:ℕ)^(11*k) := by positivity
  have bounds : 0<x ∧ x≤243*3^(11*k) := by
    unfold x
    rw [pow_add]
    change 0<3^(11*k)*243-1 ∧ 3^(11*k)*243-1≤243*3^(11*k)
    omega
  change 1969*k+485*o+306*463≤306*r at clock
  have h : 29*k+485*(4*k+o)+306*463≤306*r := by omega
  have lim : 2^463*3^(11*k+o)≤2^r*2^(11*k) := by
    rw [show 11*k+o=7*k+(4*k+o) by omega,←pow_add,Nat.add_comm r]
    exact highPow k (4*k+o) r 463 h
  have p' : 0<(2:ℕ)^463*3^(11*k+o) := by positivity
  refine firstPay t r x bounds.1 room ?_
  calc
    _ ≤ 2^463*(3^o*(243*3^(11*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bounds.2)
    _ = 243*(2^463*3^(11*k+o)) := by rw [pow_add];ring
    _ < 500*(2^463*3^(11*k+o)) := Nat.mul_lt_mul_of_pos_right (by decide) p'
    _ ≤ 500*(2^r*2^(11*k)) := Nat.mul_le_mul_left _ lim
    _ = 2^r*(500*2^(11*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (parent_bounds k).1

/-- Both post-exit parity certificates can be spent at the actual successor
rank to obtain the comparison required by the residual criterion. -/
theorem compare (t r s : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (MixedLateSquare.source t))
    (roomU : 2^462*(2*r+1)<MixedLateSquare.source t)
    (roomL : 2^462*(2*s+1)<MixedLateSquare.source t)
    (clockU : 29*MixedLateSquare.grade t+
      485*odds r (PureExitSandwich.U (MixedLateSquare.grade t))+306*464≤306*r)
    (clockL : 1969*MixedLateSquare.grade t+
      485*odds s (3^(11*MixedLateSquare.grade t+5)-1)+306*463≤306*s) :
    P (MixedLateSquare.source t) ↔ P (9*MixedLateSquare.source t-1) := by
  let k:=MixedLateSquare.grade t
  let u:=PureExitSandwich.U k
  let l:=(3:ℕ)^(11*k+5)-1
  let b:=MixedLateSquare.source t
  obtain ⟨i,_,up⟩:=upperFirstPay t r roomU clockU
  obtain ⟨j,_,low⟩:=lowerFirstPay t s roomL clockL
  have pl : 0<l := by
    have p : 0<(3:ℕ)^(11*k) := by positivity
    unfold l
    rw [pow_add]
    change 0<3^(11*k)*243-1
    omega
  have pu : 0<u := by
    have p : 0<(3:ℕ)^(7*k) := by positivity
    unfold u PureExitSandwich.U
    rw [pow_add]
    change 0<3^(7*k)*729-17
    omega
  have takeU : P u ↔ P 1 := (label inv i u).trans
    (wallet inv below (positive i u pu) up)
  have takeL : P l ↔ P 1 := (label inv j l).trans
    (wallet inv below (positive j l pl) low)
  obtain ⟨exL,exU⟩:=MixedLateMargins.exit k
  change shortcutStep^[MixedBundleTrajectory.a k] b=l at exL
  change shortcutStep^[MixedBundleTrajectory.a k] (9*b-1)=u at exU
  have goL:=label inv (MixedBundleTrajectory.a k) b
  have goU:=label inv (MixedBundleTrajectory.a k) (9*b-1)
  rw [exL] at goL
  rw [exU] at goU
  exact (goL.trans takeL).trans (goU.trans takeU).symm

#print axioms buffered
#print axioms twice
#print axioms upperFirstPay
#print axioms lowerFirstPay
#print axioms compare
end CollatzConjecture.CollatzFirstHitBound
