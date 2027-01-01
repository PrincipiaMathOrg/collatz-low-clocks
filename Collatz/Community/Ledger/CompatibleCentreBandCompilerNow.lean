import Collatz.Community.Ledger.CompatibleCentreHeadroomNow

namespace CollatzConjecture.CompatibleCentreBandCompilerNow
open Function
open DirectCentreCarryNow (centreNum)
open DirectGeneralCentrePairNow (Compatible centre_phase physical_pair)
open DirectJointCentreNow (s m)
open CompatibleCentreCashNow (R attachment_cash strict_band)
open CompatibleCentreHeadroomNow (source_bound compact_head)
open OriginalDirectSixBandNow (odds)
open OriginalDirectSixRowsNow (C X row)
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
open private sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 6000000

def ticks (r : Bool) (k n : ℕ) : ℕ := 6+m r+n+k

/-- A least-stretch cash certificate, kept separate from any grade. -/
structure Cash (r : Bool) (k b d g n : ℕ) : Prop where
  pos : 1≤n
  buy : (2:ℕ)^(d+ticks r k n)*3^g≤3^(n+b+odds r)
  prev : 2*3^(n+b+odds r)<3*(2^(d+ticks r k n)*3^g)

theorem choose_clock (r : Bool) (k b d g J : ℕ)
    (start : (3:ℕ)^(b+odds r)<2^(d+ticks r k 0)*3^g)
    (bound : (2:ℕ)^(d+ticks r k 0)*3^g≤3^(b+odds r)*2^J) :
    ∃ n≤2*J, Cash r k b d g n := by
  let p := (2:ℕ)^(d+ticks r k 0)*3^g
  let q := (3:ℕ)^(b+odds r)
  obtain ⟨n,hn,cap,price,prev⟩ := CompatibleCentreCashNow.least_stretch p q (2*J)
    start (CompatibleCentreCashNow.cap_cash p q J bound)
  have e1 : p*2^n=2^(d+ticks r k n)*3^g := by
    dsimp [p,ticks]
    simp only [pow_add,pow_zero,mul_one]
    ring
  have e2 : q*3^n=3^(n+b+odds r) := by dsimp [q];simp only [pow_add];ring
  rw [e1,e2] at price prev
  exact ⟨n,cap,⟨hn,price,prev⟩⟩

theorem cash_head (r : Bool) (k b d g n H A t : ℕ)
    (h : Cash r k b d g n) (den : n+b+odds r≤H+2)
    (hA : A≤3^k) (base : 3^H≤t) :
    ticks r k n<a t ∧ 0<B t ∧ A<2^k*B t ∧
      6*(A+2^d*2^k*R r)≤2^k*B t := by
  have hG : 1≤(3:ℕ)^g := Nat.succ_le_of_lt (by positivity)
  have e : (2:ℕ)^(ticks r k n+d)≤3^(H+2) := calc
    _ = 2^(d+ticks r k n)*1 := by rw [mul_one,Nat.add_comm]
    _ ≤ 2^(d+ticks r k n)*3^g := Nat.mul_le_mul_left _ hG
    _ ≤ _ := h.buy.trans (Nat.pow_le_pow_right (by decide) den)
  exact compact_head r H (ticks r k n) d k A t (by unfold ticks;omega)
    (by unfold ticks;have := h.pos;omega) hA base e

/-- From the physical attachment to the exact strict cash band. -/
theorem arm_band (r : Bool) (k b d g n D A F t z : ℕ)
    (h : Cash r k b d g n) (hp : 0<D) (hB : 0<B t)
    (cf : F+A=2^k*B t) (fd : 3^(n+b)*D=3^g*F)
    (shape : X r z=2^m r*(D*2^n-1))
    (head : 6*(A+2^d*2^k*R r)≤2^k*B t) :
    B t<2*2^d*C r z ∧ 2^d*C r z<B t := by
  have e := attachment_cash r z n D h.pos hp shape
  have bal : (3^odds r*3^(n+b))*C r z+R r*3^(n+b)=2^(6+m r+n)*3^g*F := by
    calc
      _ = 3^(n+b)*(3^odds r*C r z+R r) := by ring
      _ = 3^(n+b)*(2^(6+m r+n)*D) := by rw [e]
      _ = 2^(6+m r+n)*(3^(n+b)*D) := by ring
      _ = _ := by rw [fd];ring
  have e1 : (2:ℕ)^d*(2^(6+m r+n)*3^g*2^k)=2^(d+ticks r k n)*3^g := by
    unfold ticks
    simp only [pow_add];ring
  have e2 : (3:ℕ)^odds r*3^(n+b)=3^(n+b+odds r) := by simp only [pow_add];ring
  apply strict_band (B t) (C r z) A (2^k) (3^g) (2^(6+m r+n))
      (3^odds r) (3^(n+b)) (R r) F (2^d) hB
      (by positivity) (by positivity) (by positivity) (by positivity)
      (CompatibleCentreCashNow.debt_pos r) cf bal ?_ ?_ head
  · rw [e1,e2]
    exact h.buy
  · rw [e1,e2]
    exact h.prev

private theorem graded_divisibility (H k A t : ℕ)
    (hA : A<2^k*B t)
    (phase : (2:ℕ)^(a t+k) ≡ 12*2^k+A [MOD 3^(H+2)]) :
    ∃ F : ℕ, 0<F ∧ F+A=2^k*B t ∧ 3^(H+2)∣F := by
  let F := 2^k*B t-A
  have hf : F+A=2^k*B t := by dsimp [F];omega
  have hp : 12≤(2:ℕ)^a t := by
    have h := Nat.pow_le_pow_right (show 1≤(2:ℕ) by decide)
      (show 4≤a t by unfold a;omega)
    norm_num at h
    omega
  have bpow : B t+12=2^a t := by unfold B;omega
  have e : (2:ℕ)^(a t+k)=F+(12*2^k+A) := by
    rw [pow_add,←bpow]
    nlinarith only [hf]
  rw [e] at phase
  have hmod : F ≡ 0 [MOD 3^(H+2)] := by
    apply Nat.ModEq.add_right_cancel' (12*2^k+A)
    simpa only [zero_add] using phase
  refine ⟨F,by dsimp [F];omega,hf,?_⟩
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Nat.ModEq,Nat.zero_mod] using hmod

private theorem get_divisor (p s F : ℕ) (hp : 0<F)
    (hd : 3^(p+s)∣F) :
    ∃ D : ℕ, 0<D ∧ 3^s∣D ∧ 3^p*D=F := by
  obtain ⟨Q,e⟩ := hd
  have hQ : 0<Q := by
    by_contra! h
    have h0 : Q=0 := by omega
    rw [h0,mul_zero] at e
    omega
  refine ⟨3^s*Q,by positivity,⟨Q,rfl⟩,?_⟩
  rw [e,pow_add]
  ring

/-- Any compatible rational centre on any whole precise grade phase
yields both adjacent bands with fixed clocks. All hypotheses are
exact natural arithmetic; no real-log estimate is assumed. -/
theorem realize (L U : List Bool) (k A d nL nU H t : ℕ) (r : Bool)
    (c : Compatible L U k A)
    (cl : Cash r k (L.count true) d 0 nL)
    (cu : Cash r k (U.count true) (d+1) 2 nU)
    (lower : nL+L.count true+odds r≤H)
    (upper : nU+U.count true+odds r≤H+2)
    (base : 3^H≤t)
    (phase : (2:ℕ)^(a t+k) ≡ 12*2^k+A [MOD 3^(H+2)]) :
    ∃ zL zU : ℕ,
      (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
      (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
      B t<2*2^d*C r zL ∧ 2^d*C r zL<B t ∧
      B t<2*2^(d+1)*C r zU ∧ 2^(d+1)*C r zU<B t ∧
      ticks r k nL<a t ∧ ticks r k nU<a t ∧
      shortcutStep^[ticks r k nL] (C r zL)=B t ∧
      shortcutStep^[ticks r k nU] (C r zU)=9*B t-1 := by
  have hA := source_bound c
  obtain ⟨Il,bpos,ha,headL⟩ := cash_head r k (L.count true) d 0 nL H A t cl
    (by omega) hA base
  obtain ⟨Iu,_,_,headU⟩ := cash_head r k (U.count true) (d+1) 2 nU H A t cu
    upper hA base
  obtain ⟨F,fpos,cf,hd⟩ := graded_divisibility H k A t ha phase
  have hs : s r=odds r+2 := by cases r <;> decide
  have dL : 3^(nL+L.count true+s r)∣F := by
    apply dvd_trans (Nat.pow_dvd_pow 3 (by omega : nL+L.count true+s r≤H+2)) hd
  have dU : 3^(nU+U.count true+s r)∣9*F := by
    have h : 3^(H+4)∣9*F := by
      obtain ⟨Q,e⟩ := hd
      refine ⟨Q,?_⟩
      rw [e,pow_add]
      norm_num [pow_add] <;> ring
    exact dvd_trans (Nat.pow_dvd_pow 3 (by omega : nU+U.count true+s r≤H+4)) h
  obtain ⟨DL,hDL,divL,eL⟩ := get_divisor (nL+L.count true) (s r) F fpos dL
  obtain ⟨DU,hDU,divU,eU⟩ := get_divisor (nU+U.count true) (s r) (9*F) (by positivity) dU
  obtain ⟨zL,zU,pL,pU,xL,xU,tL,tU⟩ :=
    physical_pair L U k A F t r nL nU DL DU c cf bpos cl.pos cu.pos hDL hDU divL divU eL eU
  have fl : 3^(nL+L.count true)*DL=3^0*F := by simpa using eL
  have fu : 3^(nU+U.count true)*DU=3^2*F := by norm_num <;> exact eU
  obtain ⟨floorL,shrL⟩ := arm_band r k (L.count true) d 0 nL DL A F t zL cl hDL bpos cf fl xL headL
  obtain ⟨floorU,shrU⟩ := arm_band r k (U.count true) (d+1) 2 nU DU A F t zU cu hDU bpos cf fu xU headU
  exact ⟨zL,zU,pL,pU,floorL,shrL,floorU,shrU,Il,Iu,tL,tU⟩

#print axioms choose_clock
#print axioms cash_head
#print axioms arm_band
#print axioms realize
end CollatzConjecture.CompatibleCentreBandCompilerNow
