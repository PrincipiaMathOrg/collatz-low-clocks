import Collatz.Community.Ledger.RayFortyExitParityLift
import Collatz.Community.Ledger.RayFortyExitG
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget
import Collatz.Community.Ledger.DirectInteriorWalletPrice

namespace CollatzConjecture.RayFortyExitPhysical
open Ray40IntervalGeometry (buyer terminal)
open RayFortyExitG (affine_refinement)

set_option maxHeartbeats 5000000

private abbrev rayConst : ℕ := 8938342108
private abbrev rayStep : ℕ := 31381059609

private theorem divide_chart {S M : ℕ} (cp : Nat.Coprime S M) (mp : 0 < M)
    (sp : 0 < S) (a r : ℕ) : ∃ p q : ℕ, 0 < q ∧
      ∀ z : ℕ, a+S*(p+M*z)=r+M*(q+S*z) := by
  obtain ⟨p,base,residue⟩ := affine_refinement cp mp a r (r+1)
  have lt : r < a+S*p :=
    (Nat.lt_of_succ_le base).trans_le ((Nat.le_mul_of_pos_left _ sp).trans (Nat.le_add_left _ _))
  have head : Nat.ModEq M (a+S*p) r := by simpa only [Nat.mul_zero,Nat.add_zero] using residue 0
  obtain ⟨q,h⟩ := (Nat.modEq_iff_dvd' lt.le).mp head.symm
  have exactBase : a+S*p=r+M*q := by rw [←h]; exact (Nat.add_sub_of_le lt.le).symm
  have qp : 0 < q := by
    by_contra zero
    have hz : q=0 := by omega
    rw [exactBase,hz,mul_zero,add_zero] at lt
    omega
  refine ⟨p,q,qp,?_⟩
  intro z
  calc
    _ = (a+S*p)+M*(S*z) := by ring
    _ = _ := by rw [exactBase]; ring

private theorem odd_from_coprime {S : ℕ} (h : Nat.Coprime S 2) : S%2=1 := by
  obtain ⟨x,hx⟩ := h.odd_of_right
  omega

private theorem odd_half_sub (x : ℕ) (odd : x%2=1) : x=1+2*((x-1)/2) := by omega

private theorem odd_right {p w : ℕ} (h : (p*w)%2=1) : w%2=1 := by
  by_contra no
  have even : w%2=0 := by omega
  have zero : (p*w)%2=0 := by rw [Nat.mul_mod,even,Nat.mul_zero,Nat.zero_mod]
  omega

/-- The exact nested exit addresses, before the control chooses the final
    lower parity. `first` is the scaled `p-1` and `turn` is the exact odd part. -/
structure ExitData (k j₀ e j a t : ℕ) where
  w : ℕ
  first : ℕ
  turn : ℕ
  w_positive : 0 < w
  w_odd : w%2=1
  chart : terminal a=1+4^k*w
  first_phase : first%4=2
  first_address : 1+3^k*w=2*(1+4^j₀*first)
  turn_odd : turn%2=1
  turn_address : 3^j₀*first+2=2^e*turn
  exit_address : 3^(e-1)*turn=1+4^(j+1)*t

/-- A single cofinal physical chart with fixed k, odd first H=2*j₀+1,
    fixed intermediate e, and the undecided final parity of t. -/
theorem exit_affine_chart (k j₀ e j : ℕ) (ev : 2≤e) :
    ∃ a₀ aStep t₀ tStep : ℕ, 0 < aStep ∧ 0 < t₀ ∧ tStep%2=1 ∧ tStep%9=0 ∧
      ∀ z : ℕ, Nonempty (ExitData k j₀ e j (a₀+aStep*z) (t₀+tStep*z)) := by
  let M₀ := 4^k
  have cpS : Nat.Coprime rayStep 2 := by decide
  have cp₀ : Nat.Coprime rayStep M₀ := (cpS.pow_right 2).pow_right k
  obtain ⟨p₀,w₀,w0p,wChart⟩ := divide_chart cp₀ (by dsimp only [M₀]; positivity) (by decide) rayConst 1
  let q₀ := 3^k*w₀
  let qStep := 3^k*rayStep
  have qCop : Nat.Coprime qStep 2 := ((by decide : Nat.Coprime 3 2).pow_left k).mul_left cpS
  let R := 4^j₀
  let M₁ := 8*R
  have cp₁ : Nat.Coprime qStep M₁ := (qCop.pow_right 3).mul_right ((qCop.pow_right 2).pow_right j₀)
  obtain ⟨p₁,Q,Qp,uChart⟩ := divide_chart cp₁ (by dsimp only [M₁,R]; positivity)
    (by dsimp only [qStep,rayStep]; positivity) q₀ (1+4*R)
  let F : ℕ := 3^j₀
  let q₁ := (F+1)/2+F*Q
  let nStep := F*qStep
  have fCop : Nat.Coprime F 2 := (by decide : Nat.Coprime 3 2).pow_left j₀
  have nCop : Nat.Coprime nStep 2 := fCop.mul_left qCop
  let P := 2^(e-2)
  let M₂ := 2*P
  have cp₂ : Nat.Coprime nStep M₂ := nCop.mul_right (nCop.pow_right (e-2))
  obtain ⟨p₂,U,Up,vChart⟩ := divide_chart cp₂ (by dsimp only [M₂,P]; positivity)
    (by dsimp only [nStep,F,qStep,rayStep]; positivity) q₁ P
  let C : ℕ := 3^(e-1)
  let q₂ := (C-1)/2+C*U
  let tStep := C*nStep
  have cCop : Nat.Coprime C 2 := (by decide : Nat.Coprime 3 2).pow_left (e-1)
  have tCop : Nat.Coprime tStep 2 := cCop.mul_left nCop
  let M₃ := 2*4^j
  have cp₃ : Nat.Coprime tStep M₃ := tCop.mul_right ((tCop.pow_right 2).pow_right j)
  obtain ⟨p₃,t₀,t0p,tChart⟩ := divide_chart cp₃ (by dsimp only [M₃]; positivity)
    (by dsimp only [tStep,C,nStep,F,qStep,rayStep]; positivity) q₂ 0
  let a₀ := p₀+M₀*(p₁+M₁*(p₂+M₂*p₃))
  let aStep := M₀*(M₁*(M₂*M₃))
  have aStepPos : 0 < aStep := by dsimp only [aStep,M₀,M₁,R,M₂,P,M₃]; positivity
  have tNinth : tStep%9=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 9 ∣ rayStep) _) _) _
  refine ⟨a₀,aStep,t₀,tStep,aStepPos,t0p,odd_from_coprime tCop,tNinth,?_⟩
  intro z
  let z₂ := p₃+M₃*z
  let z₁ := p₂+M₂*z₂
  let z₀ := p₁+M₁*z₁
  let a := p₀+M₀*z₀
  let w := w₀+rayStep*z₀
  let first := 2+4*(Q+qStep*z₁)
  let turn := 1+2*(U+nStep*z₂)
  let t := t₀+tStep*z
  have index : a₀+aStep*z=a := by dsimp only [a₀,aStep,a,z₀,z₁,z₂]; ring
  rw [index]
  have wPos : 0 < w := Nat.add_pos_left w0p _
  have xChart : terminal a=1+4^k*w := wChart z₀
  have qChart : 3^k*w=1+4*R+M₁*(Q+qStep*z₁) := by
    calc
      _ = q₀+qStep*z₀ := by dsimp only [w,q₀,qStep]; ring
      _ = _ := uChart z₁
  have qOdd : (3^k*w)%2=1 := by
    have phase (i : ℕ) : (1+2*i)%2=1 := by omega
    rw [qChart]
    have regroup : 1+4*R+M₁*(Q+qStep*z₁)=1+2*(2*R+4*R*(Q+qStep*z₁)) := by
      dsimp only [M₁]
      ring
    rw [regroup]
    exact phase _
  have firstAddress : 1+3^k*w=2*(1+4^j₀*first) := by
    rw [qChart]
    dsimp only [first,M₁,R]
    ring
  have highF : 2*((F+1)/2)=F+1 := by have fo := odd_from_coprime fCop; omega
  have scaledTurn : 2^e=4*P := calc
    _ = 2^(2+(e-2)) := by rw [Nat.add_sub_of_le ev]
    _ = _ := by rw [pow_add]; rfl
  have turnAddress : 3^j₀*first+2=2^e*turn := by
    change F*first+2=2^e*turn
    calc
      _ = 4*(q₁+nStep*z₁) := by
        change F*(2+4*(Q+qStep*z₁))+2=4*((F+1)/2+F*Q+F*qStep*z₁)
        calc
          _ = 2*(F+1)+4*(F*Q+F*(qStep*z₁)) := by ring
          _ = 2*(2*((F+1)/2))+4*(F*Q+F*(qStep*z₁)) := by rw [highF]
          _ = _ := by ring
      _ = 4*(P+M₂*(U+nStep*z₂)) := congrArg (4*·) (vChart z₂)
      _ = _ := by rw [scaledTurn]; dsimp only [turn,M₂]; ring
  have lowC : C=1+2*((C-1)/2) := odd_half_sub C (odd_from_coprime cCop)
  have exitAddress : 3^(e-1)*turn=1+4^(j+1)*t := by
    change C*turn=1+4^(j+1)*t
    calc
      _ = 1+2*(q₂+tStep*z₂) := by
        change C*(1+2*(U+nStep*z₂))=1+2*((C-1)/2+C*U+C*nStep*z₂)
        calc
          _ = C+2*(C*(U+nStep*z₂)) := by ring
          _ = (1+2*((C-1)/2))+2*(C*(U+nStep*z₂)) :=
            congrArg (·+2*(C*(U+nStep*z₂))) lowC
          _ = _ := by ring
      _ = 1+2*(0+M₃*t) := congrArg (fun y => 1+2*y) (tChart z)
      _ = _ := by rw [pow_succ' (4:ℕ) j]; dsimp only [M₃]; ring
  exact ⟨⟨w,first,turn,wPos,odd_right qOdd,xChart,by dsimp only [first]; omega,
    firstAddress,by dsimp only [turn]; omega,turnAddress,exitAddress⟩⟩

#print axioms exit_affine_chart
end CollatzConjecture.RayFortyExitPhysical

namespace CollatzConjecture.RayFortyExitPhysical
open Function
open Ray40IntervalGeometry (buyer terminal)
open private second block from Collatz.Community.Ledger.Ray40IntervalGeometry

set_option maxHeartbeats 5000000

private theorem splice {x y z n m : ℕ} (first : shortcutStep^[n] x=y)
    (second : shortcutStep^[m] y=z) : shortcutStep^[m+n] x=z := by
  rw [iterate_add_apply shortcutStep m n x,first,second]

private theorem divide_steps (n x : ℕ) : shortcutStep^[n] (2^n*x)=x := by
  induction n with
  | zero => simp only [pow_zero,one_mul,iterate_zero_apply]
  | succ n ih =>
    rw [iterate_succ_apply shortcutStep n, pow_succ' (2:ℕ) n,Nat.mul_assoc]
    have first (y : ℕ) : shortcutStep (2*y)=y := by
      simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (2*y)%2=0 by omega)]
      omega
    rw [first]
    exact ih

private theorem first_contact {p q : ℕ} (addr : 1+q=2*p) :
    shortcutStep (1+q)=p ∧ shortcutStep (2+3*q)=9*p-1 := by
  have lower : (1+q)%2=0 := by omega
  have upper : (2+3*q)%2≠0 := by omega
  constructor
  · simp only [shortcutStep,Nat.even_iff,ite_eq_left lower]
    omega
  · simp only [shortcutStep,Nat.even_iff,ite_eq_right upper]
    omega

private theorem odd_turn {e u : ℕ} (ev : 2≤e) (up : 0 < u) :
    let C := 3^(e-1)*u
    shortcutStep^[e] (2^e*u-1)=3*C-1 ∧
    shortcutStep^[e] (3*(2^e*u)-4)=C-1 := by
  obtain ⟨n,rfl⟩ : ∃ n, e=n+2 := ⟨e-2,by omega⟩
  have minus : n+2-1=n+1 := by omega
  simp only [minus]
  have three : 3^(n+2)*u=3*(3^(n+1)*u) := by rw [pow_succ' (3:ℕ) (n+1),Nat.mul_assoc]
  constructor
  · have lo := Ray40PricedSelectorFork.dyadic_sub_one (n+2) 1 u (by decide) up
    rw [Nat.one_mul,Nat.one_mul,three] at lo
    exact lo
  · let x := 3*2^n*u
    have xPos : 0 < x := by dsimp only [x]; positivity
    have two : (2:ℕ)^(n+2)=4*2^n := by
      rw [pow_add (2:ℕ) n 2,show (2:ℕ)^2=4 by decide,Nat.mul_comm]
    have align : 3*(2^(n+2)*u)-4=4*(x-1) := calc
      _ = 4*x-4 := by rw [two]; dsimp only [x]; congr 1; ac_rfl
      _ = _ := by rw [Nat.mul_sub, Nat.mul_one]
    have left : shortcutStep^[2] (3*(2^(n+2)*u)-4)=x-1 := by
      rw [align]
      exact divide_steps 2 (x-1)
    have right : shortcutStep^[n] (x-1)=3^(n+1)*u-1 := by
      dsimp only [x]
      rw [pow_succ' (3:ℕ) n]
      exact Ray40PricedSelectorFork.dyadic_sub_one n 3 u (by decide) up
    exact splice left right

private theorem exit_contact {C j t : ℕ} (addr : C=1+4^(j+1)*t) :
    shortcutStep^[2*(j+1)] (C-1)=t ∧
    shortcutStep^[2*(j+1)] (3*C-1)=3^(j+2)*t+2 := by
  have lower : C-1=4^(j+1)*t := by rw [addr,add_comm (1:ℕ),Nat.add_sub_cancel]
  have upper : 3*C-1=2+4^(j+1)*(3*t) := by
    have amount : 3*C=3+4^(j+1)*(3*t) := by rw [addr]; ring
    omega
  rw [lower,upper]
  constructor
  · have pow : (2:ℕ)^(2*(j+1))=4^(j+1) := by rw [pow_mul (2:ℕ) 2 (j+1)]; rfl
    exact pow ▸ divide_steps (2*(j+1)) t
  · have hi := block 2 second (j+1) (3*t)
    rw [pow_succ (3:ℕ) (j+1)]
    exact hi.trans (by ac_rfl)

/-- The original buyer and its upper arm reach the exact normalized pair in crossed orientation. -/
theorem physical_contacts {k j₀ e j a t : ℕ} (hk : 1≤k) (hj : 1≤j₀) (ev : 2≤e)
    (z : ExitData k j₀ e j a t) :
    ∃ clock : ℕ, shortcutStep^[clock] (buyer a)=3^(j+2)*t+2 ∧
      shortcutStep^[clock] (9*buyer a-1)=t := by
  let q₀ := 3^k*z.w
  let q₁ := 3^j₀*z.first
  let p := 1+4^j₀*z.first
  have up : 0 < z.turn := by have odd := z.turn_odd; omega
  have starts := Ray40IntervalGeometry.deep_endpoints (show 0 < k from hk) z.chart
  have upper₀ : 2+3^(k+1)*z.w=2+3*q₀ := by dsimp only [q₀]; rw [pow_succ' (3:ℕ) k,Nat.mul_assoc]
  have lowerP : shortcutStep^[1] (1+q₀)=p := (first_contact z.first_address).1
  have upperP : shortcutStep^[1] (2+3*q₀)=9*p-1 := (first_contact z.first_address).2
  have round := Ray40IntervalGeometry.terminal_arms (show 0 < j₀ from hj) z.first
  have upper₁ : 2+3^(j₀+1)*z.first=2+3*q₁ := by dsimp only [q₁]; rw [pow_succ' (3:ℕ) j₀,Nat.mul_assoc]
  have lowerTurn : 1+q₁=2^e*z.turn-1 := by
    have direct : q₁+2=2^e*z.turn := z.turn_address
    omega
  have upperTurn : 2+3*q₁=3*(2^e*z.turn)-4 := by
    have direct : q₁+2=2^e*z.turn := z.turn_address
    omega
  have turn := odd_turn ev up
  have lowContact := splice (splice (splice starts.1 lowerP) (round.1.trans lowerTurn)) turn.1
  have highContact := splice (splice (splice (starts.2.trans upper₀) upperP)
    ((round.2.trans upper₁).trans upperTurn)) turn.2
  have last := exit_contact z.exit_address
  exact ⟨_,splice lowContact last.2,splice highContact last.1⟩

/-- The exact exit bounds used in the physical old-fee proof. -/
theorem exit_size {k j₀ e j a t : ℕ} (ev : 2≤e) (z : ExitData k j₀ e j a t) :
    3*2^e*t < 3^e*(3^k*z.w) := by
  let q₀ := 3^k*z.w
  let q₁ := 3^j₀*z.first
  let C := 3^(e-1)*z.turn
  have posFirst : 2≤z.first := by have phase := z.first_phase; omega
  have enough : 2≤q₁ := posFirst.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have contraction : q₁≤4^j₀*z.first := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (3:ℕ)≤4) _)
  have double : 2*q₁ ≤ 2*(4^j₀*z.first) := Nat.mul_le_mul_left _ contraction
  have chart : 1+q₀=2*(1+4^j₀*z.first) := z.first_address
  have small : q₁+2 < q₀ := by omega
  have le : t≤C := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (4:ℕ)^(j+1))).trans
    (by
      change 4^(j+1)*t≤3^(e-1)*z.turn
      rw [z.exit_address]
      exact Nat.le_add_left _ _)
  have factor : 3^e=3*3^(e-1) := by
    rw [←pow_succ' (3:ℕ) (e-1),Nat.sub_add_cancel (by omega : 1≤e)]
  calc
    _ ≤ 3*2^e*C := Nat.mul_le_mul_left _ le
    _ = 3^e*(q₁+2) := by
      rw [factor,show q₁+2=2^e*z.turn from z.turn_address]
      dsimp only [C]
      ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left small (by positivity)

#print axioms physical_contacts
#print axioms exit_size
end CollatzConjecture.RayFortyExitPhysical

namespace CollatzConjecture.RayFortyExitPhysical
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open Ray40OddAbsoluteBudget (c)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Row314CommonRank (parent)
open RayFortyExitG (interior0 interiorStride)
open RayFortyExitFeeBound (returns)
open private wallet_chart support_bridge buyer_floor from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 45000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 8192

private theorem constant_price : 9*K≤128*7^116 := by decide +kernel

private theorem old_interior_le (u : ℕ) : old (interior0+interiorStride*u)≤K*(interior0+interiorStride*u) := by
  have identity : DirectInteriorWalletTable.e (0:Fin 26) u=interior0+interiorStride*u := rfl
  rw [←identity]
  have base := (DirectInteriorWalletPrice.prices (0:Fin 26) u).2
  have capped := Row314BatchMixedPrice.ceiling Extra (DirectInteriorWalletTable.e (0:Fin 26) u)
  exact capped.trans_eq (congrArg (K*·) base)

private theorem lower_wallet {k a w : ℕ} (hk : 1≤k) (addr : terminal a=1+4^k*w) :
    128*(3^k*w)<27*c a := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
  have ratio : 128*3^(n+1)≤96*4^(n+1) := calc
    _ = 384*3^n := by rw [pow_succ' (3:ℕ) n,←Nat.mul_assoc]
    _ ≤ 384*4^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (3:ℕ)≤4) n)
    _ = _ := by rw [pow_succ' (4:ℕ) n,←Nat.mul_assoc]
  have bound : 128*(3^(n+1)*w)≤96*(4^(n+1)*w) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right w ratio
  have walletEq := wallet_chart addr
  omega

/-- An exact physical-ray exit and its fee-one original comparison. The
    two contact equations retain the crossed orientation of the exit. -/
structure Receipt (k j₀ e j a : ℕ) (odd : Bool) where
  t : ℕ
  exit : ExitData k j₀ e j a t
  t_pos : 0 < t
  t_phase : if odd then t%2=1 else t%4=2
  alignment : ℕ
  alignment_bound : alignment≤32*(j+3)^2
  prefixClock : ℕ
  helper : ℕ
  index : ℕ
  helper_address : helper=interior0+interiorStride*index
  helper_unit : helper%9=1
  strict_old_fee : old helper<c a
  lower_contact : shortcutStep^[6*returns alignment e+(alignment+prefixClock)] (buyer a)=9*helper-1
  upper_contact : shortcutStep^[6*returns alignment e+(alignment+prefixClock)] (9*buyer a-1)=helper

abbrev exitHeight (j : ℕ) (odd : Bool) : ℕ := 2*j+(if odd then 0 else 1)

theorem Receipt.exact_exit_height {k j₀ e j a : ℕ} {odd : Bool} (r : Receipt k j₀ e j a odd) :
    ∃ s u : ℕ, 3^(e-1)*r.exit.turn=1+4*s ∧ s=2^(exitHeight j odd)*u ∧ u%2=1 := by
  let s := 4^j*r.t
  have cAddr : 3^(e-1)*r.exit.turn=1+4*s := by
    rw [r.exit.exit_address,pow_succ' (4:ℕ) j]
    dsimp only [s]
    rw [Nat.mul_assoc]
  have powers : (2:ℕ)^(2*j)=4^j := by rw [pow_mul (2:ℕ) 2 j]; rfl
  cases odd with
  | true => exact ⟨s,r.t,cAddr,by simp only [exitHeight,ite_true,Nat.add_zero,powers,s],r.t_phase⟩
  | false =>
    have phase : r.t%4=2 := r.t_phase
    have half : r.t=2*(r.t/2) := by omega
    refine ⟨s,r.t/2,cAddr,?_,by omega⟩
    simp only [exitHeight,Bool.false_eq_true,ite_false,pow_succ (2:ℕ) (2*j),powers,s]
    rw [Nat.mul_assoc,←half]

theorem Receipt.supports_fixed {k j₀ e j a : ℕ} {odd : Bool} (r : Receipt k j₀ e j a odd) :
    Supports old (c a) (c a) := by
  apply (support_bridge a (c a)).mp
  intro P inv below
  have lo : P (buyer a) ↔ P (9*r.helper-1) := labels_of_meet inv (j:=0) r.lower_contact
  have hi : P (9*buyer a-1) ↔ P r.helper := labels_of_meet inv (j:=0) r.upper_contact
  have hp : 0 < r.helper := by have u := r.helper_unit; omega
  exact lo.trans ((below _ hp r.helper_unit r.strict_old_fee).symm.trans hi.symm)

theorem Receipt.prepaid_fixed {k j₀ e j a : ℕ} {odd : Bool} (r : Receipt k j₀ e j a odd) :
    Row314PrepaidFrontier.NewPurchase (buyer a) := (Ray40OddAbsoluteBudget.prepaid_fixed r.supports_fixed).2.2

theorem Receipt.paid_crossed {k j₀ e j a : ℕ} {odd : Bool} (r : Receipt k j₀ e j a odd) :
    Row314PaidCrossed.PaidCrossed old ((buyer a-82)/288) := by
  have actual : parent ((buyer a-82)/288)=buyer a := by unfold parent buyer; omega
  apply Or.inr
  unfold Row314PaidCrossed.Crossed
  rw [actual]
  have hp : 0 < r.helper := by have u := r.helper_unit; omega
  have cSmall : c a<buyer a :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1515)).trans_lt (Ray40OddAbsoluteBudget.size a).1
  have strict := r.strict_old_fee.trans (cSmall.trans_le (buyer_floor a))
  exact ⟨r.helper,hp,r.helper_unit,strict,⟨_,0,r.lower_contact⟩,⟨_,0,r.upper_contact⟩⟩

/-- All points of one positive-stride progression have receipts at the specified
    first odd H, intermediate exponent e, and the exact final exit height. -/
theorem cofinal_receipts {k j₀ e j : ℕ} (hk : 1≤k) (h₀ : 1≤j₀) (he : 2≤e) (hj : 1≤j)
    (odd : Bool) : ∃ a₀ aStep : ℕ, 0 < aStep ∧
      ∀ z : ℕ, Nonempty (Receipt k j₀ e j (a₀+aStep*z) odd) := by
  obtain ⟨a₀,aStep,t₀,tStep,apos,tpos,tsOdd,ts9,chart⟩ := exit_affine_chart k j₀ e j he
  obtain ⟨r,base,slope,l,lBound,slopeOdd,aligned⟩ :=
    RayFortyExitParityLift.affine_alignment hj tsOdd ts9 t₀ odd
  have units (z : ℕ) : (base+slope*z)%9=1 := (aligned z).2.1
  obtain ⟨p,m,mpos,g⟩ := RayFortyExitG.interior_refinement (returns l e) base slope slopeOdd units
  let aFirst := a₀+aStep*(r+2^l*p)
  let aStride := aStep*(2^l*m)
  refine ⟨aFirst,aStride,by dsimp only [aStride]; positivity,?_⟩
  intro z
  let u := p+m*z
  let b := r+2^l*u
  let a := a₀+aStep*b
  let t := t₀+tStep*b
  let d := base+slope*u
  have original : aFirst+aStride*z=a := by dsimp only [aFirst,aStride,a,b,u]; ring
  rw [original]
  obtain ⟨src⟩ := chart b
  obtain ⟨parity,dy,lo,hi⟩ := aligned u
  obtain ⟨E,jE,destination,eu,shrink,gLower,gUpper⟩ := g z
  obtain ⟨n,rLower,rUpper⟩ := physical_contacts hk h₀ he src
  have left := splice (splice rLower hi) gUpper
  have right := splice (splice rUpper lo) gLower
  have sizeD : d≤2^l*t := by
    change shortcutStep^[l] t=d at lo
    rw [←lo]
    exact RayFortyExitFeeBound.iterate_bound l t
  have charged : K*E<c a := RayFortyExitFeeBound.fee_bound constant_price
    (shrink.trans sizeD) (exit_size he src) (lower_wallet hk src.chart)
  have strict : old E<c a := by
    apply lt_of_le_of_lt _ charged
    rw [destination]
    exact old_interior_le jE
  have tp : 0 < t := Nat.add_pos_left tpos _
  exact ⟨⟨t,src,tp,parity,l,lBound,n,E,jE,destination,eu,strict,left,right⟩⟩

/-- State the same result for any exact final exit valuation h≥2. -/
theorem cofinal_at_every_exit {k j₀ e h : ℕ} (hk : 1≤k) (h₀ : 1≤j₀) (he : 2≤e) (hh : 2≤h) :
    ∃ j : ℕ, ∃ odd : Bool, 1≤j ∧ exitHeight j odd=h ∧
      ∃ a₀ aStep : ℕ, 0 < aStep ∧
        ∀ z : ℕ, ∃ _r : Receipt k j₀ e j (a₀+aStep*z) odd,
          Row314PrepaidFrontier.NewPurchase (buyer (a₀+aStep*z)) ∧
          Row314PaidCrossed.PaidCrossed old ((buyer (a₀+aStep*z)-82)/288) := by
  let j := h/2
  let odd := decide (h%2=0)
  have jp : 1≤j := by dsimp only [j]; omega
  have height : exitHeight j odd=h := by
    dsimp only [exitHeight,odd,j]
    by_cases even : h%2=0
    · simp only [even,decide_true,ite_true]
      omega
    · simp only [even,decide_false,Bool.false_eq_true,ite_false]
      omega
  obtain ⟨a₀,aStep,apos,all⟩ := cofinal_receipts hk h₀ he jp odd
  refine ⟨j,odd,jp,height,a₀,aStep,apos,?_⟩
  intro z
  obtain ⟨r⟩ := all z
  exact ⟨r,r.prepaid_fixed,r.paid_crossed⟩

#print axioms constant_price
#print axioms old_interior_le
#print axioms Receipt.exact_exit_height
#print axioms Receipt.supports_fixed
#print axioms Receipt.prepaid_fixed
#print axioms Receipt.paid_crossed
#print axioms cofinal_receipts
#print axioms cofinal_at_every_exit
end CollatzConjecture.RayFortyExitPhysical
