import Collatz.Community.Ledger.FailedCofactorRequestTransfer
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.TowerClockChart
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum

/-! # Cofinal live payments on the failed-cofactor progression

At the rational anchor `u = -4535 / 3^16`, the source reaches `-1`
at clock 25 and the two terminals reach 1 and 0 at clocks 19 and 22.
A positive dyadic representative checks the affine receipts, and a
variable dyadic lift pays both terminals while preserving the literal
full-horizon survival of the physical source.
-/

namespace CollatzConjecture.FailedCofactorLivePayments

open Function
open FailedCofactorAlternatePurchase
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (drops)

private def cofactor (t : ℕ) : ℕ := 538093+708588*t
def ray (r : ℕ) : ℕ := 3283877+8388608*r
def amplitude (r : ℕ) : ℕ := 2985182998537+7625597484987*r

private theorem source_form (r : ℕ) :
    targetSource (ray r)=19062098933915647+48693796581408768*r := by
  unfold targetSource ray
  ring

private theorem source_prefix (r i : ℕ) (hi : i≤ 25) :
    targetSource (ray r)≤ shortcutStep^[i] (targetSource (ray r)) := by
  have checked : ∀ i : Fin 26,
      (2:ℕ)^i.val ∣ 48693796581408768 ∧
      19062098933915647≤ shortcutStep^[i.val] 19062098933915647 ∧
      (2:ℕ)^i.val≤ shortcutSlope i.val 19062098933915647 := by decide +kernel
  obtain ⟨hd,base,slope⟩ := checked ⟨i,by omega⟩
  obtain ⟨v,hv⟩ := hd
  change 48693796581408768=2^i*v at hv
  rw [source_form,show 19062098933915647+48693796581408768*r=
    19062098933915647+2^i*(v*r) by rw [hv];ring,shortcutIterate_add_pow]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ slope)

private theorem receipts (r : ℕ) :
    shortcutStep^[25] (targetSource (ray r))=8192*amplitude r-1 ∧
    shortcutStep^[19] (terminal (ray r))=1+1024*amplitude r ∧
    shortcutStep^[22] (16*terminal (ray r)-1)=2048*amplitude r := by
  constructor
  · rw [source_form,show 19062098933915647+48693796581408768*r =
      19062098933915647+2^25*(1451188224*r) by ring,
      shortcutIterate_add_pow,
      show shortcutStep^[25] 19062098933915647=24454619124015103 by decide,
      show shortcutSlope 25 19062098933915647=43046721 by decide]
    unfold amplitude
    have e : 8192*(2985182998537+7625597484987*r)=
        (24454619124015103+43046721*(1451188224*r))+1 := by ring
    rw [e,Nat.add_sub_cancel]
  constructor
  · rw [show terminal (ray r)=27141152583641615+2^19*(132239526912*r) by
        unfold terminal ray;ring,
      shortcutIterate_add_pow,
      show shortcutStep^[19] 27141152583641615=3056827390501889 by decide,
      show shortcutSlope 19 27141152583641615=59049 by decide]
    unfold amplitude
    ring
  · rw [show 16*terminal (ray r)-1=434258441338265839+2^22*(264479053824*r) by
        have form : 16*terminal (ray r)=(434258441338265839+2^22*(264479053824*r))+1 := by
          unfold terminal ray
          ring
        rw [form,Nat.add_sub_cancel],
      shortcutIterate_add_pow,
      show shortcutStep^[22] 434258441338265839=6113654781003776 by decide,
      show shortcutSlope 22 434258441338265839=59049 by decide]
    unfold amplitude
    ring

private theorem residue (e : ℕ) : ∃ r< 2^e, 2^e ∣ amplitude r := by
  induction e with
  | zero => exact ⟨0,by decide,one_dvd _⟩
  | succ e ih =>
    obtain ⟨r,hr,v,hv⟩ := ih
    have pe : 0< (2:ℕ)^e := by positivity
    by_cases even : v%2=0
    · refine ⟨r,?_,v/2,?_⟩
      · rw [pow_succ]
        omega
      · calc
          amplitude r = 2^e*v := hv
          _ = 2^e*(2*(v/2)) := congrArg (fun z => 2^e*z) (by omega)
          _ = 2^(e+1)*(v/2) := by rw [pow_succ];ring
    · let g := 7625597484987
      have eg : (v+g)%2=0 := by dsimp [g];omega
      have bump : amplitude (r+2^e)=amplitude r+2^e*g := by unfold amplitude g;ring
      refine ⟨r+2^e,?_,(v+g)/2,?_⟩
      · rw [pow_succ]
        omega
      · calc
          amplitude (r+2^e)=2^e*(v+g) := by rw [bump,hv,Nat.mul_add]
          _ = 2^e*(2*((v+g)/2)) := congrArg (fun z => 2^e*z) (by omega)
          _ = 2^(e+1)*((v+g)/2) := by rw [pow_succ];ring

private theorem crt (e : ℕ) : ∃ r v, 2^e≤ r ∧ r< 2*2^e ∧ 0< v ∧ amplitude r=2^e*v := by
  obtain ⟨r,hr,v,hv⟩ := residue e
  let g := 7625597484987
  have form : amplitude (r+2^e)=amplitude r+2^e*g := by unfold amplitude g;ring
  refine ⟨r+2^e,v+g,by omega,by omega,by dsimp [g];omega,?_⟩
  rw [form,hv,Nat.mul_add]

private theorem even_step (n : ℕ) : shortcutStep (2*n)=n := by
  rw [TowerJumpIsCollatz.ss_even _ (by omega)]
  omega

private theorem odd_step (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
  omega

private theorem positive_laps (h v : ℕ) :
    shortcutStep^[2*h] (1+2*4^h*v)=1+2*3^h*v := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega,iterate_add_apply]
    have lap : shortcutStep^[2] (1+2*4^(h+1)*v)=1+2*4^h*(3*v) := by
      change shortcutStep (shortcutStep (1+2*4^(h+1)*v))=_
      rw [show 1+2*4^(h+1)*v=2*(4^(h+1)*v)+1 by ring,odd_step,
        show 3*(4^(h+1)*v)+2=2*(1+2*4^h*(3*v)) by rw [pow_succ];ring,
        even_step]
    rw [lap,ih,pow_succ]
    ring

private theorem halves (e v : ℕ) : shortcutStep^[e] (2^e*v)=v := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply,
      show 2^(e+1)*v=2*(2^e*v) by rw [pow_succ];ring,even_step,ih]

/-- The affine column lifts the rational anchor with denominator `3^16`. -/
theorem anchor_lift (r : ℕ) :
    43046721*(538093+708588*ray r)+4535=2^25*amplitude r := by
  unfold ray amplitude
  ring

private theorem amplitude_form {h r v : ℕ} (deep : 30≤ h)
    (lift : amplitude r=2^(2*h-9)*v) :
    8192*amplitude r=2^(2*h+4)*v ∧
    1024*amplitude r=2*4^h*v ∧
    2048*amplitude r=2^(2*h+2)*v ∧
    43046721*cofactor (ray r)+4535=2^(2*h+16)*v := by
  have full : 43046721*cofactor (ray r)+4535=2^25*amplitude r := anchor_lift r
  constructor
  · rw [lift,show 2*h+4=13+(2*h-9) by omega,pow_add]
    ring
  constructor
  · have he : (2:ℕ)^(2*h)=512*2^(2*h-9) := by
      calc
        _ = 2^(9+(2*h-9)) := by congr 1; omega
        _ = _ := by rw [pow_add]; rfl
    rw [lift,show (4:ℕ)^h=2^(2*h) by rw [pow_mul];rfl,he]
    ring
  constructor
  · rw [lift,show 2*h+2=11+(2*h-9) by omega,pow_add]
    ring
  · rw [full,lift,show 2*h+16=25+(2*h-9) by omega,pow_add]
    ring

/-- The two variable clock tails reach explicitly priced positive endpoints. -/
theorem terminal_visits {h r v : ℕ} (deep : 30≤ h)
    (lift : amplitude r=2^(2*h-9)*v) :
    shortcutStep^[19+2*h] (terminal (ray r))=1+2*3^h*v ∧
    shortcutStep^[24+2*h] (16*terminal (ray r)-1)=v := by
  obtain ⟨_,lm,lu,_⟩ := amplitude_form deep lift
  obtain ⟨_,l,u⟩ := receipts r
  constructor
  · rw [show 19+2*h=2*h+19 by omega,iterate_add_apply,l,lm,positive_laps]
  · rw [show 24+2*h=(2*h+2)+22 by omega,iterate_add_apply,u,lu,halves]

private theorem scaled_price (h : ℕ) (deep : 30≤ h) :
    9*43046721*196609*3^h+2652411554≤ 2^(2*h+34) := by
  induction h,deep using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    let A := 9*43046721*196609*3^h
    let E := 2652411554
    change A+E≤ 2^(2*h+34) at ih
    have next : 9*43046721*196609*3^(h+1)=A*3 := by dsimp [A];rw [pow_succ];ring
    rw [next,show 2*(h+1)+34=(2*h+34)+2 by omega,pow_add]
    change A*3+E≤ 2^(2*h+34)*4
    calc
      _ ≤ A*4+E*4 := Nat.add_le_add (Nat.mul_le_mul_left _ (by decide))
        (by simpa only [Nat.mul_comm E] using Nat.le_mul_of_pos_left E (by decide : 0< 4))
      _ = (A+E)*4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 4 ih

private theorem terminal_price {h r v : ℕ} (deep : 30≤ h) (vp : 0< v)
    (lift : amplitude r=2^(2*h-9)*v) :
    196609*(1+2*3^h*v)≤ target (ray r) ∧ 196609*v≤ target (ray r) := by
  have num := (amplitude_form deep lift).2.2.2
  have phys : 3*target (ray r)+34=262144*cofactor (ray r) := by
    unfold target cofactor
    ring
  have balance : (3*43046721)*target (ray r)+2652411554=2^(2*h+34)*v := by
    calc
      _ = 43046721*(3*target (ray r)+34)+262144*4535 := by ring
      _ = 262144*(43046721*cofactor (ray r)+4535) := by rw [phys];ring
      _ = _ := by rw [num,show 2*h+34=18+(2*h+16) by omega,pow_add];ring
  have sv : 0< 3^h*v := by positivity
  have fee : 196609*(1+2*3^h*v)≤ target (ray r) := by
    refine Nat.le_of_mul_le_mul_left (c:=3*43046721) ?_ (by decide)
    have step : 1+2*3^h*v≤ 3*(3^h*v) := by
      rw [show 2*3^h*v=2*(3^h*v) by ring]
      clear num phys balance
      omega
    have small := Nat.mul_le_mul_left (3*43046721*196609) step
    have esc := Nat.mul_le_mul_right v (scaled_price h deep)
    have E : 2652411554≤ 2652411554*v := Nat.le_mul_of_pos_right _ vp
    have eqR : (9*43046721*196609*3^h+2652411554)*v=
        (3*43046721*196609)*(3*(3^h*v))+2652411554*v := by ring
    rw [eqR,←balance] at esc
    have cancel := Nat.le_of_add_le_add_right (show
      (3*43046721*196609)*(1+2*3^h*v)+2652411554≤
      (3*43046721)*target (ray r)+2652411554 from
        (Nat.add_le_add small E).trans esc)
    simpa only [Nat.mul_assoc] using cancel
  have lower : v≤ 3^h*v := Nat.le_mul_of_pos_left _ (by positivity)
  have next : v≤ 1+2*3^h*v := by
    rw [show 2*3^h*v=2*(3^h*v) by ring]
    clear num phys balance fee
    omega
  exact ⟨fee,(Nat.mul_le_mul_left 196609 next).trans fee⟩

private theorem reserve (h : ℕ) (deep : 30≤ h) : 2^(2*h+37)≤ 3^(2*h+4) := by
  induction h,deep using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    have low : (2:ℕ)^(2*(h+1)+37)=2^(2*h+37)*4 := by
      rw [show 2*(h+1)+37=(2*h+37)+2 by omega,pow_add]
      rfl
    have high : (3:ℕ)^(2*(h+1)+4)=3^(2*h+4)*9 := by
      rw [show 2*(h+1)+4=(2*h+4)+2 by omega,pow_add]
      rfl
    rw [low,high]
    exact Nat.mul_le_mul ih (by decide : (4:ℕ)≤ 9)

private theorem source_size_bound {h r : ℕ} (deep : 30≤ h) (rlt : r< 2*2^(2*h-9)) :
    Nat.size (targetSource (ray r))≤ 2*h+50 := by
  let M := (2:ℕ)^(2*h-9)
  have mp : 0< M := by dsimp [M];positivity
  have rlt' : r< 2*M := rlt
  have stride : 48693796581408768*r≤ 2^56*(2*M) :=
    Nat.mul_le_mul (by decide) rlt'.le
  have base : 19062098933915647≤ 2^56*M :=
    (show 19062098933915647≤ 2^56 from by decide).trans
      (Nat.le_mul_of_pos_right _ mp)
  have size : (2:ℕ)^56*M+2^56*(2*M)< 2^58*M := by
    rw [show (2:ℕ)^56*M+2^56*(2*M)=3*(2^56*M) by ring,
      show (2:ℕ)^58*M=4*(2^56*M) by ring]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  apply Nat.size_le.mpr
  rw [source_form]
  calc
    _ ≤ 2^56*M+2^56*(2*M) := Nat.add_le_add base stride
    _ < 2^58*M := size
    _ ≤ 2^(2*h+50) := by
      calc
        2^58*M = 2^(58+(2*h-9)) := by
          change 2^58*2^(2*h-9)=_
          rw [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem source_stays {h r v : ℕ} (deep : 30≤ h) (vp : 0< v)
    (rlt : r< 2*2^(2*h-9)) (lift : amplitude r=2^(2*h-9)*v) :
    ∀ i≤ Nat.size (targetSource (ray r)),
      targetSource (ray r)≤ shortcutStep^[i] (targetSource (ray r)) := by
  let n := targetSource (ray r)
  have len := source_size_bound deep rlt
  change Nat.size n≤ 2*h+50 at len
  have start : shortcutStep^[25] n=2^(2*h+4)*v-1 := by
    change shortcutStep^[25] (targetSource (ray r))=_
    rw [(receipts r).1,(amplitude_form deep lift).1]
  have source_ge : n≤ 2^(2*h+4)*v-1 := by
    rw [←start]
    exact source_prefix r 25 le_rfl
  have cap : n+1≤ 2^(2*h+16)*v := by
    have phys : n+1=8192*cofactor (ray r) := by
      unfold n targetSource cofactor
      ring
    rw [←(amplitude_form deep lift).2.2.2,phys]
    exact ((Nat.mul_le_mul_right _ (show 8192≤ 43046721 by decide))).trans (Nat.le_add_right _ _)
  have atReserve : shortcutStep^[2*h+29] n=3^(2*h+4)*v-1 := by
    rw [show 2*h+29=(2*h+4)+25 by omega,iterate_add_apply,start,
      TriplingProfile214ThickOriginalS.odd_run_endpoint _ _ vp]
  have cushion : 2^21*n≤ 3^(2*h+4)*v-1 := by
    have mul := Nat.mul_le_mul_left (2^21) cap
    have rs := Nat.mul_le_mul_right v (reserve h deep)
    have eq1 : (2:ℕ)^21*(2^(2*h+16)*v)=2^(2*h+37)*v := by
      rw [show 2*h+37=21+(2*h+16) by omega,pow_add];ring
    rw [eq1] at mul
    have rd := mul.trans rs
    have eq2 : (2:ℕ)^21*(n+1)=2^21*n+2^21 := by ring
    rw [eq2] at rd
    have epos : 0 < (2:ℕ)^21 := by positivity
    omega
  change ∀ i≤ Nat.size n, n≤ shortcutStep^[i] n
  intro i hi
  by_cases early : i≤ 25
  · exact source_prefix r i early
  by_cases middle : i≤ 2*h+29
  · let k := i-25
    have hk : k≤ 2*h+4 := by dsimp [k];omega
    have bound := TriplingProfile214ThickOriginalS.odd_run_survives (2*h+4) v vp k hk
    rw [show i=k+25 by dsimp [k];omega,iterate_add_apply,start]
    exact source_ge.trans bound
  · let k := i-(2*h+29)
    have hk : k≤ 21 := by dsimp [k];omega
    rw [show i=k+(2*h+29) by dsimp [k];omega,iterate_add_apply,atReserve]
    have f := TriplingProfile214ThickOriginalS.worst_halvings (3^(2*h+4)*v-1) k
    have pd : (2:ℕ)^k≤ 2^21 := Nat.pow_le_pow_right (by decide) hk
    have out := cushion.trans (f.trans (Nat.mul_le_mul_right _ pd))
    exact Nat.le_of_mul_le_mul_left out (by decide)

private theorem drops_false :
    ∀ (N f x : ℕ), (∀ i ≤ f, N ≤ shortcutStep^[i] x) → drops N f x = false
  | N, 0, x, h => by
      have h0 : N≤ x := h 0 le_rfl
      simp only [drops,decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0
  | N, f+1, x, h => by
      have h0 : N≤ x := h 0 (by omega)
      have rest := drops_false N f (shortcutStep x) (fun i hi => by
        have := h (i+1) (by omega)
        rwa [iterate_succ_apply] at this)
      simp only [drops,rest,Bool.or_false,decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0

private theorem cofinal_with_source (H : ℕ) :
    ∃ t h v, H< t ∧ H< h ∧ S (target t) ∧
      drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false ∧ 0< v ∧
      shortcutStep^[19+2*h] (terminal t)=1+2*3^h*v ∧
      shortcutStep^[24+2*h] (16*terminal t-1)=v ∧ terminalPaid t := by
  let h := H+30
  have deep : 30≤ h := by dsimp [h];omega
  obtain ⟨r,v,rge,rlt,vp,lift⟩ := crt (2*h-9)
  let t := ray r
  have tr : r≤ t := by unfold t ray;omega
  have exp : H< 2*h-9 := by dsimp [h];omega
  have lr : H< r := exp.trans_le ((Nat.le_of_lt
    (Nat.lt_pow_self (n:=2*h-9) (by decide : 1< 2))).trans rge)
  have stays := source_stays deep vp rlt lift
  have survives : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false :=
    drops_false _ _ _ stays
  have live : S (target t) := target_sparse_of_live survives
  obtain ⟨l,u⟩ := terminal_visits deep lift
  obtain ⟨lc,uc⟩ := terminal_price deep vp lift
  refine ⟨t,h,v,lr.trans_le tr,by dsimp [h];omega,live,survives,vp,l,u,19+2*h,24+2*h,Or.inr ?_⟩
  change 0< shortcutStep^[19+2*h] (terminal (ray r)) ∧
    196609*shortcutStep^[19+2*h] (terminal (ray r))≤ target (ray r) ∧
    0< shortcutStep^[24+2*h] (16*terminal (ray r)-1) ∧
    196609*shortcutStep^[24+2*h] (16*terminal (ray r)-1)≤ target (ray r)
  rw [l,u]
  exact ⟨by positivity,lc,vp,uc⟩

/-- Arbitrarily late targets of the failed-helper progression are genuinely
sparse and have two affordable endpoints at explicitly growing clocks. -/
theorem cofinal_live_payments (H : ℕ) :
    ∃ t h v, H< t ∧ H< h ∧ S (target t) ∧ 0< v ∧
      shortcutStep^[19+2*h] (terminal t)=1+2*3^h*v ∧
      shortcutStep^[24+2*h] (16*terminal t-1)=v ∧ terminalPaid t := by
  obtain ⟨t,h,v,ht,hh,live,_,vp,lo,hi,paid⟩ := cofinal_with_source H
  exact ⟨t,h,v,ht,hh,live,vp,lo,hi,paid⟩

/-- The same cofinal witnesses pay the actual physical callback at the
original sparse rank. Full source survival supplies both the target's
membership and the supply of the earlier gate. -/
theorem cofinal_actual_callbacks (H : ℕ) :
    ∃ t h v, H< t ∧ H< h ∧ S (target t) ∧
      drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false ∧ 0< v ∧
      shortcutStep^[19+2*h] (terminal t)=1+2*3^h*v ∧
      shortcutStep^[24+2*h] (16*terminal t-1)=v ∧ terminalPaid t ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (target t) →
          (P (target t) ↔ P (9*target t-1))) := by
  obtain ⟨t,h,v,ht,hh,live,survives,vp,lo,hi,paid⟩ := cofinal_with_source H
  refine ⟨t,h,v,ht,hh,live,survives,vp,lo,hi,paid,?_⟩
  intro P inv below
  exact callback_of_paid_of_source inv survives below paid

#print axioms terminal_visits
#print axioms cofinal_live_payments
#print axioms cofinal_actual_callbacks

end CollatzConjecture.FailedCofactorLivePayments


namespace CollatzConjecture.FailedCofactorLivePayments

open FailedCofactorAlternatePurchase (target first_live_callback)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingShortAncestorResidual (search shortAncestor)
open TriplingExactWordDecision (bank)
open ResistantTwoBlockNative (forwardCheck)

private def firstResidualIndex : ℕ := 326522804
private def firstResidualParent : ℕ := 10+144*firstResidualIndex

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_search_miss :
    search firstResidualParent (firstResidualParent.log2+1) firstResidualParent=false := by
  rw [←TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

private theorem lower_forward_miss :
    ResistantTwoBlockNative.forwardCheck firstResidualParent firstResidualParent=false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_bank_miss :
    TriplingExactWordDecision.bank firstResidualParent firstResidualParent=false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem first_residual_test_miss : TriplingFullHorizonResidual.test4 firstResidualIndex=false := by
  have clock : TriplingSymmetricResidual.clock firstResidualParent=firstResidualParent.log2+1 := by decide
  have impMiss : TriplingExactWordDecision.improved firstResidualIndex=false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck firstResidualParent firstResidualParent ||
      TriplingExactWordDecision.bank firstResidualParent firstResidualParent) &&
      (ResistantTwoBlockNative.forwardCheck firstResidualParent (9*firstResidualParent-1) ||
      TriplingExactWordDecision.bank firstResidualParent (6*firstResidualParent-1)))=false
    simp only [lower_forward_miss,lower_bank_miss,Bool.false_or,Bool.false_and]
  have extMiss : TriplingShortAncestorResidual.extended firstResidualIndex=false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved firstResidualIndex ||
      (ResistantTwoBlockNative.forwardCheck firstResidualParent firstResidualParent &&
        shortAncestor firstResidualParent (9*firstResidualParent-1)))=false
    simp only [impMiss,lower_forward_miss,Bool.false_or,Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch firstResidualIndex=false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search firstResidualParent (TriplingSymmetricResidual.clock firstResidualParent) firstResidualParent &&
      search firstResidualParent (TriplingSymmetricResidual.clock firstResidualParent) (9*firstResidualParent-1))=false
    simp only [clock,lower_search_miss,Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair firstResidualIndex=false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search firstResidualParent (firstResidualParent.log2+1) firstResidualParent &&
      search firstResidualParent (firstResidualParent.log2+1) (9*firstResidualParent-1))=false
    simp only [lower_search_miss,Bool.false_and]
  simp only [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,
    extMiss,pairMiss,fullMiss,Bool.false_or]

private theorem first_target_residual : TriplingFullHorizonResidual.Residual4 firstResidualParent := by
  have i : firstResidualParent/144=firstResidualIndex := by decide
  unfold TriplingFullHorizonResidual.Residual4
  rw [i]
  exact first_residual_test_miss



/-- The first target is a genuine sparse member of the original fourth
residual, and its payment proves the callback at its original Below. -/
theorem first_residual_callback :
    S (target 0) ∧ TriplingFullHorizonResidual.Residual4 (target 0) ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (target 0) →
          (P (target 0) ↔ P (9*target 0-1))) := by
  have parent : target 0 = firstResidualParent := by decide
  have residual : TriplingFullHorizonResidual.Residual4 (target 0) :=
    parent.symm ▸ first_target_residual
  exact ⟨first_live_callback.1, residual, first_live_callback.2⟩

#print axioms first_residual_callback

end CollatzConjecture.FailedCofactorLivePayments


namespace CollatzConjecture.FailedCofactorLivePayments

open Function
open FailedCofactorAlternatePurchase
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (drops)
open ResistantTwoBlockNative (forwardCheck forwardCheck_true)

open private no_drop_iff from Collatz.Community.Ledger.FailedCofactorRequestTransfer

private theorem target_reaches_source (t : ℕ) :
    shortcutStep^[5] (target t) = targetSource t := by
  rw [show target t = 47019283786+2^5*(1934917632*t) by unfold target; ring,
    shortcutIterate_add_pow, show shortcutStep^[5] 47019283786 = 4408057855 by decide,
    show shortcutSlope 5 47019283786 = 3 by decide]
  unfold targetSource
  ring

/-- Literal source survival excludes an affordable forward visit by the
physical left arm throughout the original inclusive forward horizon. -/
theorem left_forward_miss_of_source {t : ℕ}
    (survives : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) :
    forwardCheck (target t) (target t)=false := by
  by_contra! miss
  have yes : forwardCheck (target t) (target t)=true := Bool.eq_true_of_not_eq_false miss
  obtain ⟨j,hj,pos,fee⟩ := (forwardCheck_true _ _).mp yes
  have bp : 0 < target t := by unfold target; omega
  have wide : target t < 16*targetSource t := by unfold target targetSource; omega
  by_cases early : j< 5
  · have lim : (2:ℕ)^j ≤ 16 :=
      Nat.pow_le_pow_right (n:=2) (by decide) (show j ≤ 4 by omega)
    have stays := (TriplingProfile214ThickOriginalS.worst_halvings (target t) j).trans
      (Nat.mul_le_mul_right (shortcutStep^[j] (target t)) lim)
    omega
  · have to_pow : target t < 2^(Nat.size (targetSource t)+4) := by
      calc
        _ < 16*targetSource t := wide
        _ < 16*2^(Nat.size (targetSource t)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide)
        _ = _ := by rw [pow_add]; ring
    have hlog : (target t).log2 < Nat.size (targetSource t)+4 :=
      (Nat.log2_lt bp.ne').mpr to_pow
    rw [show j=(j-5)+5 by omega, iterate_add_apply, target_reaches_source] at pos fee
    have stays := (no_drop_iff ..).mp survives (j-5) (by omega) pos
    omega

/-- Arbitrarily late witnesses retain their paid terminal pair and
their earlier sparse gate even though the original forward check
cannot pay the physical left arm. -/
theorem cofinal_callbacks_beyond_left_forward (H : ℕ) :
    ∃ t h v, H< t ∧ H< h ∧ S (target t) ∧
      drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false ∧
      S (alternate t) ∧ alternate t< target t ∧ forwardCheck (target t) (target t)=false ∧
      0< v ∧ shortcutStep^[19+2*h] (terminal t)=1+2*3^h*v ∧
      shortcutStep^[24+2*h] (16*terminal t-1)=v ∧ terminalPaid t ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (target t) →
          (P (target t) ↔ P (9*target t-1))) := by
  obtain ⟨t,h,v,ht,hh,live,survives,vp,lo,hi,paid,callback⟩ := cofinal_actual_callbacks H
  exact ⟨t,h,v,ht,hh,live,survives,alternate_sparse_of_target_live survives,
    alternate_price t,left_forward_miss_of_source survives,vp,lo,hi,paid,callback⟩

#print axioms left_forward_miss_of_source
#print axioms cofinal_callbacks_beyond_left_forward

end CollatzConjecture.FailedCofactorLivePayments
