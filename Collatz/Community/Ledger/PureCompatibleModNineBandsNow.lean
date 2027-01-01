import Collatz.Community.Ledger.CompatibleCentrePacketActionNow
import Collatz.Community.Ledger.CompatibleCentreBandCompilerNow

namespace CollatzConjecture.PureCompatibleModNineBandsNow
open Function
open CompatibleCentreBandCompilerNow (Cash ticks choose_clock realize)
open DirectGeneralCentrePairNow (Compatible centre_phase)
open OriginalDirectSixRowsNow (C row)
open OriginalDirectSixBandNow (odds)
open DirectJointCentreNow (m)
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
open private sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 6000000

private theorem clock_for_seed (r : Bool) (k b d g : ℕ)
    (hk : k≤28) (hb : b≤k) (hd : 32≤d) (hg : g≤2) :
    ∃ n≤2*(d+ticks r k 0), Cash r k b d g n := by
  have hm : (12 : ℕ) ≤ DirectJointCentreNow.m r := by cases r <;> decide
  have ho : odds r≤4 := by cases r <;> decide
  have ho' : 2≤odds r := by cases r <;> decide
  have e : 2*(b+odds r)+1≤d+ticks r k 0 := by unfold ticks;omega
  have start : (3:ℕ)^(b+odds r)<2^(d+ticks r k 0)*3^g := calc
    _ ≤ 4^(b+odds r) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(b+odds r)) := by rw [pow_mul];rfl
    _ < 2^(2*(b+odds r)+1) := by
      rw [pow_succ]
      have h := Nat.two_pow_pos (2*(b+odds r))
      omega
    _ ≤ 2^(d+ticks r k 0) := Nat.pow_le_pow_right (by decide) e
    _ ≤ _ := by
      have hp : 1 ≤ (3 : ℕ)^g := Nat.succ_le_of_lt (by positivity)
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(d+ticks r k 0)) hp
  have bound : (2:ℕ)^(d+ticks r k 0)*3^g≤3^(b+odds r)*2^(d+ticks r k 0) := by
    rw [mul_comm (3^(b+odds r))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact choose_clock r k b d g (d+ticks r k 0) start bound

/-- The exact compatible-centre programme on every one of the nine
coarse grades: both original clocks zero, distinct strictly nested
actual W1 helpers, with fixed donor clocks and precise phase period.
The asymptotic slope statement is the exact minimal cash inequality,
not a real analysis approximation. -/
theorem every_mod_nine (r : Bool) (s0 d : ℕ) (hs : s0<9) (hd : 32≤d) :
    ∃ H base I J : ℕ, 2≤H ∧ 3^H≤base ∧ base<2*3^H ∧ base%9=s0 ∧
      I≤2*d+1143 ∧ J≤2*d+1145 ∧
      ∀ v : ℕ, let t := base+3^H*v
        ∃ cL cU : ℕ,
          0<cL ∧ 0<cU ∧ cL%576=row r ∧ cU%576=row r ∧
          W cL=81000*cL ∧ W cU=81000*cU ∧
          B t<2*2^d*cL ∧ 2^d*cL<B t ∧
          B t<2*2^(d+1)*cU ∧ 2^(d+1)*cU<B t ∧
          cU<cL ∧ W cU<W cL ∧ W cL<W (B t) ∧
          I<a t ∧ J<a t ∧
          shortcutStep^[I] cL=B t ∧ shortcutStep^[J] cU=9*B t-1 := by
  obtain ⟨L,U,k,A,hk,hA,c,phase⟩ := CompatibleCentrePacketActionNow.mod_nine_seed s0 hs
  have lenL := c.1
  have lenU := c.2.1
  have bL : L.count true≤k := by rw [←lenL];exact List.count_le_length
  have bU : U.count true≤k := by rw [←lenU];exact List.count_le_length
  obtain ⟨nL,nLcap,cl⟩ := clock_for_seed r k (L.count true) d 0 hk bL hd (by decide)
  obtain ⟨nU,nUcap,cu⟩ := clock_for_seed r k (U.count true) (d+1) 2 hk bU (by omega) (by decide)
  let H := max (nL+L.count true+odds r) (nU+U.count true+odds r-2)
  have ho : 2≤odds r := by cases r <;> decide
  have hH : 2≤H := le_trans (by omega : 2≤nL+L.count true+odds r) (le_max_left _ _)
  have lower : nL+L.count true+odds r≤H := le_max_left _ _
  have upper : nU+U.count true+odds r≤H+2 := by
    have h := le_max_right (nL+L.count true+odds r) (nU+U.count true+odds r-2)
    change nU+U.count true+odds r-2≤H at h
    omega
  have ph : (2:ℕ)^(a s0+k) ≡ 12*2^k+A [MOD 3^(2+2)] := by exact phase
  obtain ⟨j,hj,hphase⟩ := centre_phase 2 (H-2) s0 k A ph
  have hh : 2+(H-2)=H := by omega
  rw [hh] at hphase
  let base := s0+9*j+3^H
  have hP : (3:ℕ)^H=9*3^(H-2) := by
    change (3:ℕ)^H = 3^2 * 3^(H-2)
    rw [←pow_add (3:ℕ) 2 (H-2),hh]
  have bpos : 3^H≤base := by dsimp [base];omega
  have bcap : base<2*3^H := by dsimp [base];omega
  have bm : base%9=s0 := by dsimp [base];rw [hP];omega
  have hm : DirectJointCentreNow.m r ≤ 347 := by cases r <;> decide
  have iCap : ticks r k nL≤2*d+1143 := by unfold ticks at *;omega
  have jCap : ticks r k nU≤2*d+1145 := by unfold ticks at *;omega
  refine ⟨H,base,ticks r k nL,ticks r k nU,hH,bpos,bcap,bm,iCap,jCap,?_⟩
  intro v
  let t := base+3^H*v
  change ∃ cL cU : ℕ, _
  have hphase' : (2:ℕ)^(a t+k) ≡ 12*2^k+A [MOD 3^(H+2)] := by
    have e : t=s0+3^2*j+3^H*(v+1) := by dsimp [t,base];norm_num <;> ring
    rw [e]
    exact hphase (v+1)
  have ht : 3^H≤t := by dsimp [t];omega
  obtain ⟨zL,zU,pL,pU,fl,sl,fu,su,Il,Iu,tL,tU⟩ :=
    realize L U k A d nL nU H t r c cl cu lower upper ht hphase'
  obtain ⟨lp,lr,_,lf⟩ := pL
  obtain ⟨up,ur,_,uf⟩ := pU
  have nested : C r zU<C r zL := by
    rw [pow_succ] at su
    by_contra! bad
    have h := Nat.mul_le_mul_left (2*2^d) bad
    nlinarith only [h,su,fl]
  have hsh : C r zL<B t := by
    have he : 1≤(2:ℕ)^d := Nat.succ_le_of_lt (by positivity)
    have h := Nat.mul_le_mul_right (C r zL) he
    rw [one_mul] at h
    omega
  have wNest : W (C r zU)<W (C r zL) := by rw [uf,lf];omega
  have wParent : W (C r zL)<W (B t) := by
    rw [lf]
    change 81000*C r zL<EvenCoverActualParent.W (B t)
    rw [parent_fee]
    omega
  exact ⟨C r zL,C r zU,lp,up,lr,ur,lf,uf,fl,sl,fu,su,nested,wNest,wParent,Il,Iu,tL,tU⟩

/-- Matching Below buys a caller label from any positive helper in
the bounded tariff, with no new iteration bound. -/
theorem paid_label (P : ℕ → Prop) (t c d j y : ℕ)
    (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith W P (B t))
    (hd : 101≤d) (hp : 0<c) (shr : 2^d*c<B t)
    (hit : shortcutStep^[j] c=y) :
    P y ↔ P 1 := by
  have co : EvenCoverActualParent.cost≤81000*2^d := calc
    _ ≤ 81000*2^101 := by rw [CofactorTerminalPaymentNow.cost_value]; decide +kernel
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
  have fc : EvenCoverActualParent.cost*c≤EvenCoverActualParent.W (B t) := calc
    _ ≤ (81000*2^d)*c := Nat.mul_le_mul_right _ co
    _ = 81000*(2^d*c) := by ring
    _ ≤ 81000*B t := Nat.mul_le_mul_left _ shr.le
    _ = _ := (parent_fee t).symm
  exact (sameLabel inv (j:=0) hit).symm.trans (EvenCoverActualParent.small_label inv below hp fc)

#print axioms every_mod_nine
#print axioms paid_label
end CollatzConjecture.PureCompatibleModNineBandsNow
