import Collatz.Community.Ledger.PureReadyMerger26
import Collatz.Community.Ledger.PureMersenneUpperDonor

namespace CollatzConjecture.PureReadyQuarterLower
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B L parent_fee)
open UniversalIntegerRelay (C M K D f)
open private C5 atom5 mod6 power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

abbrev W := EvenCoverActualParent.W

def LowerRoot (t : ℕ) : Prop :=
  t%8388608=923436 ∨ t%8388608=1598736 ∨ t%8388608=3525644 ∨
  t%8388608=4729868 ∨ t%8388608=5084432 ∨ t%8388608=5317904

def helper (t : ℕ) : ℕ := C (a t-15)

private theorem phase5_clock (e : ℕ) (he : 64≤e) (ph : e%6=5) :
    shortcutStep^[15] (C e)=shortcutStep^[5] (M e) := by
  let w := (2:ℕ)^(e-64)
  have hA : (2:ℕ)^e=2^64*w := power_split he
  have hr : w%9=2 := by
    unfold w
    rw [mod6,show (e-64)%6=1 by omega]
    decide
  let v := w/9
  have hw : w=2+9*v := by unfold v;omega
  have eq : C e=C5 v := by
    unfold C
    rw [show K e=1024 by simp [K,ph],show D e=142 by simp [D,ph],hA,hw]
    unfold C5
    omega
  obtain ⟨_,_,_,lo,_⟩ := atom5 v
  rw [eq]
  unfold M
  rw [hA,hw]
  exact lo

/-- This helper pays its *actual* original rank, including the phase-five
243000 multiplier. Both its physical size and the wallet are controlled. -/
theorem helper_price (t : ℕ) :
    0<helper t ∧ helper t%9=1 ∧
    helper t=2^(a t-5)-142 ∧ W (helper t)=243000*helper t ∧
    32*helper t<B t ∧ 32*W (helper t)<3*W (B t) ∧
    W (B t)<16*W (helper t) := by
  let e := a t-15
  have he : 64≤e := by dsimp [e];unfold a;omega
  have ph : e%6=5 := by dsimp [e];unfold a;omega
  obtain ⟨pos,unit,fee,_⟩ := UniversalIntegerRelay.donor e he
  have fee' : W (C e)=243000*C e := by
    simpa only [f,ph] using fee
  let w := (2:ℕ)^(a t-5)
  have heq : helper t=w-142 := by
    unfold helper
    change C e=w-142
    unfold C
    rw [show K e=1024 by simp [K,ph],show D e=142 by simp [D,ph]]
    have pw : w=1024*2^e := by
      dsimp [w]
      rw [show a t-5=10+e by dsimp [e];unfold a;omega,pow_add]
      norm_num
    rw [pw]
  have pw : (2:ℕ)^a t=32*w := by
    dsimp [w]
    have h := power_split (by unfold a;omega : 5≤a t)
    simpa only [show (2:ℕ)^5=32 by decide] using h
  have wb : 512≤w := by
    dsimp [w]
    exact (by decide : 512≤(2:ℕ)^9).trans
      (Nat.pow_le_pow_right (by decide) (by unfold a;omega))
  have priceBound := UniversalIntegerRelay.pure_price t 15 (Or.inr rfl) he
  change 32*W (helper t)<3*W (B t) at priceBound
  have feeH : W (helper t)=243000*helper t := fee'
  have Bshape : B t=32*w-12 := by unfold B;rw [pw]
  refine ⟨pos,unit,heq,feeH,?_,priceBound,?_⟩
  · rw [heq,Bshape]
    omega
  · have feeB : W (B t)=81000*B t := parent_fee t
    rw [feeB,feeH,heq,Bshape]
    omega

private theorem tower (e : ℕ) : shortcutStep^[e] (M e)=3^e-1 := by
  change shortcutStep^[e] (2^e-1)=3^e-1
  simpa only [Nat.mul_one] using run e 1 (by decide)

/-- The explicit helper has an actual ordinary contact with the parent.
This uses the six frozen free prepared mergers, with no search. -/
theorem lower_contact (t : ℕ) (phase : LowerRoot t) :
    shortcutStep^[a t+21] (helper t)=shortcutStep^[a t+26] (B t) := by
  let e := a t-15
  let g := a t-4
  have he : 64≤e := by dsimp [e];unfold a;omega
  have ph : e%6=5 := by dsimp [e];unfold a;omega
  have odd : e%2=1 := by omega
  have eq : e+1=a t-14 := by dsimp [e];unfold a;omega
  have meet : shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
    rcases phase with h|h|h|h|h|h
    · exact PureReadyMerger26.phase_923436 t h
    · exact PureReadyMerger26.phase_1598736 t h
    · exact PureReadyMerger26.phase_3525644 t h
    · exact PureReadyMerger26.phase_4729868 t h
    · exact PureReadyMerger26.phase_5084432 t h
    · exact PureReadyMerger26.phase_5317904 t h
  have adj := PureMersenneUpperDonor.adjacent 26 e (by decide) odd
  rw [eq] at adj
  have lc : shortcutStep^[15] (helper t)=shortcutStep^[5] (M e) :=
    phase5_clock e he ph
  have cp : shortcutStep^[a t+21] (helper t)=shortcutStep^[26] (3^e-1) := by
    calc
      _ = shortcutStep^[e+21] (shortcutStep^[15] (helper t)) := by
        rw [←iterate_add_apply,show e+21+15=a t+21 by dsimp [e];unfold a;omega]
      _ = shortcutStep^[e+21] (shortcutStep^[5] (M e)) := congrArg (shortcutStep^[e+21]) lc
      _ = shortcutStep^[26] (shortcutStep^[e] (M e)) := by
        simp only [←iterate_add_apply]
        rw [show e+21+5=26+e by omega]
      _ = _ := by rw [tower]
  have bp : shortcutStep^[5] (B t)=shortcutStep^[1] (M g) :=
    PureReadyMerger26.lower_prepared t
  have bc : shortcutStep^[a t+26] (B t)=shortcutStep^[26] (3^g-1) := by
    calc
      _ = shortcutStep^[a t+21] (shortcutStep^[5] (B t)) := by rw [←iterate_add_apply]
      _ = shortcutStep^[a t+21] (shortcutStep^[1] (M g)) := congrArg (shortcutStep^[a t+21]) bp
      _ = shortcutStep^[26] (shortcutStep^[g] (M g)) := by
        simp only [←iterate_add_apply]
        rw [show a t+21+1=26+g by dsimp [g];unfold a;omega]
      _ = _ := by rw [tower]
  exact cp.trans ((adj.trans meet).trans bc.symm)

/-- The other arm of the helper is already ready at its OWN wallet. -/
theorem helper_ready {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (helper t)) :
    P (9*helper t-1) ↔ P 1 := by
  exact UniversalIntegerRelay.upper_paid inv (a t-15) (by unfold a;omega) below

/-- A strictly smaller physical lower helper, not merely a paid label. -/
theorem lower_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : LowerRoot t)
    (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P 1 := by
  obtain ⟨pos,unit,_,_,_,cap,_⟩ := helper_price t
  have cash : W (helper t)<W (B t) := by omega
  have own : TriplingAgreementBelowWith W P (helper t) := by
    intro x hx hu hw
    exact below x hx hu (hw.trans cash)
  exact (sameLabel inv (lower_contact t phase)).symm.trans
    ((below _ pos unit cash).trans (helper_ready inv t own))

#print axioms helper_price
#print axioms lower_contact
#print axioms helper_ready
#print axioms lower_paid
end CollatzConjecture.PureReadyQuarterLower
