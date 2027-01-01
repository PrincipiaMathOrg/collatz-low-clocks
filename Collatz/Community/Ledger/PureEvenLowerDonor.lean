import Collatz.Community.Ledger.PreparedPureUpperDonor
import Collatz.Community.Ledger.PureReadyMerger26

namespace CollatzConjecture.PureEvenLowerDonor
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (M C)
open PureMersenneUpperDonor (even_fee even_shrink)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

abbrev W := EvenCoverActualParent.W

private theorem tower (e : ℕ) : shortcutStep^[e] (M e)=3^e-1 := by
  change shortcutStep^[e] (2^e-1)=3^e-1
  simpa only [Nat.mul_one] using run e 1 (by decide)

/-- Any actual even prepared merge with sufficient exponent deficit
gives a physical smaller lower helper at the original exact W1. -/
theorem lower_donor (t n H : ℕ) (hn : 20≤n) (even : n%2=0)
    (room : n+64≤a t)
    (hit : shortcutStep^[H] (3^(a t-n)-1)=shortcutStep^[H] (3^(a t-4)-1)) :
    let e := a t-n
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
    2^(n-18)*C e<B t ∧
    cl+e+H-pl≤a t+H-4 ∧
    shortcutStep^[cl+e+H-pl] (C e)=shortcutStep^[a t+H] (B t) := by
  let e := a t-n
  let g := a t-4
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have he : 64≤e := by dsimp [e];omega
  have heven : e%2=0 := by dsimp [e];unfold a;omega
  obtain ⟨pos,unit,fee⟩ := even_fee e he heven
  have sh := even_shrink t e he heven (by dsimp [e];omega)
  have shrink : 2^(n-18)*C e<B t := by
    rw [show a t-e-18=n-18 by dsimp [e];omega] at sh
    exact sh
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) :=
    PreparedPureUpperDonor.even_clock e he heven
  have bp : shortcutStep^[5] (B t)=shortcutStep^[1] (M g) :=
    PureReadyMerger26.lower_prepared t
  have bc : shortcutStep^[a t+H] (B t)=shortcutStep^[H] (3^g-1) := by
    calc
      _ = shortcutStep^[a t+H-5] (shortcutStep^[5] (B t)) := by
        rw [←iterate_add_apply,show a t+H-5+5=a t+H by unfold a;omega]
      _ = shortcutStep^[a t+H-5] (shortcutStep^[1] (M g)) :=
        congrArg (shortcutStep^[a t+H-5]) bp
      _ = shortcutStep^[H] (shortcutStep^[g] (M g)) := by
        simp only [←iterate_add_apply]
        rw [show a t+H-5+1=H+g by dsimp [g];unfold a;omega]
      _ = _ := by rw [tower]
  have bridge : shortcutStep^[H+e] (M e)=shortcutStep^[a t+H] (B t) := by
    rw [iterate_add_apply,tower,bc]
    exact hit
  have hpl : pl≤12 := by dsimp [pl];split_ifs <;> decide
  have overhead : cl≤pl+16 := by dsimp [cl,pl];split_ifs <;> decide
  have early : cl+e+H-pl≤a t+H-4 := by dsimp [e];omega
  have contact : shortcutStep^[cl+e+H-pl] (C e)=shortcutStep^[a t+H] (B t) := by
    calc
      _ = shortcutStep^[e+H-pl] (shortcutStep^[cl] (C e)) := by
        rw [←iterate_add_apply,show cl+e+H-pl=e+H-pl+cl by omega]
      _ = shortcutStep^[e+H-pl] (shortcutStep^[pl] (M e)) :=
        congrArg (shortcutStep^[e+H-pl]) lc
      _ = shortcutStep^[H+e] (M e) := by
        rw [←iterate_add_apply,show e+H-pl+pl=H+e by omega]
      _ = _ := bridge
  exact ⟨pos,unit,fee,shrink,early,contact⟩

theorem lower_ready {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n : ℕ) (room : n+64≤a t)
    (below : TriplingAgreementBelowWith W P (C (a t-n))) :
    P (9*C (a t-n)-1) ↔ P 1 :=
  UniversalIntegerRelay.upper_paid inv (a t-n) (by omega) below

theorem lower_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n H : ℕ) (hn : 20≤n) (even : n%2=0) (room : n+64≤a t)
    (hit : shortcutStep^[H] (3^(a t-n)-1)=shortcutStep^[H] (3^(a t-4)-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P 1 := by
  obtain ⟨pos,unit,fee,shrink,_,contact⟩ := lower_donor t n H hn even room hit
  change W (C (a t-n))=81000*C (a t-n) at fee
  change 2^(n-18)*C (a t-n)<B t at shrink
  have cash : W (C (a t-n))<W (B t) := by
    have feeB : W (B t)=81000*B t := parent_fee t
    rw [fee,feeB]
    have p : 1≤(2:ℕ)^(n-18) := by
      have hp : 0<(2:ℕ)^(n-18) := by positivity
      omega
    have le : C (a t-n)≤2^(n-18)*C (a t-n) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (C (a t-n)) p
    omega
  have own : TriplingAgreementBelowWith W P (C (a t-n)) := by
    intro x hx hu hw
    exact below x hx hu (hw.trans cash)
  exact (invariantLabel_of_meet inv contact).symm.trans
    ((below _ pos unit cash).trans (lower_ready inv t n room own))

/-- Frozen sparse-H64 certificate projected to its first meeting clock. -/
theorem contact_2433508624 (t : ℕ) (phase : t%34359738368=2433508624) :
    shortcutStep^[38] (3^(a t-20)-1)=shortcutStep^[38] (3^(a t-4)-1) := by
  have ph : (a t-20)%68719476736=23172616504 := by unfold a;omega
  have base : (3:ℕ)^23172616504 ≡ 50482994017 [MOD 2^38] :=
    fold_cert 38 [true,false,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,false] 23172616504 50482994017 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 23172616504 50482994017 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=50482994016+2^38*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2173127358694468256+2^38*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 38 50482994016 1 213456365 1162261467 (by decide +kernel) (by decide +kernel) z,
    affine 38 2173127358694468256 43046721 213456365 1162261467 (by decide +kernel) (by decide +kernel) z]

/-- Frozen sparse-H64 certificate projected to its first meeting clock. -/
theorem contact_322298092 (t : ℕ) (phase : t%549755813888=322298092) :
    shortcutStep^[42] (3^(a t-22)-1)=shortcutStep^[42] (3^(a t-4)-1) := by
  have ph : (a t-22)%1099511627776=21271674862 := by unfold a;omega
  have base : (3:ℕ)^21271674862 ≡ 2859793264889 [MOD 2^42] :=
    fold_cert 42 [true,false,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false] 21271674862 2859793264889 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1099511627776 ≡ 1 [MOD 2^42] :=
    fold_cert 42 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1099511627776 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 42 1099511627776 21271674862 2859793264889 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=2859793264888+2^42*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1107942505122202910720+2^42*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 42 2859793264888 1 20405273726 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 42 1107942505122202910720 387420489 20405273726 31381059609 (by decide +kernel) (by decide +kernel) z]

/-- Frozen sparse-H64 certificate projected to its first meeting clock. -/
theorem contact_51440371384033434 (t : ℕ) (phase : t%144115188075855872=51440371384033434) :
    shortcutStep^[60] (3^(a t-34)-1)=shortcutStep^[60] (3^(a t-4)-1) := by
  have ph : (a t-34)%288230376151711744=224530373677378238 := by unfold a;omega
  have base : (3:ℕ)^224530373677378238 ≡ 1104563034936022329 [MOD 2^60] :=
    fold_cert 60 [true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,false] 224530373677378238 1104563034936022329 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^288230376151711744 ≡ 1 [MOD 2^60] :=
    fold_cert 60 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 288230376151711744 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 60 288230376151711744 224530373677378238 1104563034936022329 (a t-34) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-34)-1=1104563034936022328+2^60*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=227419733732878971588746005417520+2^60*(205891132094649*z) := by
    rw [show a t-4=(a t-34)+30 by unfold a;omega,pow_add,hz,show (3:ℕ)^30=205891132094649 by decide]
    omega
  rw [e0,e1,affine 60 1104563034936022328 1 15977669215776200 16677181699666569 (by decide +kernel) (by decide +kernel) z,
    affine 60 227419733732878971588746005417520 205891132094649 15977669215776200 16677181699666569 (by decide +kernel) (by decide +kernel) z]

#print axioms lower_donor
#print axioms lower_ready
#print axioms lower_paid
#print axioms contact_2433508624
#print axioms contact_322298092
#print axioms contact_51440371384033434
end CollatzConjecture.PureEvenLowerDonor
