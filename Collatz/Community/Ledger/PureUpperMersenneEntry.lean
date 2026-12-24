import Collatz.Community.Ledger.PureReadyMerger26
import Collatz.Community.Ledger.UniversalIntegerRelay
import Collatz.Community.Ledger.MixedBundleTrajectory

namespace CollatzConjecture.PureUpperMersenneEntry
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open private affine sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape tower from Collatz.Community.Ledger.PureMersenneMergePackets
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def b (t : ℕ) := 517+42*t

/-- Definitional changes, not imported unfold equations: those equations may
already have been registered by another ledger file. -/
theorem upper_exit (t : ℕ) :
    shortcutStep^[a t] (9*B t-1)=3^(b t)-17 := by
  have h := (MixedBundleTrajectory.endpoints (73+6*t) 1 (by decide)).2
  change shortcutStep^[11*(73+6*t)+9] (9*((2:ℕ)^(11*(73+6*t)+9)*1-12)-1)=3^(7*(73+6*t)+6)*1-17 at h
  simp only [Nat.mul_one] at h
  rw [show 11*(73+6*t)+9=812+66*t by omega,
    show 7*(73+6*t)+6=517+42*t by omega] at h
  exact h

/-- A free prepared upper contact with a sufficiently deep Mersenne label
needs only the checked integer relay, at the actual matching W1 wallet. -/
theorem upper_of_contact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t H h : ℕ) (lo : 64≤h) (hi : h+20≤a t)
    (meet : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[H] (3^h-1))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 := by
  have n : 20≤a t-h := by omega
  have e : a t-(a t-h)=h := by omega
  have w := UniversalIntegerRelay.pure_wallet inv below t (a t-h)
    (Or.inl n) (by omega) (by omega)
  rw [e] at w
  have entry : P (9*B t-1) ↔ P (3^(b t)-17) :=
    sameLabel inv (j:=0) (upper_exit t)
  exact entry.trans ((sameLabel inv meet).trans ((tower inv h).symm.trans w))

private def expStep (e : ℕ) (x : Bool) : ℕ := e+e+(if x then 1 else 0)
private def resStep (m z : ℕ) (x : Bool) : ℕ := (z*z*(if x then 3 else 1))%m
private theorem fold_mod (m : ℕ) (bits : List Bool) (e z : ℕ)
    (hz : (3:ℕ)^e ≡ z [MOD m]) :
    (3:ℕ)^(bits.foldl expStep e) ≡ bits.foldl (resStep m) z [MOD m] := by
  induction bits generalizing e z with
  | nil => exact hz
  | cons x bits ih =>
    simp only [List.foldl_cons]
    apply ih
    cases x
    · change (3:ℕ)^(e+e+0) ≡ (z*z*1)%m [MOD m]
      rw [Nat.add_zero,pow_add,Nat.mul_one]
      exact (hz.mul hz).trans (by simp [Nat.ModEq])
    · change (3:ℕ)^(e+e+1) ≡ (z*z*3)%m [MOD m]
      rw [pow_succ,pow_add]
      exact ((hz.mul hz).mul_right 3).trans (by simp [Nat.ModEq])

private theorem fold_cert (H : ℕ) (bits : List Bool) (r R : ℕ)
    (he : bits.foldl expStep 0=r) (hr : bits.foldl (resStep (2^H)) 1=R) :
    (3:ℕ)^r ≡ R [MOD 2^H] := by
  have h := fold_mod (2^H) bits 0 1 (by simp [Nat.ModEq])
  rwa [he,hr] at h

private theorem cycle_10 : (3:ℕ)^256 ≡ 1 [MOD 2^10] :=
  fold_cert 10 [true,false,false,false,false,false,false,false,false] 256 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_22 : (3:ℕ)^1048576 ≡ 1 [MOD 2^22] :=
  fold_cert 22 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1048576 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_28 : (3:ℕ)^67108864 ≡ 1 [MOD 2^28] :=
  fold_cert 28 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 67108864 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_29 : (3:ℕ)^134217728 ≡ 1 [MOD 2^29] :=
  fold_cert 29 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 134217728 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_30 : (3:ℕ)^268435456 ≡ 1 [MOD 2^30] :=
  fold_cert 30 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 268435456 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_31 : (3:ℕ)^536870912 ≡ 1 [MOD 2^31] :=
  fold_cert 31 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 536870912 1 (by decide +kernel) (by decide +kernel)

private theorem cycle_32 : (3:ℕ)^1073741824 ≡ 1 [MOD 2^32] :=
  fold_cert 32 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1073741824 1 (by decide +kernel) (by decide +kernel)

theorem contact_32 (t : ℕ) (phase : t%128=32) :
    shortcutStep^[10] (3^(b t)-17)=shortcutStep^[10] (3^(b t+2)-1) := by
  have ph : (b t)%256=69 := by unfold b; omega
  have base : (3:ℕ)^69 ≡ 1011 [MOD 2^10] :=
    fold_cert 10 [true,false,false,false,true,false,true] 69 1011 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 10 256 69 1011 (b t) ph base cycle_10 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=994+2^10*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t+2)-1=9098+2^10*(9*z) := by
    rw [pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 10 994 1 80 81 (by decide +kernel) (by decide +kernel) z,
    affine 10 9098 9 80 81 (by decide +kernel) (by decide +kernel) z]

theorem paid_32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%128=32)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 10 (b t+2) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_32 t phase) below

theorem contact_83 (t : ℕ) (phase : t%128=83) :
    shortcutStep^[10] (3^(b t)-17)=shortcutStep^[10] (3^(b t)-1) := by
  have ph : (b t)%256=163 := by unfold b; omega
  have base : (3:ℕ)^163 ≡ 411 [MOD 2^10] :=
    fold_cert 10 [true,false,true,false,false,false,true,true] 163 411 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 10 256 163 411 (b t) ph base cycle_10 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=394+2^10*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=410+2^10*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 10 394 1 11 27 (by decide +kernel) (by decide +kernel) z,
    affine 10 410 1 11 27 (by decide +kernel) (by decide +kernel) z]

theorem paid_83 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%128=83)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 10 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_83 t phase) below

theorem contact_127 (t : ℕ) (phase : t%128=127) :
    shortcutStep^[10] (3^(b t)-17)=shortcutStep^[10] (3^(b t-2)-1) := by
  have ph : (b t-2)%256=217 := by unfold b; omega
  have base : (3:ℕ)^217 ≡ 931 [MOD 2^10] :=
    fold_cert 10 [true,true,false,true,true,false,false,true] 217 931 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 10 256 217 931 (b t-2) ph base cycle_10 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8362+2^10*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b; omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=930+2^10*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 10 8362 9 74 81 (by decide +kernel) (by decide +kernel) z,
    affine 10 930 1 74 81 (by decide +kernel) (by decide +kernel) z]

theorem paid_127 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%128=127)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 10 (b t-2) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_127 t phase) below

theorem contact_923436 (t : ℕ) (phase : t%8388608=923436) :
    shortcutStep^[22] (3^(b t)-17)=shortcutStep^[22] (3^(b t+2)-1) := by
  have ph : (b t)%1048576=1036093 := by unfold b; omega
  have base : (3:ℕ)^1036093 ≡ 1738003 [MOD 2^22] :=
    fold_cert 22 [true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true] 1036093 1738003 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 22 1048576 1036093 1738003 (b t) ph base cycle_22 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1737986+2^22*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t+2)-1=15642026+2^22*(9*z) := by
    rw [pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 22 1737986 1 73406 177147 (by decide +kernel) (by decide +kernel) z,
    affine 22 15642026 9 73406 177147 (by decide +kernel) (by decide +kernel) z]

theorem paid_923436 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%8388608=923436)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 22 (b t+2) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_923436 t phase) below

theorem pure_Q_923436 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%8388608=923436)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inl (by omega)) below).trans (paid_923436 inv t phase below).symm

theorem contact_5084432 (t : ℕ) (phase : t%33554432=5084432) :
    shortcutStep^[28] (3^(b t)-17)=shortcutStep^[28] (3^(b t)-1) := by
  have ph : (b t)%67108864=12220069 := by unfold b; omega
  have base : (3:ℕ)^12220069 ≡ 86248051 [MOD 2^28] :=
    fold_cert 28 [true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] 12220069 86248051 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 28 67108864 12220069 86248051 (b t) ph base cycle_28 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=86248034+2^28*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=86248050+2^28*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 28 86248034 1 512255 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 28 86248050 1 512255 1594323 (by decide +kernel) (by decide +kernel) z]

theorem paid_5084432 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%33554432=5084432)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 28 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_5084432 t phase) below

theorem pure_Q_5084432 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%33554432=5084432)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) below).trans (paid_5084432 inv t phase below).symm

theorem contact_47027472 (t : ℕ) (phase : t%67108864=47027472) :
    shortcutStep^[29] (3^(b t)-17)=shortcutStep^[29] (3^(b t)-1) := by
  have ph : (b t)%134217728=96106149 := by unfold b; omega
  have base : (3:ℕ)^96106149 ≡ 287574643 [MOD 2^29] :=
    fold_cert 29 [true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] 96106149 287574643 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 29 134217728 96106149 287574643 (b t) ph base cycle_29 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=287574626+2^29*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=287574642+2^29*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 29 287574626 1 2561996 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 29 287574642 1 2561996 4782969 (by decide +kernel) (by decide +kernel) z]

theorem paid_47027472 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%67108864=47027472)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 29 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_47027472 t phase) below

theorem pure_Q_47027472 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%67108864=47027472)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) below).trans (paid_47027472 inv t phase below).symm

theorem contact_30250256 (t : ℕ) (phase : t%134217728=30250256) :
    shortcutStep^[30] (3^(b t)-17)=shortcutStep^[30] (3^(b t)-1) := by
  have ph : (b t)%268435456=196769445 := by unfold b; omega
  have base : (3:ℕ)^196769445 ≡ 958663283 [MOD 2^30] :=
    fold_cert 30 [true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] 196769445 958663283 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 30 268435456 196769445 958663283 (b t) ph base cycle_30 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=958663266+2^30*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=958663282+2^30*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 30 958663266 1 12811061 14348907 (by decide +kernel) (by decide +kernel) z,
    affine 30 958663282 1 12811061 14348907 (by decide +kernel) (by decide +kernel) z]

theorem paid_30250256 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%134217728=30250256)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 30 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_30250256 t phase) below

theorem pure_Q_30250256 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%134217728=30250256)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) below).trans (paid_30250256 inv t phase below).symm

theorem contact_97004556 (t : ℕ) (phase : t%268435456=97004556) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t-4)-1) := by
  have ph : (b t-4)%536870912=316095481 := by unfold b; omega
  have base : (3:ℕ)^316095481 ≡ 925347619 [MOD 2^31] :=
    fold_cert 31 [true,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true] 316095481 925347619 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 316095481 925347619 (b t-4) ph base cycle_31 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=74953157122+2^31*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b; omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=925347618+2^31*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 31 74953157122 81 2060975 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 31 925347618 1 2060975 4782969 (by decide +kernel) (by decide +kernel) z]

theorem paid_97004556 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=97004556)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 31 (b t-4) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_97004556 t phase) below

theorem pure_Q_97004556 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=97004556)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) below).trans (paid_97004556 inv t phase below).symm

theorem contact_105981200 (t : ℕ) (phase : t%268435456=105981200) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t)-1) := by
  have ph : (b t)%536870912=156243621 := by unfold b; omega
  have base : (3:ℕ)^156243621 ≡ 762415731 [MOD 2^31] :=
    fold_cert 31 [true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true] 156243621 762415731 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 156243621 762415731 (b t) ph base cycle_31 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=762415714+2^31*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=762415730+2^31*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 31 762415714 1 1698086 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 31 762415730 1 1698086 4782969 (by decide +kernel) (by decide +kernel) z]

theorem paid_105981200 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=105981200)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 31 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_105981200 t phase) below

theorem pure_Q_105981200 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=105981200)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))) below).trans (paid_105981200 inv t phase below).symm

theorem contact_120966156 (t : ℕ) (phase : t%268435456=120966156) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t)-1) := by
  have ph : (b t)%536870912=248740861 := by unfold b; omega
  have base : (3:ℕ)^248740861 ≡ 1336240659 [MOD 2^31] :=
    fold_cert 31 [true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true] 248740861 1336240659 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 248740861 1336240659 (b t) ph base cycle_31 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1336240642+2^31*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=1336240658+2^31*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 31 1336240642 1 992045 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 31 1336240658 1 992045 1594323 (by decide +kernel) (by decide +kernel) z]

theorem paid_120966156 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=120966156)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 31 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_120966156 t phase) below

theorem pure_Q_120966156 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=120966156)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inl (by omega)))) below).trans (paid_120966156 inv t phase below).symm

theorem contact_198022416 (t : ℕ) (phase : t%268435456=198022416) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t)-1) := by
  have ph : (b t)%536870912=263878309 := by unfold b; omega
  have base : (3:ℕ)^263878309 ≡ 1763969651 [MOD 2^31] :=
    fold_cert 31 [true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] 263878309 1763969651 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 263878309 1763969651 (b t) ph base cycle_31 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1763969634+2^31*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=1763969650+2^31*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 31 1763969634 1 35359112 43046721 (by decide +kernel) (by decide +kernel) z,
    affine 31 1763969650 1 35359112 43046721 (by decide +kernel) (by decide +kernel) z]

theorem paid_198022416 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=198022416)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 31 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_198022416 t phase) below

theorem pure_Q_198022416 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%268435456=198022416)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) below).trans (paid_198022416 inv t phase below).symm

theorem contact_38872336 (t : ℕ) (phase : t%536870912=38872336) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t)-1) := by
  have ph : (b t)%1073741824=558896805 := by unfold b; omega
  have base : (3:ℕ)^558896805 ≡ 3446770291 [MOD 2^32] :=
    fold_cert 32 [true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true] 558896805 3446770291 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 558896805 3446770291 (b t) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3446770274+2^32*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=3446770290+2^32*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 32 3446770274 1 11515196 14348907 (by decide +kernel) (by decide +kernel) z,
    affine 32 3446770290 1 11515196 14348907 (by decide +kernel) (by decide +kernel) z]

theorem paid_38872336 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=38872336)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_38872336 t phase) below

theorem pure_Q_38872336 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=38872336)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))) below).trans (paid_38872336 inv t phase below).symm

theorem contact_70634508 (t : ℕ) (phase : t%536870912=70634508) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t+2)-1) := by
  have ph : (b t)%1073741824=819166205 := by unfold b; omega
  have base : (3:ℕ)^819166205 ≡ 2275764755 [MOD 2^32] :=
    fold_cert 32 [true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true] 819166205 2275764755 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 819166205 2275764755 (b t) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2275764738+2^32*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t+2)-1=20481882794+2^32*(9*z) := by
    rw [pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 32 2275764738 1 281594 531441 (by decide +kernel) (by decide +kernel) z,
    affine 32 20481882794 9 281594 531441 (by decide +kernel) (by decide +kernel) z]

theorem paid_70634508 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=70634508)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t+2) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_70634508 t phase) below

theorem pure_Q_70634508 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=70634508)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inl (by omega)))) below).trans (paid_70634508 inv t phase below).symm

theorem contact_188075020 (t : ℕ) (phase : t%536870912=188075020) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t)-1) := by
  have ph : (b t)%1073741824=382958589 := by unfold b; omega
  have base : (3:ℕ)^382958589 ≡ 2946853395 [MOD 2^32] :=
    fold_cert 32 [true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true] 382958589 2946853395 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 382958589 2946853395 (b t) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2946853378+2^32*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=2946853394+2^32*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 32 2946853378 1 3281681 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 32 2946853394 1 3281681 4782969 (by decide +kernel) (by decide +kernel) z]

theorem paid_188075020 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=188075020)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_188075020 t phase) below

theorem pure_Q_188075020 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=188075020)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inl (by omega)))) below).trans (paid_188075020 inv t phase below).symm

theorem contact_280349708 (t : ℕ) (phase : t%536870912=280349708) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t-2)-1) := by
  have ph : (b t-2)%1073741824=1037270011 := by unfold b; omega
  have base : (3:ℕ)^1037270011 ≡ 931407931 [MOD 2^32] :=
    fold_cert 32 [true,true,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true] 1037270011 931407931 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 1037270011 931407931 (b t-2) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8382671362+2^32*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b; omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=931407930+2^32*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 32 8382671362 9 9335126 43046721 (by decide +kernel) (by decide +kernel) z,
    affine 32 931407930 1 9335126 43046721 (by decide +kernel) (by decide +kernel) z]

theorem paid_280349708 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=280349708)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t-2) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_280349708 t phase) below

theorem pure_Q_280349708 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=280349708)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inl (by omega)))) below).trans (paid_280349708 inv t phase below).symm

theorem contact_298331148 (t : ℕ) (phase : t%536870912=298331148) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t-4)-1) := by
  have ph : (b t-4)%1073741824=718748665 := by unfold b; omega
  have base : (3:ℕ)^718748665 ≡ 1462218531 [MOD 2^32] :=
    fold_cert 32 [true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true] 718748665 1462218531 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 718748665 1462218531 (b t-4) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=118439700994+2^32*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b; omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=1462218530+2^32*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 32 118439700994 81 4885076 14348907 (by decide +kernel) (by decide +kernel) z,
    affine 32 1462218530 1 4885076 14348907 (by decide +kernel) (by decide +kernel) z]

theorem paid_298331148 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=298331148)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t-4) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_298331148 t phase) below

theorem pure_Q_298331148 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=298331148)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) below).trans (paid_298331148 inv t phase below).symm

theorem contact_399349008 (t : ℕ) (phase : t%536870912=399349008) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t)-1) := by
  have ph : (b t)%1073741824=666531493 := by unfold b; omega
  have base : (3:ℕ)^666531493 ≡ 153356915 [MOD 2^32] :=
    fold_cert 32 [true,false,false,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] 666531493 153356915 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 666531493 153356915 (b t) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=153356898+2^32*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t)-1=153356914+2^32*(1*z) := by
    rw [hz]; omega
  rw [e0,e1,affine 32 153356898 1 4611107 129140163 (by decide +kernel) (by decide +kernel) z,
    affine 32 153356914 1 4611107 129140163 (by decide +kernel) (by decide +kernel) z]

theorem paid_399349008 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=399349008)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_399349008 t phase) below

theorem pure_Q_399349008 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=399349008)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) below).trans (paid_399349008 inv t phase below).symm

theorem contact_517022992 (t : ℕ) (phase : t%536870912=517022992) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t+4)-1) := by
  have ph : (b t)%1073741824=240129701 := by unfold b; omega
  have base : (3:ℕ)^240129701 ≡ 963742323 [MOD 2^32] :=
    fold_cert 32 [true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true] 240129701 963742323 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 240129701 963742323 (b t) ph base cycle_32 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=963742306+2^32*(1*z) := by
    rw [hz]; omega
  have e1 : (3:ℕ)^(b t+4)-1=78063128162+2^32*(81*z) := by
    rw [pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 32 963742306 1 3219734 14348907 (by decide +kernel) (by decide +kernel) z,
    affine 32 78063128162 81 3219734 14348907 (by decide +kernel) (by decide +kernel) z]

theorem paid_517022992 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=517022992)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 32 (b t+4) (by unfold b; omega)
    (by unfold b; change _+20≤812+66*t; omega) (contact_517022992 t phase) below

theorem pure_Q_517022992 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%536870912=517022992)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (PureReadyMerger26.ready inv t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))) below).trans (paid_517022992 inv t phase below).symm


#print axioms upper_exit
#print axioms upper_of_contact
#print axioms contact_32
#print axioms paid_32
#print axioms contact_83
#print axioms paid_83
#print axioms contact_127
#print axioms paid_127
#print axioms contact_923436
#print axioms paid_923436
#print axioms pure_Q_923436
#print axioms contact_5084432
#print axioms paid_5084432
#print axioms pure_Q_5084432
#print axioms contact_47027472
#print axioms paid_47027472
#print axioms pure_Q_47027472
#print axioms contact_30250256
#print axioms paid_30250256
#print axioms pure_Q_30250256
#print axioms contact_97004556
#print axioms paid_97004556
#print axioms pure_Q_97004556
#print axioms contact_105981200
#print axioms paid_105981200
#print axioms pure_Q_105981200
#print axioms contact_120966156
#print axioms paid_120966156
#print axioms pure_Q_120966156
#print axioms contact_198022416
#print axioms paid_198022416
#print axioms pure_Q_198022416
#print axioms contact_38872336
#print axioms paid_38872336
#print axioms pure_Q_38872336
#print axioms contact_70634508
#print axioms paid_70634508
#print axioms pure_Q_70634508
#print axioms contact_188075020
#print axioms paid_188075020
#print axioms pure_Q_188075020
#print axioms contact_280349708
#print axioms paid_280349708
#print axioms pure_Q_280349708
#print axioms contact_298331148
#print axioms paid_298331148
#print axioms pure_Q_298331148
#print axioms contact_399349008
#print axioms paid_399349008
#print axioms pure_Q_399349008
#print axioms contact_517022992
#print axioms paid_517022992
#print axioms pure_Q_517022992

end CollatzConjecture.PureUpperMersenneEntry
