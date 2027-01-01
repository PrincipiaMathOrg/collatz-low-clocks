import Collatz.Community.Ledger.PureMersenneUpperDonor

namespace CollatzConjecture.PureUpperFirstEntries22
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b upper_of_contact)
open UniversalIntegerRelay (C)
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert cycle_22 from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem cycle_21 : (3:ℕ)^524288 ≡ 1 [MOD 2^21] :=
  fold_cert 21 [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] 524288 1 (by decide +kernel) (by decide +kernel)

theorem contact_5 (t : ℕ) (phase : t%262144=5) :
    shortcutStep^[21] (3^(b t)-17)=shortcutStep^[21] (3^(b t)-1) := by
  have ph : (b t)%524288=727 := by change (517+42*t)%524288=727;omega
  have base : (3:ℕ)^727 ≡ 720203 [MOD 2^21] :=
    fold_cert 21 [true, false, true, true, false, true, false, true, true, true] 727 720203 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 21 524288 727 720203 (b t) ph base cycle_21 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=720186+2^21*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=720202+2^21*(1*z) := by rw [hz];omega
  rw [e0,e1,affine 21 720186 1 20279 59049 (by decide +kernel) (by decide +kernel) z,
    affine 21 720202 1 20279 59049 (by decide +kernel) (by decide +kernel) z]

theorem paid_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%262144=5)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 21 (b t) (by change 64≤517+42*t;omega)
    (by change 517+42*t+20≤812+66*t;omega) (contact_5 t phase) below

theorem tiny_5 (t : ℕ) (phase : t%262144=5) :
    let e := b t+1
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e ∧
    2^(276+24*t)*C e<B t ∧
    ∃ cl pl : ℕ, shortcutStep^[cl] (C e)=shortcutStep^[pl] (9*B t-1) := by
  have odd : b t%2=1 := by change (517+42*t)%2=1;omega
  have he : 64≤b t+1 := by change 64≤517+42*t+1;omega
  have room : b t+1+18≤a t := by change 517+42*t+1+18≤812+66*t;omega
  have h := PureMersenneUpperDonor.upper_contact t 21 (b t) (by decide) odd he room (contact_5 t phase)
  have d : a t-(b t+1)-18=276+24*t := by change 812+66*t-(517+42*t+1)-18=276+24*t;omega
  dsimp only at h ⊢
  rw [d] at h
  exact h

theorem contact_11 (t : ℕ) (phase : t%524288=11) :
    shortcutStep^[22] (3^(b t)-17)=shortcutStep^[22] (3^(b t)-1) := by
  have ph : (b t)%1048576=979 := by change (517+42*t)%1048576=979;omega
  have base : (3:ℕ)^979 ≡ 652507 [MOD 2^22] :=
    fold_cert 22 [true, true, true, true, false, true, false, false, true, true] 979 652507 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 22 1048576 979 652507 (b t) ph base cycle_22 (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=652490+2^22*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=652506+2^22*(1*z) := by rw [hz];omega
  rw [e0,e1,affine 22 652490 1 27560 177147 (by decide +kernel) (by decide +kernel) z,
    affine 22 652506 1 27560 177147 (by decide +kernel) (by decide +kernel) z]

theorem paid_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%524288=11)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 :=
  upper_of_contact inv t 22 (b t) (by change 64≤517+42*t;omega)
    (by change 517+42*t+20≤812+66*t;omega) (contact_11 t phase) below

theorem tiny_11 (t : ℕ) (phase : t%524288=11) :
    let e := b t+1
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e ∧
    2^(276+24*t)*C e<B t ∧
    ∃ cl pl : ℕ, shortcutStep^[cl] (C e)=shortcutStep^[pl] (9*B t-1) := by
  have odd : b t%2=1 := by change (517+42*t)%2=1;omega
  have he : 64≤b t+1 := by change 64≤517+42*t+1;omega
  have room : b t+1+18≤a t := by change 517+42*t+1+18≤812+66*t;omega
  have h := PureMersenneUpperDonor.upper_contact t 22 (b t) (by decide) odd he room (contact_11 t phase)
  have d : a t-(b t+1)-18=276+24*t := by change 812+66*t-(517+42*t+1)-18=276+24*t;omega
  dsimp only at h ⊢
  rw [d] at h
  exact h

#print axioms contact_5
#print axioms paid_5
#print axioms tiny_5
#print axioms contact_11
#print axioms paid_11
#print axioms tiny_11
end CollatzConjecture.PureUpperFirstEntries22
