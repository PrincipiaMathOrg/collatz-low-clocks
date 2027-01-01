import Collatz.Community.Ledger.Remaining729Labels
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729LabelCash
open Function TriplingNineStackedThree EvenCoverActualParent
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

private theorem merge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have a:=lab inv i x
  rw [hit] at a
  exact a.trans (lab inv j y).symm

open Remaining729Labels
theorem full0 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) (below : TriplingAgreementBelowWith W P (N0 q-12)) : P (N0 q/32-1) ↔ P 1 := by
  have fo : W (N0 q-12)=81000*(N0 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have fA : W (A0 q)=81000*(A0 q) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold A0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pA:=below (A0 q) (by unfold A0;omega) (by unfold A0;omega) (by rw [fA,fo];unfold A0 N0;omega)
  have fB : W (B0 q)=81000*(B0 q) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold B0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pB:=below (B0 q) (by unfold B0;omega) (by unfold B0;omega) (by rw [fB,fo];unfold B0 N0;omega)
  obtain ⟨pos,cap⟩:=cutoff0 q
  have cheap:=EvenCoverActualParent.small_label inv below pos (by rw [fo,show EvenCoverActualParent.cost=K by decide +kernel];exact cap)
  obtain ⟨h0,h1,h2⟩:=paths0 q
  exact (merge inv h0).symm.trans (pA.trans ((merge inv h1).trans (pB.symm.trans ((merge inv h2).trans (cheap)))))
theorem power0 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(0+729*u)))) :
    P (2^(MixedNamedEvenHelper.a (9*(0+729*u))-5)-1) ↔ P 1 := by
  let s:=0+729*u
  let e:=MixedNamedEvenHelper.a (9*s)
  have ee : e=770+54*s := by unfold e MixedNamedEvenHelper.a;omega
  obtain ⟨q,h⟩:=powers0 u
  change 2^(770+54*s)=N0 q at h
  rw [←ee] at h
  have bl:=below
  change TriplingAgreementBelowWith W P (2^e-12) at bl
  rw [h] at bl
  have eq:=full0 inv q bl
  have scale : N0 q/32=2^(e-5) := by
    have hk : 5≤e := by rw [ee];omega
    have split : (2:ℕ)^e=2^(e-5)*2^5 := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [←h,split,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [scale] at eq
  exact eq
theorem full1 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) (below : TriplingAgreementBelowWith W P (N1 q-12)) : P (N1 q/8-1) ↔ P 1 := by
  have fo : W (N1 q-12)=81000*(N1 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N1;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have fA : W (A1 q)=81000*(A1 q) := by
    apply MersenneAdjacentPrice.exact_fee
    right;unfold A1;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pA:=below (A1 q) (by unfold A1;omega) (by unfold A1;omega) (by rw [fA,fo];unfold A1 N1;omega)
  obtain ⟨pos,cap⟩:=cutoff1 q
  have cheap:=EvenCoverActualParent.small_label inv below pos (by rw [fo,show EvenCoverActualParent.cost=K by decide +kernel];exact cap)
  obtain ⟨h0,h1⟩:=paths1 q
  exact (merge inv h0).symm.trans (pA.symm.trans ((merge inv h1).trans (cheap)))
theorem power1 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(0+2187*u)))) :
    P (2^(MixedNamedEvenHelper.a (9*(0+2187*u))-3)-1) ↔ P 1 := by
  let s:=0+2187*u
  let e:=MixedNamedEvenHelper.a (9*s)
  have ee : e=770+54*s := by unfold e MixedNamedEvenHelper.a;omega
  obtain ⟨q,h⟩:=powers1 u
  change 2^(770+54*s)=N1 q at h
  rw [←ee] at h
  have bl:=below
  change TriplingAgreementBelowWith W P (2^e-12) at bl
  rw [h] at bl
  have eq:=full1 inv q bl
  have scale : N1 q/8=2^(e-3) := by
    have hk : 3≤e := by rw [ee];omega
    have split : (2:ℕ)^e=2^(e-3)*2^3 := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [←h,split,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [scale] at eq
  exact eq
theorem full2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) (below : TriplingAgreementBelowWith W P (N2 q-12)) : P (N2 q/8-1) ↔ P 1 := by
  have fo : W (N2 q-12)=81000*(N2 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N2;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have fA : W (A2 q)=81000*(A2 q) := by
    apply MersenneAdjacentPrice.exact_fee
    right;unfold A2;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pA:=below (A2 q) (by unfold A2;omega) (by unfold A2;omega) (by rw [fA,fo];unfold A2 N2;omega)
  obtain ⟨pos,cap⟩:=cutoff2 q
  have cheap:=EvenCoverActualParent.small_label inv below pos (by rw [fo,show EvenCoverActualParent.cost=K by decide +kernel];exact cap)
  obtain ⟨h0,h1⟩:=paths2 q
  exact (merge inv h0).symm.trans (pA.trans ((merge inv h1).trans (cheap)))
theorem power2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(5103+6561*u)))) :
    P (2^(MixedNamedEvenHelper.a (9*(5103+6561*u))-3)-1) ↔ P 1 := by
  let s:=5103+6561*u
  let e:=MixedNamedEvenHelper.a (9*s)
  have ee : e=770+54*s := by unfold e MixedNamedEvenHelper.a;omega
  obtain ⟨q,h⟩:=powers2 u
  change 2^(770+54*s)=N2 q at h
  rw [←ee] at h
  have bl:=below
  change TriplingAgreementBelowWith W P (2^e-12) at bl
  rw [h] at bl
  have eq:=full2 inv q bl
  have scale : N2 q/8=2^(e-3) := by
    have hk : 3≤e := by rw [ee];omega
    have split : (2:ℕ)^e=2^(e-3)*2^3 := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [←h,split,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [scale] at eq
  exact eq
theorem full3 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) (below : TriplingAgreementBelowWith W P (N3 q-12)) : P (N3 q/8-1) ↔ P 1 := by
  have fo : W (N3 q-12)=81000*(N3 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have fA : W (A3 q)=81000*(A3 q) := by
    apply MersenneAdjacentPrice.exact_fee
    right;unfold A3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pA:=below (A3 q) (by unfold A3;omega) (by unfold A3;omega) (by rw [fA,fo];unfold A3 N3;omega)
  obtain ⟨pos,cap⟩:=cutoff3 q
  have cheap:=EvenCoverActualParent.small_label inv below pos (by rw [fo,show EvenCoverActualParent.cost=K by decide +kernel];exact cap)
  obtain ⟨h0,h1⟩:=paths3 q
  exact (merge inv h0).symm.trans (pA.trans ((merge inv h1).trans (cheap)))
theorem power3 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(56133+59049*u)))) :
    P (2^(MixedNamedEvenHelper.a (9*(56133+59049*u))-3)-1) ↔ P 1 := by
  let s:=56133+59049*u
  let e:=MixedNamedEvenHelper.a (9*s)
  have ee : e=770+54*s := by unfold e MixedNamedEvenHelper.a;omega
  obtain ⟨q,h⟩:=powers3 u
  change 2^(770+54*s)=N3 q at h
  rw [←ee] at h
  have bl:=below
  change TriplingAgreementBelowWith W P (2^e-12) at bl
  rw [h] at bl
  have eq:=full3 inv q bl
  have scale : N3 q/8=2^(e-3) := by
    have hk : 3≤e := by rw [ee];omega
    have split : (2:ℕ)^e=2^(e-3)*2^3 := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [←h,split,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [scale] at eq
  exact eq

theorem residual {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t)))) :
    let s:=729*t
    let j:=9*s
    (P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1)) ↔
      (P (2^(MixedNamedEvenHelper.a j-3)-1) ↔ P 1) := by
  let s:=729*t
  let e:=MixedNamedEvenHelper.a (9*s)
  have h5 : P (2^(e-5)-1) ↔ P 1 := by simpa only [Nat.zero_add] using power0 inv t (by simpa only [Nat.zero_add] using below)
  have adj:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (e-5) (by unfold e MixedNamedEvenHelper.a;omega)
  rw [show e-5+1=e-4 by unfold e MixedNamedEvenHelper.a;omega] at adj
  have left:=adj.symm.trans h5
  apply (MersenneAdjacentPrice.source inv s below).trans
  exact ⟨fun edge=>edge.symm.trans left,fun right=>left.trans right.symm⟩
theorem named1 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(0+2187*u)))) :
    let j:=9*(0+2187*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  have h : 0+2187*u=729*(0+3*u) := by omega
  have right:=power1 inv u below
  rw [h] at below right ⊢
  exact (residual inv _ below).mpr right
theorem named2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(5103+6561*u)))) :
    let j:=9*(5103+6561*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  have h : 5103+6561*u=729*(7+9*u) := by omega
  have right:=power2 inv u below
  rw [h] at below right ⊢
  exact (residual inv _ below).mpr right
theorem named3 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(56133+59049*u)))) :
    let j:=9*(56133+59049*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  have h : 56133+59049*u=729*(77+81*u) := by omega
  have right:=power3 inv u below
  rw [h] at below right ⊢
  exact (residual inv _ below).mpr right
#print axioms residual
#print axioms named1
#print axioms named2
#print axioms named3
end CollatzConjecture.Remaining729LabelCash
