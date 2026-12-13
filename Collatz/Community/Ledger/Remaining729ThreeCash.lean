import Collatz.Community.Ledger.Remaining729ThreeChains
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729ThreeCash
open Function TriplingNineStackedThree EvenCoverActualParent
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

private theorem ordinary {x : ℕ} (bot : Bottom x)
    (clean : ¬ ((x%288=244 ∧ 2^19 ∣ 56+72*(x/288)) ∨
        (x%144=91 ∧ 2^23 ∣ 3*x-1) ∨ (x%288=82 ∧ 2^22 ∣ 46+162*(x/288))))
    (low : ¬(x%288=82 ∧ 4 ∣ 46+162*(x/288) ∧ ¬8 ∣ 46+162*(x/288))) :
    W x=1000*(residueMultiplier x*x) := by
  have rk:=ThreeOriginalPrices.rank_bottom x bot
  have ext : ThreeExtendedSkipRank.W x=residueMultiplier x*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (bad|⟨r,b,_⟩|h|h)
      · exact bad bot
      · exact clean (Or.inl ⟨r,b⟩)
      · exact clean (Or.inr (Or.inl h))
      · exact clean (Or.inr (Or.inr h))),ite_eq_right low]
    unfold residueRank
    rw [rk]
  have ns : ¬(x%288=244 ∧ 2^39 ∣ 56+72*(x/288)) := by
    rintro ⟨r,h⟩
    exact clean (Or.inl ⟨r,(by decide : (2:ℕ)^19∣2^39).trans h⟩)
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right ns]
  split <;> rw [ext] <;> ring

private theorem merge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have a:=lab inv i x
  rw [hit] at a
  exact a.trans (lab inv j y).symm

private theorem namedEdge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (s d1 d2 : ℕ)
    (orient : (d1=16 ∧ d2=8) ∨ (d1=8 ∧ d2=32))
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*s)))
    (edge : P (2^(MixedNamedEvenHelper.a (9*s))/d1-1) ↔ P (2^(MixedNamedEvenHelper.a (9*s))/d2-1)) :
    P (MixedNamedEvenHelper.c (9*s)) ↔ P (9*MixedNamedEvenHelper.c (9*s)-1) := by
  let e:=MixedNamedEvenHelper.a (9*s)
  have big : 770≤e := by unfold e MixedNamedEvenHelper.a;omega
  have scale (k : ℕ) (hk : k≤e) : 2^e/2^k=2^(e-k) := by
    have h : (2:ℕ)^e=2^(e-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  apply (MersenneAdjacentPrice.source inv s below).mpr
  change P (2^(e-4)-1) ↔ P (2^(e-3)-1)
  change P (2^e/d1-1) ↔ P (2^e/d2-1) at edge
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [show 16=2^4 by decide,show 8=2^3 by decide,scale 4 (by omega),scale 3 (by omega)] using edge
  · have odd:=TriplingProfile214MersennePurchase.odd_mersenne_successor
        (TriplingProfile214LowFive.ordinary_of_hp inv) (e-5) (by unfold e MixedNamedEvenHelper.a;omega)
    rw [show e-5+1=e-4 by omega] at odd
    have eq:=edge.symm
    rw [show 32=2^5 by decide,show 8=2^3 by decide,scale 5 (by omega),scale 3 (by omega)] at eq
    exact odd.symm.trans eq

open Remaining729ThreeChains in
theorem purchase0 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N0 q-12)) : P (N0 q/8-1) ↔ P (N0 q/32-1) := by
  have owner : W (N0 q-12)=81000*(N0 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A0 q)≤81000*(A0 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold A0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A0 q) (by unfold A0;omega) (by unfold A0;omega) (feeA.trans_lt (by rw [owner];unfold A0 N0;omega))
  have feeC : W (C0 q)≤81000*(C0 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold C0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidC:=below (C0 q) (by unfold C0;omega) (by unfold C0;omega) (feeC.trans_lt (by rw [owner];unfold C0 N0;omega))
  have feeB : W (B0 q)≤81000*(B0 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold B0;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidB:=below (B0 q) (by unfold B0;omega) (by unfold B0;omega) (feeB.trans_lt (by rw [owner];unfold B0 N0;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths0 q
  exact (merge inv h0).symm.trans (paidA.symm.trans ((merge inv h1).trans (paidC.trans ((merge inv h2).trans (paidB.symm.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named0 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(4374+6561*u)))) :
    let j:=9*(4374+6561*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=4374+6561*u
  obtain ⟨q,h⟩:=powers0 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N0 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 8 32 (by decide) below
  rw [eq]
  apply purchase0 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

open Remaining729ThreeChains in
theorem purchase1 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N1 q-12)) : P (N1 q/8-1) ↔ P (N1 q/32-1) := by
  have owner : W (N1 q-12)=81000*(N1 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N1;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A1 q)≤81000*(A1 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold A1;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A1 q) (by unfold A1;omega) (by unfold A1;omega) (feeA.trans_lt (by rw [owner];unfold A1 N1;omega))
  have feeC : W (C1 q)≤122000*(C1 q) := by
    have bot : Bottom (C1 q) := (fun h=>Or.inr (Or.inl h)) (by unfold C1;omega)
    rw [ordinary bot (by unfold C1;push_neg;omega) (by unfold C1;push_neg;omega)]
    unfold residueMultiplier weight224 C1;split_ifs <;> omega
  have paidC:=below (C1 q) (by unfold C1;omega) (by unfold C1;omega) (feeC.trans_lt (by rw [owner];unfold C1 N1;omega))
  have feeB : W (B1 q)≤128000*(B1 q) := by
    have bot : Bottom (B1 q) := (Or.inl) (by unfold B1;omega)
    rw [ordinary bot (by unfold B1;push_neg;omega) (by unfold B1;push_neg;omega)]
    unfold residueMultiplier weight224 B1;split_ifs <;> omega
  have paidB:=below (B1 q) (by unfold B1;omega) (by unfold B1;omega) (feeB.trans_lt (by rw [owner];unfold B1 N1;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths1 q
  exact (merge inv h0).symm.trans (paidA.symm.trans ((merge inv h1).trans (paidC.symm.trans ((merge inv h2).trans (paidB.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named1 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(8748+59049*u)))) :
    let j:=9*(8748+59049*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=8748+59049*u
  obtain ⟨q,h⟩:=powers1 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N1 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 8 32 (by decide) below
  rw [eq]
  apply purchase1 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

open Remaining729ThreeChains in
theorem purchase2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N2 q-12)) : P (N2 q/8-1) ↔ P (N2 q/32-1) := by
  have owner : W (N2 q-12)=81000*(N2 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N2;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A2 q)≤81000*(A2 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold A2;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A2 q) (by unfold A2;omega) (by unfold A2;omega) (feeA.trans_lt (by rw [owner];unfold A2 N2;omega))
  have feeC : W (C2 q)≤243000*(C2 q) := by
    have bot : Bottom (C2 q) := (fun h=>Or.inr (Or.inr h)) (by unfold C2;omega)
    rw [ordinary bot (by unfold C2;push_neg;omega) (by unfold C2;push_neg;omega)]
    unfold residueMultiplier weight224 C2;split_ifs <;> omega
  have paidC:=below (C2 q) (by unfold C2;omega) (by unfold C2;omega) (feeC.trans_lt (by rw [owner];unfold C2 N2;omega))
  have feeB : W (B2 q)≤81000*(B2 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    left;unfold B2;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidB:=below (B2 q) (by unfold B2;omega) (by unfold B2;omega) (feeB.trans_lt (by rw [owner];unfold B2 N2;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths2 q
  exact (merge inv h0).symm.trans (paidA.trans ((merge inv h1).trans (paidC.trans ((merge inv h2).trans (paidB.symm.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(11664+59049*u)))) :
    let j:=9*(11664+59049*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=11664+59049*u
  obtain ⟨q,h⟩:=powers2 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N2 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 8 32 (by decide) below
  rw [eq]
  apply purchase2 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

open Remaining729ThreeChains in
theorem purchase3 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N3 q-12)) : P (N3 q/16-1) ↔ P (N3 q/8-1) := by
  have owner : W (N3 q-12)=81000*(N3 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A3 q)≤81000*(A3 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    left;unfold A3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A3 q) (by unfold A3;omega) (by unfold A3;omega) (feeA.trans_lt (by rw [owner];unfold A3 N3;omega))
  have feeC : W (C3 q)≤81000*(C3 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold C3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidC:=below (C3 q) (by unfold C3;omega) (by unfold C3;omega) (feeC.trans_lt (by rw [owner];unfold C3 N3;omega))
  have feeB : W (B3 q)≤81000*(B3 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold B3;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidB:=below (B3 q) (by unfold B3;omega) (by unfold B3;omega) (feeB.trans_lt (by rw [owner];unfold B3 N3;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths3 q
  exact (merge inv h0).symm.trans (paidA.symm.trans ((merge inv h1).trans (paidC.symm.trans ((merge inv h2).trans (paidB.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named3 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(13122+19683*u)))) :
    let j:=9*(13122+19683*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=13122+19683*u
  obtain ⟨q,h⟩:=powers3 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N3 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 16 8 (by decide) below
  rw [eq]
  apply purchase3 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

open Remaining729ThreeChains in
theorem purchase4 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N4 q-12)) : P (N4 q/16-1) ↔ P (N4 q/8-1) := by
  have owner : W (N4 q-12)=81000*(N4 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N4;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A4 q)≤81000*(A4 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    left;unfold A4;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A4 q) (by unfold A4;omega) (by unfold A4;omega) (feeA.trans_lt (by rw [owner];unfold A4 N4;omega))
  have feeC : W (C4 q)≤81000*(C4 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold C4;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidC:=below (C4 q) (by unfold C4;omega) (by unfold C4;omega) (feeC.trans_lt (by rw [owner];unfold C4 N4;omega))
  have feeB : W (B4 q)≤81000*(B4 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold B4;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidB:=below (B4 q) (by unfold B4;omega) (by unfold B4;omega) (feeB.trans_lt (by rw [owner];unfold B4 N4;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths4 q
  exact (merge inv h0).symm.trans (paidA.symm.trans ((merge inv h1).trans (paidC.trans ((merge inv h2).trans (paidB.symm.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named4 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(56133+177147*u)))) :
    let j:=9*(56133+177147*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=56133+177147*u
  obtain ⟨q,h⟩:=powers4 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N4 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 16 8 (by decide) below
  rw [eq]
  apply purchase4 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

open Remaining729ThreeChains in
theorem purchase5 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N5 q-12)) : P (N5 q/16-1) ↔ P (N5 q/8-1) := by
  have owner : W (N5 q-12)=81000*(N5 q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N5;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have feeA : W (A5 q)≤81000*(A5 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    left;unfold A5;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidA:=below (A5 q) (by unfold A5;omega) (by unfold A5;omega) (feeA.trans_lt (by rw [owner];unfold A5 N5;omega))
  have feeC : W (C5 q)≤81000*(C5 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold C5;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidC:=below (C5 q) (by unfold C5;omega) (by unfold C5;omega) (feeC.trans_lt (by rw [owner];unfold C5 N5;omega))
  have feeB : W (B5 q)≤81000*(B5 q) := by
    apply le_of_eq;apply MersenneAdjacentPrice.exact_fee
    right;unfold B5;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have paidB:=below (B5 q) (by unfold B5;omega) (by unfold B5;omega) (feeB.trans_lt (by rw [owner];unfold B5 N5;omega))
  obtain ⟨h0,h1,h2,h3⟩:=paths5 q
  exact (merge inv h0).symm.trans (paidA.symm.trans ((merge inv h1).trans (paidC.trans ((merge inv h2).trans (paidB.symm.trans ((merge inv h3)))))))
open Remaining729ThreeChains in
theorem named5 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(115182+177147*u)))) :
    let j:=9*(115182+177147*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=115182+177147*u
  obtain ⟨q,h⟩:=powers5 u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N5 q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 16 8 (by decide) below
  rw [eq]
  apply purchase5 inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl

#print axioms named0
#print axioms named1
#print axioms named2
#print axioms named3
#print axioms named4
#print axioms named5
end CollatzConjecture.Remaining729ThreeCash
