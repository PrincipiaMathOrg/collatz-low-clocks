import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

namespace CollatzConjecture.TriplingTiedDeepBridge
open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (visit : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem gateLight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (residue : 81 ∣ n) : W (10+64*n) ≤ 10+64*n := by
  obtain ⟨v,hv⟩ := residue
  let c := 10+64*n
  have mods : c%8=2 ∧ c%81=10 := by dsimp [c]; omega
  have base : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    split_ifs <;> omega
  exact hw.2.2 c base (Or.inl (by omega)) (by omega)

set_option maxHeartbeats 1500000 in
/-- The light gate c=(64K−34)/3 and the ordinary donor K/4−1 pay both
labels whenever the original parent can afford this single gate. -/
theorem fundedPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (trit : 81 ∣ n) (deep : 128 ∣ 1+3*n) (fee : 10+64*n<B)
    (below : TriplingAgreementBelowWith W P B) :
    (P (1+3*n) ↔ P 1) ∧ (P (2*(1+3*n)-1) ↔ P 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1+3*n=128*(m+1) := by
    obtain ⟨v,hv⟩ := deep
    exact ⟨v-1, by clear * - hv; omega⟩
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have cost := (gateLight hw trit).trans_lt (fee.trans_le rank)
  have gate := below (10+64*n) (by omega) (by obtain ⟨v,hv⟩ := trit; clear * - hv; omega) cost
  have cvis : shortcutStep^[5] (10+64*n)=2*(1+3*n)-1 := by
    rw [show 10+64*n=10+2^5*(2*n) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 10=1 by decide,show shortcutSlope 5 10=3 by decide]; omega
  have uvis : shortcutStep^[13] (9*(10+64*n)-1)=242+243*m := by
    rw [show 9*(10+64*n)-1=24473+2^13*(3*m) by clear * - hm; omega,shortcutIterate_add_pow,
      show shortcutStep^[13] 24473=242 by decide,show shortcutSlope 13 24473=81 by decide]; omega
  have nvis : shortcutStep^[5] (31+32*m)=242+243*m := by
    rw [show 31+32*m=31+2^5*m by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 31=242 by decide,show shortcutSlope 5 31=243 by decide]
  have lower := TriplingInitialInterval38.initial_interval hp hw below (n:=m+1)
    (by omega) ((show 38*(m+1)<B by clear * - fee hm; omega).trans_le rank)
  have donor := TriplingInitialInterval38.initial_interval hp hw below (n:=31+32*m)
    (by omega) ((show 38*(31+32*m)<B by clear * - fee hm; omega).trans_le rank)
  have lowvis : shortcutStep^[7] (1+3*n)=m+1 := by
    rw [hm]; exact shortcutFork_halvings 7 (m+1)
  exact ⟨(label hp lowvis).trans lower, (label hp cvis).symm.trans (gate.trans
    ((label hp uvis).trans ((label hp nvis).symm.trans donor)))⟩

private theorem growth (j : ℕ) (hj : 8≤j) : 64*3^j+8≤8*4^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ i _ ih => simp only [pow_succ]; omega

/-- Every odd width 2j+3≥19 admits the same original-budget transfer whenever 128 divides K. -/
theorem deepAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 8≤j) (ht : 0<t) (deep : 128 ∣ 1+3^(j+1)*t)
    (below : TriplingAgreementBelowWith W P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  have margin := growth j hj
  have scaled := Nat.mul_le_mul_right t margin
  rw [Nat.add_mul] at scaled
  let n := 3^j*t
  have key : 1+3^(j+1)*t=1+3*n := by dsimp [n]; rw [pow_succ]; ring
  have residue : 81 ∣ n := by
    obtain ⟨r,hr⟩ : ∃ r : ℕ,j=4+r := ⟨j-4, by omega⟩
    exact ⟨3^r*t, by dsimp [n]; rw [hr,pow_add]; ring⟩
  have fee : 10+64*n<3+8*4^j*t := by dsimp [n]; rw [←Nat.mul_assoc]; omega
  obtain ⟨paid, other⟩ := fundedPair hp hw residue (key ▸ deep) fee below
  obtain ⟨lo,up,step⟩ := TriplingTiedDepthZeroOddTail.orbits j t (by omega)
  rw [key] at lo up step
  have turn := hp (2*(1+3*n)-1)
  rw [step] at turn
  exact (label hp lo).trans (paid.trans (other.symm.trans (turn.trans (label hp up).symm)))

end CollatzConjecture.TriplingTiedDeepBridge
#print axioms CollatzConjecture.TriplingTiedDeepBridge.fundedPair
#print axioms CollatzConjecture.TriplingTiedDeepBridge.deepAgreement


namespace CollatzConjecture.TriplingTiedMinusEightBridge

open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem affine (a h x b y m : ℕ) (base : shortcutStep^[h] a=b)
    (slope : shortcutSlope h a=y) :
    shortcutStep^[h] (a+2^h*(x*m))=b+y*(x*m) := by
  rw [shortcutIterate_add_pow,base,slope]

private theorem ratioMargin (j : ℕ) (hj : 4 ≤ j) : 21*3^j+5 ≤ 8*4^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ i _ ih => simp only [pow_succ]; omega

set_option maxHeartbeats 1000000 in
/-- At the minus-eight return, the comparison at c = 1 + 27·K/4 joins
the upper label to the interval donor (K+8)/128 − 1. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 4 ≤ j) (ht : 0 < t) (h : 16384 ∣ (1+3^(j+1)*t)+8)
    (below : TriplingAgreementBelowWith W P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  let U := 3+8*4^j*t
  let K := 1+3^(j+1)*t
  obtain ⟨v,hv⟩ := h
  obtain ⟨m,hm⟩ : ∃ m : ℕ, K=16376+16384*m := ⟨v-1, by dsimp [K]; omega⟩
  let c := 110539+110592*m
  have shape : 4*c=4+27*K := by dsimp [c]; omega
  have hthree : K%3=1 := by dsimp [K]; rw [pow_succ]; rw [Nat.mul_right_comm]; omega
  have mods : c%8=3 ∧ c%81=28 := by dsimp [c] at *; omega
  have base : extendedTriplingWeight c=c := by unfold extendedTriplingWeight; split_ifs <;> omega
  have light := hw.2.2 c base (Or.inl (by omega)) (by omega)
  have margin := ratioMargin j hj
  have scaled := Nat.mul_le_mul_right t margin
  rw [Nat.add_mul] at scaled
  have large : 7*K<U := by
    dsimp [K,U]
    rw [pow_succ]
    rw [show 7*(1+3^j*3*t)=7+21*3^j*t by ring]
    omega
  have rank := (extendedTriplingWeight_ge U).trans (hw.1 _)
  have gate := below c (by omega) (by omega) (light.trans_lt ((show c<U by omega).trans_le rank))
  have lower := TriplingInitialInterval38.initial_interval hp hw below (n:=2047+2048*m)
    (by omega) ((show 38*(2047+2048*m)<U by omega).trans_le rank)
  have donor := TriplingInitialInterval38.initial_interval hp hw below (n:=127+128*m)
    (by omega) ((show 38*(127+128*m)<U by omega).trans_le rank)
  have kvis : shortcutStep^[3] K=2047+2048*m := by
    rw [show K=2^3*(2047+2048*m) by omega]
    exact shortcutFork_halvings 3 _
  have v1 := affine 32751 12 8 52463 6561 m (by decide) (by decide)
  have v2 := affine 994850 9 1944 52463 27 m (by decide) (by decide)
  have v3 := affine 110539 7 864 23317 27 m (by decide) (by decide)
  have v4 := affine 23317 5 729 2186 3 m (by decide) (by decide)
  have v5 := affine 127 7 1 2186 2187 m (by decide) (by decide)
  have meet : shortcutStep^[12] (2*K-1)=shortcutStep^[9] (9*c-1) := by
    rw [show 2*K-1=32751+2^12*(8*m) by omega,
      show 9*c-1=994850+2^9*(1944*m) by dsimp [c]; omega,v1,v2]; omega
  have exit : shortcutStep^[5] (shortcutStep^[7] c)=shortcutStep^[7] (127+128*m) := by
    rw [show c=110539+2^7*(864*m) by dsimp [c]; omega,v3,
      show 23317+27*(864*m)=23317+2^5*(729*m) by omega,v4,
      show 127+128*m=127+2^7*(1*m) by omega,v5]; omega
  have paidC : P c ↔ P 1 :=
    (label hp (rfl : shortcutStep^[7] c=shortcutStep^[7] c)).trans
     ((label hp exit).trans ((label hp (rfl : shortcutStep^[7] (127+128*m)=_)).symm.trans donor))
  obtain ⟨lo,up,turn⟩ := TriplingTiedDepthZeroOddTail.orbits j t (by omega)
  change shortcutStep (2*K-1)=3*K-1 at turn
  have one := hp (2*K-1)
  rw [turn] at one
  exact (label hp lo).trans ((label hp kvis).trans (lower.trans (paidC.symm.trans (gate.trans
    ((label hp (rfl : shortcutStep^[9] (9*c-1)=_)).trans
      ((label hp meet).symm.trans (one.trans (label hp up).symm)))))))

#print axioms agreement
end CollatzConjecture.TriplingTiedMinusEightBridge
