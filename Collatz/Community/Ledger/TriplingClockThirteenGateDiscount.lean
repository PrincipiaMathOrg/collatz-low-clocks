import Collatz.Community.Ledger.TriplingClockThirteenChargedGate
import Collatz.Community.Ledger.TriplingClockThirteenTernarySites
import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture.TriplingClockThirteenGateDiscount
open TriplingClockThirteenChargedGate

def parent (deep : Bool) (j : ℕ) : ℕ :=
  if deep then 5732780294471415758848 + 21540577406124633882624*j
  else 461902534219399168 + 1314732507698036736*j

def gate (deep : Bool) (j : ℕ) : ℕ :=
  if deep then 2866390147235707879420 + 10770288703062316941312*j
  else 230951267109699580 + 657366253849018368*j

/-- Only gate sites on the two exceptional progressions receive a discount. -/
def discounted (x : ℕ) : Bool :=
  decide (x%8=4 ∧
    (x%657366253849018368=230951267109699580 ∨
     x%10770288703062316941312=2866390147235707879420))

def testRank (W : ℕ → ℕ) (x : ℕ) : ℕ :=
  if discounted x then min (W x) (2*x+7) else W x

theorem rank_le (W : ℕ → ℕ) (x : ℕ) : testRank W x ≤ W x := by
  unfold testRank
  split <;> simp

/-- Every old comparison proof remains usable at any undiscounted parent. -/
theorem belowOld {W : ℕ → ℕ} {P : ℕ → Prop} {B : ℕ}
    (unchanged : discounted B = false) (h : TriplingAgreementBelowWith (testRank W) P B) :
    TriplingAgreementBelowWith W P B := by
  intro c hc hm hr
  apply h c hc hm
  have same : testRank W B = W B := by simp [testRank,unchanged]
  rw [same]
  exact lt_of_le_of_lt (rank_le W c) hr

private theorem lightParent {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j : ℕ) : W (parent deep j) = parent deep j := by
  refine Nat.le_antisymm ?_ ((extendedTriplingWeight_ge _).trans (hw.1 _))
  cases deep
  · exact TriplingAffineRoute.light_sound hw (c := (461902534219399168,1314732507698036736))
      (by decide) j
  · exact TriplingAffineRoute.light_sound hw (c := (5732780294471415758848,21540577406124633882624))
      (by decide) j

private theorem modForm (a s m j : ℕ) (hs : s%m=0) : (a+s*j)%m = a%m := by
  rw [Nat.add_mod,Nat.mul_mod,hs,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]

private theorem gateCharged {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j : ℕ) : W (gate deep j) = 1048576 * gate deep j := by
  let c := gate deep j
  have hm : c % 4782969 = 1 := by
    cases deep
    · exact (modForm 230951267109699580 657366253849018368 4782969 j (by decide)).trans (by decide)
    · exact (modForm 2866390147235707879420 10770288703062316941312 4782969 j (by decide)).trans (by decide)
  have weight : extendedTriplingWeight c = 1048576*c := by
    unfold extendedTriplingWeight
    simp only [hm,ite_true]
    all_goals first | rfl | (split_ifs <;> rfl)
  have lower := hw.1 c
  rw [weight] at lower
  exact Nat.le_antisymm (hw.2.1 _) lower

theorem originalPrices {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j : ℕ) : W (parent deep j) = parent deep j ∧
    W (gate deep j) = 1048576 * gate deep j ∧ W (parent deep j) < W (gate deep j) := by
  refine ⟨lightParent hw _ _, gateCharged hw _ _, ?_⟩
  rw [lightParent hw,gateCharged hw]
  cases deep <;> simp [gate,parent] <;> omega

private theorem parentUnchanged (deep : Bool) (j : ℕ) : discounted (parent deep j) = false := by
  have hmod : parent deep j % 8 = 0 := by
    cases deep
    · exact (modForm 461902534219399168 1314732507698036736 8 j (by decide)).trans (by decide)
    · exact (modForm 5732780294471415758848 21540577406124633882624 8 j (by decide)).trans (by decide)
  simp [discounted,hmod]

private theorem gateDiscounted (deep : Bool) (j : ℕ) : discounted (gate deep j) = true := by
  cases deep
  · apply decide_eq_true
    exact ⟨(modForm 230951267109699580 657366253849018368 8 j (by decide)).trans (by decide),
      Or.inl ((modForm 230951267109699580 657366253849018368 657366253849018368 j (by decide)).trans (by decide))⟩
  · apply decide_eq_true
    exact ⟨(modForm 2866390147235707879420 10770288703062316941312 8 j (by decide)).trans (by decide),
      Or.inr ((modForm 2866390147235707879420 10770288703062316941312 10770288703062316941312 j (by decide)).trans (by decide))⟩

/-- Under the test rank the charged gate has rank exactly one less than the parent. -/
theorem agreementAtTestRank {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j : ℕ)
    (below : TriplingAgreementBelowWith (testRank W) P (parent deep j)) :
    P (parent deep j) ↔ P (9*(parent deep j)-1) := by
  have old := belowOld (parentUnchanged deep j) below
  have cpos : 0 < gate deep j := by cases deep <;> simp [gate] <;> omega
  have cmod : gate deep j % 9 = 1 := by
    cases deep
    · exact (modForm 230951267109699580 657366253849018368 9 j (by decide)).trans (by decide)
    · exact (modForm 2866390147235707879420 10770288703062316941312 9 j (by decide)).trans (by decide)
  have small : testRank W (gate deep j) ≤ 2 * gate deep j + 7 := by
    simp [testRank,gateDiscounted]
  have price : testRank W (gate deep j) < testRank W (parent deep j) := by
    apply lt_of_le_of_lt small
    simp only [testRank,parentUnchanged,Bool.false_eq_true,ite_false,lightParent hw]
    cases deep <;> simp [gate,parent] <;> omega
  have paid := below (gate deep j) cpos cmod price
  cases deep
  · exact (triplingClockThirteenChargedGateTwentyFour hp hw j _ _ old rfl rfl).2.mpr paid
  · exact (triplingClockThirteenChargedGateThirtyEight hp hw j _ _ old rfl rfl).2.mpr paid

private theorem offEight {z : ℕ} (h : z%8=0) : discounted z = false := by
  simp [discounted,h]

private theorem cofactorRay {d D s u v : ℕ}
    (hv : Odd v) (physical : 3^D*u = 1+8192*v)
    (tern : (2^d*u)%4782969 = 10) (small : s < 78364164096)
    (r₂ : (3^D*s)%16384 = 8193) (g₂ : Nat.gcd 16384 (3^D) = 1)
    (r₃ : (2^d*s)%4782969 = 10) (g₃ : Nat.gcd 4782969 (2^d) = 1) :
    ∃ j, u = s + 78364164096*j := by
  have h₂ : 3^D*u ≡ 3^D*s [MOD 16384] := by
    change (3^D*u)%16384 = (3^D*s)%16384
    rw [physical, r₂]
    obtain ⟨w, hw⟩ := hv
    omega
  have h₃ : 2^d*u ≡ 2^d*s [MOD 4782969] := tern.trans r₃.symm
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  have hu₃ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<4782969) h₃
  rw [g₂, Nat.div_one] at hu₂
  rw [g₃, Nat.div_one] at hu₃
  have hu := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 16384 4782969)).mp ⟨hu₂,hu₃⟩
  change u%78364164096 = s%78364164096 at hu
  rw [Nat.mod_eq_of_lt small] at hu
  refine ⟨u/78364164096, ?_⟩
  calc
    u = u%78364164096 + 78364164096*(u/78364164096) := (Nat.mod_add_div _ _).symm
    _ = s + 78364164096*(u/78364164096) := by rw [hu]

/-- Both entire profiles, for the explicitly revised induction hypothesis. -/
theorem twoProfilesAtTestRank {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (row : (d=24 ∧ D=26) ∨ (d=38 ∧ D=40))
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+8192*v)
    (below : TriplingAgreementBelowWith (testRank W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases ht : (2^24*u)%4782969=10
    · obtain ⟨j,hj⟩ := cofactorRay (d:=24) (D:=26) (s:=27531536473) hv physical ht
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have eqn : 2^24*u = parent false j := by
        rw [hj,Nat.mul_add,←Nat.mul_assoc]
        rfl
      rw [eqn] at below ⊢
      exact agreementAtTestRank hp hw false j below
    · have he : (2^24*u)%8=0 := by
        have hd : (8:ℕ) ∣ 2^24 := by decide
        exact Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _))
      have raw := belowOld (offEight he) below
      exact TriplingClockThirteenTernarySites.triplingClockThirteenDepthTwentyFourOutsideTen
        hp hw ht adm hv physical raw
  · by_cases ht : (2^38*u)%4782969=10
    · obtain ⟨j,hj⟩ := cofactorRay (d:=38) (D:=40) (s:=20855733217) hv physical ht
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have eqn : 2^38*u = parent true j := by
        rw [hj,Nat.mul_add,←Nat.mul_assoc]
        rfl
      rw [eqn] at below ⊢
      exact agreementAtTestRank hp hw true j below
    · have he : (2^38*u)%8=0 := by
        have hd : (8:ℕ) ∣ 2^38 := by decide
        exact Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _))
      have raw := belowOld (offEight he) below
      exact TriplingClockThirteenTernarySites.triplingClockThirteenDepthThirtyEightOutsideTen
        hp hw ht adm hv physical raw

/-- All newly discounted sites lie at upper clock two. -/
theorem discountedUpperClock {c : ℕ} (hc : discounted c = true) :
    ∃ u v, TriplingFiniteUpperParameters c 2 u 2 v ∧ triplingFiniteUpperPhase 2 u = 5 := by
  have h : c%64=60 := by
    simp only [discounted,decide_eq_true_eq] at hc
    rcases hc.2 with h | h
    · rw [← Nat.mod_mod_of_dvd c (by decide : 64 ∣ 657366253849018368), h]
    · rw [← Nat.mod_mod_of_dvd c (by decide : 64 ∣ 10770288703062316941312), h]
  let k := c / 64
  have hc' : c=64*k+60 := by dsimp [k]; omega
  have phase : triplingFiniteUpperPhase 2 (16*k+15)=5 := by
    have stiff : (9*(16*k+15))%4=3 := by omega
    unfold triplingFiniteUpperPhase
    norm_num at * <;> omega
  refine ⟨16*k+15,972*k+911,?_,phase⟩
  constructor
  · decide
  · rw [hc']; norm_num <;> omega
  · exact ⟨8*k+7,by omega⟩
  · decide
  · exact ⟨486*k+455,by omega⟩
  · rw [phase]; norm_num <;> omega

#print axioms originalPrices
#print axioms twoProfilesAtTestRank
#print axioms discountedUpperClock
end CollatzConjecture.TriplingClockThirteenGateDiscount
