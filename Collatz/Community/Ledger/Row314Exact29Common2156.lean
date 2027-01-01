import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact29Common2156
open Row314DirectAffineCoupons
open Row314Shared54Coupons (priced carry_price)
open Row314RunOneSourceOriginalClient (Witness)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev t (n : ℕ) := 1078 + 2187*n
abbrev issuer (n : ℕ) := 39920627478251314 + 129850124217090048*t n
abbrev sourceIndex (n : ℕ) := 40296 + 131072*t n
abbrev tubeIndex (n : ℕ) := 321148848 + 1162261467*sourceIndex n
abbrev buyer (n : ℕ) := 82 + 576*(14923 + 16384*tubeIndex n)

private theorem wallet0 (k : ℕ) : stock (42916665056550191275670578 + 174085318024506601157689344 * k) = (42916665056550191275670578 + 174085318024506601157689344 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4547613467804611128 + 18446744073709551616 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_188,.of729_188,Row314FootRank.b729_188[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(4547613467804611128 + 18446744073709551616 * k)) % 21233664 = 26715538 % 21233664
    omega
  · change (42916665056550191275670578 + 174085318024506601157689344 * k) = 12287026+9437184*(4547613467804611128 + 18446744073709551616 * k)
    omega


private theorem section0 (k : ℕ) : Witness (issuer (0+2*k)) := by
  have addr : issuer (0+2*k) = val (140018354533501323058,567964443325551869952) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(140018354533501323058,567964443325551869952)) (d:=(42916665056550191275670578,174085318024506601157689344)) (hs:=42) (hd:=84) (fee:=1) (cross:=false)
  · intro j
    change stock (42916665056550191275670578+174085318024506601157689344*j) ≤ 1 * (42916665056550191275670578+174085318024506601157689344*j)
    simpa only [Nat.one_mul] using (wallet0 j).le
  · decide +kernel

private theorem wallet1 (k : ℕ) : stock (8317396740403423478688975154 + 22282920707136844948184236032 * k) = (8317396740403423478688975154 + 22282920707136844948184236032 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),(13770985504659386936 + 36893488147419103232 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_188,.of729_188,Row314FootRank.b729_188[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(13770985504659386936 + 36893488147419103232 * k)) % 21233664 = 26715538 % 21233664
    omega
  · change (8317396740403423478688975154 + 22282920707136844948184236032 * k) = 786368818+603979776*(13770985504659386936 + 36893488147419103232 * k)
    omega


private theorem section1 (k : ℕ) : Witness (issuer (1+4*k)) := by
  have addr : issuer (1+4*k) = val (424000576196277258034,1135928886651103739904) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(424000576196277258034,1135928886651103739904)) (d:=(8317396740403423478688975154,22282920707136844948184236032)) (hs:=43) (hd:=91) (fee:=1) (cross:=false)
  · intro j
    change stock (8317396740403423478688975154+22282920707136844948184236032*j) ≤ 1 * (8317396740403423478688975154+22282920707136844948184236032*j)
    simpa only [Nat.one_mul] using (wallet1 j).le
  · decide +kernel

private theorem carry2 (k : ℕ) : stock (912133926279930278315453842 + 1044511908147039606946136064 * k) = 2^30 * (912133926279930278315453842 + 1044511908147039606946136064 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (12025203129667049567635378 + 13770420664047885443137536 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace81_20,.breplace81_20,Row314IndependentOwnOne.replace81_20[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(251701012331007331 + 288230376151711744 * k),?_⟩
    change (12025203129667049567635378 + 13770420664047885443137536 * k) = 59656114 + 47775744 * (251701012331007331 + 288230376151711744 * k)
    omega
  have edge : Row314CarrySix.Edge (12025203129667049567635378 + 13770420664047885443137536 * k) (912133926279930278315453842 + 1044511908147039606946136064 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b27_13,Row314FootRank.b27_13[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(96653188735106815582 + 110680464442257309696 * k),?_,?_⟩
    · change (12025203129667049567635378 + 13770420664047885443137536 * k) = 185266 + 124416 * (96653188735106815582 + 110680464442257309696 * k)
      omega
    · change (912133926279930278315453842 + 1044511908147039606946136064 * k) = 14052754 + 9437184 * (96653188735106815582 + 110680464442257309696 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b27_13,.of27_13,by decide +kernel,Row314FootRank.b27_13[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (912133926279930278315453842 + 1044511908147039606946136064 * k) % 9437184 = 14052754 % 9437184
    omega
  · exact Or.inr ⟨(12025203129667049567635378 + 13770420664047885443137536 * k), Or.inl unit, edge⟩


private theorem section2 (k : ℕ) : Witness (issuer (3+4*k)) := by
  have addr : issuer (3+4*k) = val (991965019521829127986,1135928886651103739904) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(991965019521829127986,1135928886651103739904)) (d:=(912133926279930278315453842,1044511908147039606946136064)) (hs:=43) (hd:=85) (fee:=(2^30)) (cross:=false)
  · intro j
    change stock (912133926279930278315453842+1044511908147039606946136064*j) ≤ (2^30) * (912133926279930278315453842+1044511908147039606946136064*j)
    simpa only [Nat.one_mul] using (carry2 j).le
  · decide +kernel

theorem witness (n : ℕ) : Witness (issuer n) := by
  by_cases even : n%2=0
  · have rep : issuer n=issuer (0+2*(n/2)) := congrArg issuer (by omega)
    rw [rep]; exact section0 _
  · by_cases one : n%4=1
    · have rep : issuer n=issuer (1+4*(n/4)) := congrArg issuer (by omega)
      rw [rep]; exact section1 _
    · have rep : issuer n=issuer (3+4*(n/4)) := congrArg issuer (by omega)
      rw [rep]; exact section2 _

theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer n)) :
    ThreeLowPairRank.Q P (buyer n) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex n) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex n := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex n=issuer n := by
    dsimp [sourceIndex,t,issuer]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness n)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact29Common2156
