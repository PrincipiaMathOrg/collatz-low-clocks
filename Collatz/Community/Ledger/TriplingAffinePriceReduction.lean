import Collatz.Community.Ledger.TriplingDyadicRankMiddleClocks
import Collatz.Community.Ledger.TriplingDyadicMaskProfiles
import Collatz.Community.Ledger.TriplingClockThirteenRankPort

namespace CollatzConjecture.TriplingAffinePriceReduction

open TriplingAffinePriceBank TriplingDyadicMaskProfiles
open private from_shallow reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction

open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- At depth seven in the second phase, the same comparison gate pays the
upper cofactor at every clock from eight onward. For u = 203 + 2304k, the
gate is (243u − 1)/8 and the interval donor is (81u − 3)/8. -/
theorem depth_seven_cofactors {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {g u v : ℕ} (clock : 8≤g) (adm : (2^7*u)%9=1) (shape : 3^9*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^7*u)) : P u ↔ P v := by
  have h := shape
  rw [show g=8+(g-8) by omega, pow_add, Nat.mul_assoc] at h
  change 19683*u=1+256*(2^(g-8)*v) at h
  change (128*u)%9=1 at adm
  have binary : 19683*u ≡ 19683*203 [MOD 256] := by
    change (19683*u)%256=(19683*203)%256
    rw [h, Nat.add_mul_mod_self_left]
  have ternary : 128*u ≡ 128*203 [MOD 9] := adm
  have residue := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 256)).mp
    ⟨ternary.cancel_left_of_coprime (by decide),binary.cancel_left_of_coprime (by decide)⟩
  change u%2304=203 at residue
  let k := u/2304
  have form : u=203+2304*k := (Nat.mod_add_div u 2304).symm.trans
    (congrArg (fun r => r+2304*(u/2304)) residue)
  have x : 15608+177147*k=2^(g-8)*v := by clear * -h form; omega
  have off : (2^7*u)%512=384 := by change (128*u)%512=384; clear * -form; omega
  have room : 512*u≤rank base (2^7*u) := by
    rw [rank]
    split
    · exact (show 512*u≤152*(2^7*u) by omega).trans (le_max_right ..)
    · rw [ite_eq_left (Or.inr off)]
      exact (show 512*u≤4*(2^7*u) by omega).trans (le_max_right ..)
  have gate : checkExit maskRule 15608 177147 6 38 [3,0,0,0,3,5,1,3]=true := by decide
  have cost : 6*(15608+177147*k)≤512*u := by clear * -form; omega
  obtain ⟨y,hy,price,join⟩ := exit_sound hp (prices hb) gate k (cost.trans room) below
  have low := initial_interval hp (prices hb) below
    (show 0<u by clear * -form; omega) (show 38*u<rank base (2^7*u) by clear * -form room; omega)
  have high := initial_interval hp (prices hb) below hy (price.trans_le (cost.trans room))
  rw [x] at join
  exact low.trans (high.symm.trans (join.symm.trans (labels hp (shortcutFork_halvings (g-8) v))))

/-- For the common affine price bank, it suffices to compare the two odd
cofactors at clocks two through twelve and depths zero through seven.
At depth seven only the second phase and clocks at most seven enter the
hypothesis. Every comparison uses strict induction under the same rank. -/
theorem collatz_of_short_profiles {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v, 0<b → b%9=1 → b%4≠1 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤12 →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (positive : 0<n) : ReachesOne n := by
  apply from_shallow (W := rank base) _ _ n positive
  · intro b pos deep below
    have div : 256∣b := (by decide : 256∣512).trans deep
    exact mask_agreement reachesStep hb pos (Or.inl (Nat.mod_eq_zero_of_dvd div)) below
  · intro b d u g v pos adm hd pr below
    obtain rfl : b=2^d*u := pr.base
    by_cases marked : mask (2^d*u)
    · exact mask_agreement reachesStep hb pos marked below
    have off : (2^d*u)%4≠1 := fun h => marked (Or.inr (Or.inr h))
    have ph := phase d u
    by_cases high : 22≤g
    · exact high_clocks reachesStep hb high pr.odd_v adm ph pr.upper below
    by_cases outer : 8≤d ∨ (d=7 ∧ triplingFiniteUpperPhase d u=10)
    · exact profile_agreement reachesStep hb pr.halving_ge pr.upper
        (outer.imp_right Or.inl) below
    by_cases seven : d=7 ∧ 8≤g
    · obtain ⟨rfl,clock⟩ := seven
      have p9 : triplingFiniteUpperPhase 7 u=9 := by omega
      exact (triplingFiniteUpper_comparison reachesStep pr).mpr
        (depth_seven_cofactors reachesStep hb clock adm (p9 ▸ pr.upper) below)
    have regular : 1≤d ∨ triplingFiniteUpperPhase d u=3 := by
      by_cases hd' : 1≤d
      · exact Or.inl hd'
      · obtain rfl : d=0 := by omega
        simp only [pow_zero,one_mul] at off
        exact Or.inr (by simp [triplingFiniteUpperPhase,off])
    by_cases special : d=0 ∧ g=13
    · obtain ⟨rfl,rfl⟩ := special
      have p3 : triplingFiniteUpperPhase 0 u=3 := by omega
      simp only [pow_zero,one_mul] at adm below ⊢
      exact TriplingClockThirteenRankPort.physical reachesStep hb adm pr.odd_v (p3 ▸ pr.upper) below
    apply (triplingFiniteUpper_comparison reachesStep pr).mpr
    by_cases middle : 13≤g
    · have budget := (extendedTriplingWeight_ge (2^d*u)).trans
        ((hb.1 _).trans (bounds hb _).1)
      obtain ⟨lower,upper⟩ := TriplingDyadicRankMiddleClocks.cofactors reachesStep (prices hb)
        hd middle (by omega) pr.odd_v (by omega) regular ph adm pr.upper budget
        (fun _ pos fee => initial_interval reachesStep (prices hb) below pos fee) below
      exact lower.trans upper.symm
    exact low _ d u g v pos adm off (by omega) pr (by omega) (by omega) below

#print axioms depth_seven_cofactors
#print axioms collatz_of_short_profiles
end CollatzConjecture.TriplingAffinePriceReduction
