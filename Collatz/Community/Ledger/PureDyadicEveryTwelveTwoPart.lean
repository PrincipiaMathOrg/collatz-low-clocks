import Collatz.Community.Ledger.PureDyadicEveryMod4096
import Collatz.Community.Ledger.PureDyadicEveryOddResidue

namespace CollatzConjecture.PureDyadicEveryTwelveTwoPart
open Function TriplingNineStackedThree PureFixedOffsetRelay
open PureDyadicMissingGrade35 (gapSix)
open private choosePhase periodBound from Collatz.Community.Ledger.PureDyadicEveryOddResidue

/-- Lift the fixed-template dyadic certificate through any odd part of a
grade modulus, with an explicit upper bound on the resulting period. -/
theorem everyResidue (bits M r : ℕ) (bitsBound : bits ≤ 12) (odd : M%2=1) :
    ∃ first depth lower upper : ℕ,
      first < M*2^depth ∧ 12 ≤ depth ∧ depth ≤ 45 ∧ lower ≤ 48 ∧ upper ≤ 48 ∧
      ∀ v : ℕ,
      let t := first+M*2^depth*v
      let C := gapSix.donor t
      let B := parent t
      t % (2^bits*M) = r % (2^bits*M) ∧ 0 < C ∧ 64*C < B ∧
      shortcutStep^[lower+gapSix.exponent t] C =
        shortcutStep^[lower+PureDyadicShiftedDonor.clock t] B ∧
      shortcutStep^[upper+gapSix.exponent t] (9*C-1) =
        shortcutStep^[upper+PureDyadicShiftedDonor.clock t] (9*B-1) ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let j : Fin 4096 := ⟨r%4096, Nat.mod_lt _ (by decide)⟩
  obtain ⟨base,depth,lower,upper,hbase,depthMin,depthMax,hl,hu,all⟩ :=
    PureDyadicEveryMod4096.everyResidue j
  obtain ⟨a,ha,am⟩ := choosePhase M base depth r odd
  let first := base+2^depth*a
  refine ⟨first,depth,lower,upper,periodBound hbase ha,depthMin,depthMax,hl,hu,?_⟩
  intro v
  let t := base+2^depth*(a+M*v)
  have reindex : first+M*2^depth*v=t := by unfold first t; ring
  obtain ⟨phase,pos,size,low,high,paid⟩ := all (a+M*v)
  have phase4096 : Nat.ModEq 4096 t r := phase
  have div : 2^bits ∣ (4096:ℕ) := Nat.pow_dvd_pow 2 bitsBound
  have phaseOdd : Nat.ModEq M t r := by
    change (base+2^depth*(a+M*v))%M=r%M
    rw [show base+2^depth*(a+M*v)=(base+2^depth*a)+M*(2^depth*v) by ring,
      Nat.add_mul_mod_self_left]
    exact am
  have cop : Nat.Coprime 2 M := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have phaseAll : Nat.ModEq (2^bits*M) t r :=
    (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_left bits)).mp
      ⟨phase4096.of_dvd div, phaseOdd⟩
  dsimp only
  rw [reindex]
  exact ⟨phaseAll,pos,size,low,high,paid⟩

#print axioms everyResidue
end CollatzConjecture.PureDyadicEveryTwelveTwoPart
