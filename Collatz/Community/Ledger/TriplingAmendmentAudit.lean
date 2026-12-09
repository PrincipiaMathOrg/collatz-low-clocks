import Collatz.Ledger.TriplingLowSecondaryWidthOneDispatch
namespace CollatzConjecture.TriplingAmendmentAudit

def raised (J n : ℕ) : ℕ :=
  if n % 2^J = 0 then 1048576*n else extendedTriplingWeight n

/-- A depth-one physical parent and its quarter gate violate the transported unit-price
implication for every proposed cutoff in the specified range. -/
theorem width_one_failure (J : ℕ) (lo : 9≤J) (hi : J≤21) :
    let B:=1040658596254
    let c:=69455577088
    B%9=1 ∧ B%4=2 ∧ TriplingLowSecondaryWidthOneCovered B ∧
    TriplingLowSecondaryQuarterFits B c ∧ c= (3*(3^2*82317720993)+5)/32 ∧
    c%4194304=2097152 ∧ extendedTriplingWeight c=c ∧
    raised J B=B ∧ raised J c=1048576*c ∧ ¬ raised J c<raised J B := by
  dsimp only
  have covered : TriplingLowSecondaryWidthOneCovered 1040658596254 := by
    refine ⟨1,0,2,4,520329298127,3512222762357,329270883971,2,82317720993,
      by decide,by decide,by decide,by decide,by decide,⟨1756111381178,by decide⟩,
      ⟨164635441985,by decide⟩,by decide,by decide,by decide +kernel,by decide +kernel,
      by decide,⟨41158860496,by decide⟩,by decide,Or.inr ⟨by decide,?_⟩⟩
    exact Or.inr ⟨by decide +kernel,by decide +kernel,Or.inl (by decide),by decide⟩
  have div : 2^J ∣ 69455577088 :=
    (Nat.pow_dvd_pow 2 hi).trans (by decide : 2^21 ∣ 69455577088)
  have off : 1040658596254%2^J≠0 := by
    intro bad
    have bad4 : 2^2∣1040658596254 := (Nat.pow_dvd_pow 2 (show 2≤J by omega)).trans (Nat.dvd_of_mod_eq_zero bad)
    exact (by decide : ¬2^2∣1040658596254) bad4
  rw [raised,ite_eq_right off,raised,ite_eq_left (Nat.mod_eq_zero_of_dvd div)]
  refine ⟨by decide,by decide,covered,Or.inr ⟨by decide +kernel,by decide +kernel,Or.inl (by decide),by decide⟩,
    by decide,by decide,by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩

#print axioms width_one_failure
end CollatzConjecture.TriplingAmendmentAudit
