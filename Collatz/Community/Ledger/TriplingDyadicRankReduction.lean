import Collatz.Community.Ledger.TriplingDyadicRankHighClocks
import Collatz.Community.Ledger.TriplingDyadicRankOddPhase
import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture.TriplingDyadicRankReduction

open private shallow_regular from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

/-- A positive input outside the 512-multiples has a shallow physical profile. -/
private theorem parameters {b : ℕ} (pos : 0<b) (shallow : ¬512∣b) :
    ∃ d u g v, d≤8 ∧ TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,base,odd⟩ := adaptive_exists_odd_part b pos
  have depth : d≤8 := by
    by_contra! deep
    apply shallow
    rw [base]
    exact (Nat.pow_dvd_pow 2 (by omega : 9≤d)).trans (dvd_mul_right _ _)
  let D := triplingFiniteUpperPhase d u
  have phase : D=d+2 ∨ D=d+3 := by
    dsimp [D,triplingFiniteUpperPhase]; split <;> simp
  have mod4 : 3^D*u%4=1 := by
    have ho : Odd (3^d*u) := ((by decide : Odd (3:ℕ)).pow).mul odd
    have hm := Nat.odd_iff.mp ho
    dsimp [D,triplingFiniteUpperPhase]
    split <;> rename_i ph <;> rw [pow_add,mul_comm (3^d),mul_assoc] <;> norm_num <;> omega
  have size : 9≤3^D*u :=
    (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤D)).trans
      ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ odd.pos))
  obtain ⟨g,v,fac,ov⟩ := adaptive_exists_odd_part (3^D*u-1) (by omega)
  have four : (2:ℕ)^2∣3^D*u-1 := by omega
  have ge : 2≤g := by
    by_contra! small
    exact (adaptive_not_dvd_of_short small ov) (fac ▸ four)
  exact ⟨d,u,g,v,depth,⟨by omega,base,odd,ge,ov,by change 3^D*u=1+2^g*v; omega⟩⟩

private theorem reachesStep (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem phase (d u : ℕ) :
    triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
  unfold triplingFiniteUpperPhase; split <;> simp

private theorem from_shallow {W : ℕ → ℕ}
    (deep : ∀ b, 0<b → 512∣b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1)))
    (shallow : ∀ b d u g v, 0<b → b%9=1 → d≤8 → TriplingFiniteUpperParameters b d u g v →
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (positive : 0<n) : ReachesOne n := by
  have all (rank : ℕ) : ∀ b, W b=rank → 0<b → b%9=1 → (ReachesOne b ↔ ReachesOne (9*b-1)) := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro b fee pos adm
      have below : TriplingAgreementBelowWith W ReachesOne b := fun c cp ca lt =>
        ih (W c) (lt.trans_eq fee) c rfl cp ca
      by_cases hi : 512∣b
      · exact deep b pos hi below
      obtain ⟨d,u,g,v,hd,pr⟩ := parameters pos hi
      exact shallow b d u g v pos adm hd pr below
  apply collatz_of_unitOneTripling_oneOddStep ?_ n positive
  intro r hr
  let b := (3*r+1)/4
  have pos : 0<b := by dsimp [b]; omega
  have adm : b%9=1 := by dsimp [b]; omega
  have left : shortcutStep (shortcutStep r)=b := by
    have odd : ¬Even r := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
    have even : Even ((3*r+1)/2) := Nat.even_iff.mpr (by omega)
    simp only [shortcutStep,ite_eq_right odd,ite_eq_left even]
    dsimp [b]; omega
  have right : shortcutStep (shortcutStep (3*r))=9*b-1 := by
    have odd : ¬Even (3*r) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
    have odd' : ¬Even ((3*(3*r)+1)/2) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
    simp only [shortcutStep,ite_eq_right odd,ite_eq_right odd']
    dsimp [b]; omega
  have l := (reachesStep r).trans (reachesStep (shortcutStep r))
  have rr := (reachesStep (3*r)).trans (reachesStep (shortcutStep (3*r)))
  rw [left] at l
  rw [right] at rr
  exact l.trans ((all _ b rfl pos adm).trans rr.symm)

/-- For the rank that charges multiples of 512, it suffices to compare the
two odd cofactors for every admitted parent at depths zero through eight
and clocks two through twenty-one. Each comparison is made under the
strict induction hypothesis of the same rank. -/
theorem collatz_of_short_profiles {base : ℕ → ℕ}
    (compatible : TriplingRaisedWeightCompatible base)
    (raised : ∀ b, shallowAdaptiveTriplingWeight b ≤ base b)
    (low : ∀ b d u g v, 0<b → b%9=1 → d≤8 → TriplingFiniteUpperParameters b d u g v →
      g≤21 → TriplingAgreementBelowWith (TriplingDyadicRankInterval.weight152 base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (positive : 0<n) : ReachesOne n := by
  apply from_shallow (W := TriplingDyadicRankInterval.weight152 base) _ _ n positive
  · exact fun _ pos hi => TriplingDyadicRankInterval.all_high reachesStep compatible pos hi
  · intro b d u g v pos adm hd pr below
    by_cases hc : 22≤g
    · have solved := TriplingDyadicRankHighClocks.agreement reachesStep compatible raised hc pr.odd_v
        (pr.base ▸ adm) (phase d u) pr.upper (pr.base ▸ below)
      simpa only [pr.base] using solved
    exact (triplingFiniteUpper_comparison reachesStep pr).mpr (low b d u g v pos adm hd pr (by omega) below)

/-- Under the rank raising both multiples of 512 and parents one modulo four,
only the other admitted parents at depth at most eight and clock at most
twenty-one require an odd-cofactor comparison. -/
theorem collatz_of_short_profiles_plus {base : ℕ → ℕ}
    (compatible : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v, 0<b → b%9=1 → b%4≠1 → d≤8 → TriplingFiniteUpperParameters b d u g v →
      g≤21 → TriplingAgreementBelowWith (TriplingDyadicRankOddPhase.weightPlus base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (positive : 0<n) : ReachesOne n := by
  apply from_shallow (W := TriplingDyadicRankOddPhase.weightPlus base) _ _ n positive
  · exact fun _ pos hi => TriplingDyadicRankOddPhase.agreement reachesStep compatible pos (Or.inl hi)
  · intro b d u g v pos adm hd pr below
    by_cases one : b%4=1
    · exact TriplingDyadicRankOddPhase.agreement reachesStep compatible pos (Or.inr one) below
    by_cases hc : 22≤g
    · have regular : d≠0 ∨ triplingFiniteUpperPhase d u=3 := by
        by_cases zero : d=0
        · subst d
          have physical : b=u := by simpa only [pow_zero,one_mul] using pr.base
          have off : u%4≠1 := physical ▸ one
          exact Or.inr (by simp [triplingFiniteUpperPhase,off])
        · exact Or.inl zero
      have lower := (extendedTriplingWeight_ge b).trans
        ((compatible.1 b).trans (TriplingDyadicRankOddPhase.bounds compatible b).1)
      have solved := shallow_regular reachesStep (TriplingDyadicRankOddPhase.prices compatible)
        hc hd pr.odd_v (pr.base ▸ adm) regular (phase d u) pr.upper (pr.base ▸ lower) (pr.base ▸ below)
      simpa only [pr.base] using solved
    exact (triplingFiniteUpper_comparison reachesStep pr).mpr
      (low b d u g v pos adm one hd pr (by omega) below)

#print axioms collatz_of_short_profiles
#print axioms collatz_of_short_profiles_plus

end CollatzConjecture.TriplingDyadicRankReduction
