import Collatz.Community.Ledger.PureSlopeSharpPump

namespace CollatzConjecture.PureSlopeSharpEveryMod729
open PurePeriodicPumpCatalogue PurePumpBalance PureSlopeSharpPump TriplingNineStackedThree
open private seedBounds dyadicBank from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

private theorem coefficientBounds : ∀ r : Fin 729,
    let e := PureSingleOddPumpRows.row r
    3^e.m≤e.b ∧ e.w≤e.u ∧ e.u≤6*e.w := by
  decide +kernel

def Admitted (r : Fin 729) (M n : ℕ) : Prop :=
  let e := PureSingleOddPumpRows.row r
  M*2^(e.d+n)<3^(e.m+n)

instance (r : Fin 729) (M n : ℕ) : Decidable (Admitted r M n) := by
  unfold Admitted
  infer_instance

theorem allGrades (r : Fin 729) (M : ℕ) (hm : 0<M) :
    ∃ n first period : ℕ,
      Admitted r M n ∧ (∀ j, Admitted r M j → n≤j) ∧
      0<period ∧ period≤3^(28+n) ∧ first<period ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%729=r.val ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let e := PureSingleOddPumpRows.row r
  obtain ⟨valid, depth, seed⟩ := PureSingleOddPumpRows.verified r
  obtain ⟨grade, oneStep, oneOdd, exponentBound⟩ := PureSingleOddPumpRows.shape r
  obtain ⟨bLower,uLower,uBound⟩ := coefficientBounds r
  have bBound := (seedBounds r).1
  have tariff := dyadicBank r
  have congruence : Nat.ModEq (9*3^6) ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%6561=e.b%6561
    rwa [←Nat.powMod_def]
  have valid' : Valid e := valid
  unfold Valid at valid'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,small,_,_,_,_,_,_,_,_,_,_,_⟩ := valid'
  have existsSlope : ∃ n, Admitted r M n := by
    refine ⟨16*M,?_⟩
    change M*2^(e.d+16*M)<3^(e.m+16*M)
    have large := enoughRepetitions 2 3 M (by decide)
    calc
      _ = (M*2^(16*M))*2^e.d := by rw [pow_add]; ring
      _ ≤ 3^(16*M)*2^e.d := Nat.mul_le_mul_right _ large
      _ < 3^(16*M)*3^e.m := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by rw [pow_add]; ring
  let n := Nat.find existsSlope
  have nAdmitted : Admitted r M n := Nat.find_spec existsSlope
  have nMinimal (j : ℕ) (hj : Admitted r M j) : n≤j := Nat.find_min' existsSlope hj
  have bound : e.m≤507 := by
    change e.m≤28 at exponentBound
    omega
  obtain ⟨first,firstUpper,witnesses⟩ :=
    progressionSlope e valid 6 depth congruence M n hm nAdmitted bLower bBound
      uLower uBound bound oneStep oneOdd tariff
  let period := (3:ℕ)^(e.m+e.odd*n)
  refine ⟨n,first,period,nAdmitted,nMinimal,by dsimp [period]; positivity,?_,firstUpper,?_⟩
  · change (3:ℕ)^(e.m+e.odd*n) ≤ 3^(28+n)
    have clock : e.odd=1 := oneOdd
    rw [clock,one_mul]
    apply Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
    change e.m≤28 at exponentBound
    omega
  · intro v
    obtain ⟨C,hgrade,rest⟩ := witnesses v
    change (first+period*v)%729=e.first%729 at hgrade
    exact ⟨C,hgrade.trans (by rw [grade,Nat.mod_eq_of_lt r.isLt]),rest⟩

theorem fifthZeroCount :
    ((Finset.univ : Finset (Fin 729)).filter (fun r => Admitted r 5 0)).card = 332 := by
  decide +kernel

#print axioms allGrades
#print axioms fifthZeroCount
end CollatzConjecture.PureSlopeSharpEveryMod729
