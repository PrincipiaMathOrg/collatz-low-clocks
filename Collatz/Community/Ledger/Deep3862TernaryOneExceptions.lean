import Collatz.Community.Ledger.TriplingClockFourCofactors
import Collatz.Community.Ledger.TriplingClockFourTernaryOne

namespace CollatzConjecture
open TriplingClockFourCofactors
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The Minus17 surcharge on the original helper is bypassed by a light route. -/
theorem deep3862TernaryOneMinus17ExceptionUpperPaid {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (below : TriplingAgreementBelowWith W P (31854573334+58773123072*t)) :
    P (10078986095+18596183472*t) ↔ P 1 := by
  obtain ⟨y, pos, cap, path⟩ := relative_route_sound hp hw
    (parent:=(31854573334,58773123072)) (start:=(10078986095,18596183472)) (fee:=38)
    (w:=[0,0,0,0,3,0,5,0,0,0,3,3,3,3,3,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,1,1,1]) (by decide) t below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

/-- The Plus1 surcharge on the original helper is bypassed by a light route. -/
theorem deep3862TernaryOnePlus1ExceptionUpperPaid {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (below : TriplingAgreementBelowWith W P (516560662+58773123072*t)) :
    P (163443023+18596183472*t) ↔ P 1 := by
  obtain ⟨y, pos, cap, path⟩ := relative_route_sound hp hw
    (parent:=(516560662,58773123072)) (start:=(163443023,18596183472)) (fee:=38)
    (w:=[3,0,4,3,0,0,3,0,3,3,0,3,5,1,2,1,1,1,1,2,1,2,1]) (by decide) t below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

/-- Every upper arm on k=10+12j is funded, including both ternary surcharges. -/
theorem deep3862TernaryOneCompleteUpperPaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (96022+110592*j)) : P (30383+34992*j) ↔ P 1 := by
  by_cases hm : (8002+9216*j)%4782969=4782952
  · have hj : j=288036+531441*(j/531441) := by omega
    rw [show 30383+34992*j=10078986095+18596183472*(j/531441) by omega]
    apply deep3862TernaryOneMinus17ExceptionUpperPaid hp hw
    rwa [←show 96022+110592*j=31854573334+58773123072*(j/531441) by omega]
  by_cases h1 : (8002+9216*j)%4782969=1
  · have hj : j=4670+531441*(j/531441) := by omega
    rw [show 30383+34992*j=163443023+18596183472*(j/531441) by omega]
    apply deep3862TernaryOnePlus1ExceptionUpperPaid hp hw
    rwa [←show 96022+110592*j=516560662+58773123072*(j/531441) by omega]
  exact triplingClockFour_ternaryOne_upperPaid hp hw j h1 hm below

/-- The original ranked parent comparison on the complete residue k=10 modulo 12. -/
theorem deep3862TernaryOneCompleteParentAgreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : k%12=10)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  have ek : k=10+12*(k/12) := by omega
  have upper := deep3862TernaryOneCompleteUpperPaid hp hw (k/12)
    (by rwa [←show 3862+9216*k=96022+110592*(k/12) by omega])
  have lower := lower_two hp hw k (by omega) below
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega)
    (by decide) (by decide)).mpr
  rw [show 30383+34992*(k/12)=1+2*(611+1458*k) by omega] at upper
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h (upper.trans lower.symm)

/-- The other three binary index classes already agree by the landed depth-one theorem. -/
theorem deep3862AllKOneModThreeParentAgreement {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : k%3=1)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  by_cases h : k%4=2
  · exact deep3862TernaryOneCompleteParentAgreement hp hw k (by omega) below
  · exact TriplingDepthOneClockFour.agreement hp hw k (Or.inl h) below

#print axioms deep3862AllKOneModThreeParentAgreement
#print axioms deep3862TernaryOneMinus17ExceptionUpperPaid
#print axioms deep3862TernaryOnePlus1ExceptionUpperPaid
#print axioms deep3862TernaryOneCompleteUpperPaid
#print axioms deep3862TernaryOneCompleteParentAgreement
end CollatzConjecture
