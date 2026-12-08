import Collatz.Community.Ledger.TriplingClockThirteenHundredAdaptiveThirty
import Collatz.Community.Ledger.TriplingClockFourCofactors

/-! Complete physical depth-thirty, phase-two, upper-clock-thirteen price ray
B ≡ 10 mod 3^15. Both signed neighbors are funded at the original parent. -/
namespace CollatzConjecture.TriplingClockThirteenDepthThirtyTenModThreeFifteen

open Function TriplingClockFourCofactors
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private def B (j : ℕ) := 225740723915988140032+252428641478023053312*j
private def A (j : ℕ) := 97850710094059188720+109418989131512359209*j
private def C (j : ℕ) := 169305542936991105022+189321481108517289984*j

private theorem affine (n a s b v j : ℕ)
    (ok : s%2^n=0 ∧ shortcutStep^[n] a=b ∧ shortcutSlope n a*(s/2^n)=v) :
    shortcutStep^[n] (a+s*j)=b+v*j := by
  obtain ⟨hm,hb,hv⟩ := ok
  have hs : 2^n*(s/2^n)=s := by have h := Nat.mod_add_div s (2^n); omega
  rw [show a+s*j=a+2^n*((s/2^n)*j) by rw [←Nat.mul_assoc,hs],
      shortcutIterate_add_pow,hb,←Nat.mul_assoc,hv]

private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (n a : ℕ) :
    P a ↔ P (shortcutStep^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def word (s : String) := s.toList.map fun c => match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private theorem paidRay {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (B j)) (x : Form) (w : String)
    (pass : checkRelativeRoute (225740723915988140032,252428641478023053312) x 38 (word w)=true) :
    P (value x j) ↔ P 1 := by
  obtain ⟨y,pos,fee,labels⟩ := relative_route_sound hp hw pass j below
  exact labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private theorem everyRow {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (B j)) :
    P (B j) ↔ P (9*B j-1) := by
  have rank : B j ≤ W (B j) := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have low := label hp 30 (B j)
  rw [show shortcutStep^[30] (B j)=210237432193+235092492288*j from
    affine 30 225740723915988140032 252428641478023053312 210237432193 235092492288 j (by decide +kernel)] at low
  have lowPaid := low.trans (TriplingInitialInterval38.initial_interval hp hw below (by omega)
    ((show 38*(210237432193+235092492288*j)<B j by unfold B; omega).trans_le rank))
  have price : W (C j) ≤ C j := TriplingAffineRoute.light_sound hw
    (by decide : TriplingAffineRoute.light (169305542936991105022,189321481108517289984)=true) j
  have gate := below (C j) (by unfold C; omega) (by unfold C; omega)
    (price.trans_lt ((show C j < B j by unfold C B; omega).trans_le rank))
  have l := label hp 44 (9*B j-1)
  have c := label hp 42 (C j)
  have r := label hp 42 (9*C j-1)
  rw [show 9*B j-1=2031666515243893260287+2271857773302207479808*j by unfold B; omega,
      affine 44 2031666515243893260287 2271857773302207479808 71333167658569148576792 79766443076872509863361 j (by decide +kernel)] at l
  rw [show shortcutStep^[42] (C j)=71333167658569148576792+79766443076872509863361*j from affine 42 169305542936991105022 189321481108517289984 71333167658569148576792 79766443076872509863361 j (by decide +kernel)] at c
  rw [show 9*C j-1=1523749886432919945197+1703893329976655609856*j by unfold C; omega,
      affine 42 1523749886432919945197 1703893329976655609856 293552130282177566159 328256967394537077627 j (by decide +kernel)] at r
  have native : P (9*B j-1) ↔ P (3*A j-1) := by
    rw [show 9*B j-1=2031666515243893260287+2271857773302207479808*j by unfold B; omega,
        show 3*A j-1=293552130282177566159+328256967394537077627*j by unfold A; omega]
    rw [show 9*C j-1=1523749886432919945197+1703893329976655609856*j by unfold C; omega] at gate
    exact l.trans (c.symm.trans (gate.trans r))
  have left := paidRay hp hw j below (97850710094059188719,109418989131512359209) "IIDIDDIIRH" (by decide +kernel)
  have right := paidRay hp hw j below (880656390846532698479,984770902183611232881) "IIIIDIDROOHODDIRHOOOOOIIIIIDDIDIDDIDIIIIIIIIII" (by decide +kernel)
  rw [show value (97850710094059188719,109418989131512359209) j=A j-1 by unfold value A; simp only; omega] at left
  rw [show value (880656390846532698479,984770902183611232881) j=9*A j-1 by unfold value A; simp only; omega] at right
  obtain ⟨n,w,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (show A j≠0 by unfold A; omega)
  obtain ⟨one,two⟩ := TriplingClockThirteenHundredAdaptiveThirty.signedThreeChoice hp shape odd
  by_cases p : (3^n*w)%4=3
  · exact lowPaid.trans ((native.trans ((one p).trans left)).symm)
  · exact lowPaid.trans ((native.trans ((two p).trans right)).symm)

/-- The entire price progression at (d,D,g)=(30,32,13), for arbitrary compatible
W and shortcut-invariant P under agreement strictly below the original B. -/
theorem triplingClockThirteenDepthThirtyPhysicalTenModThreeFifteen
    {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {b u v : ℕ} (base : b=2^30*u)
    (physical : 3^32*u=1+2^13*v) (odd : Odd v) (charge : b%14348907=10)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have eq : 3^32*u ≡ 3^32*8577 [MOD 16384] := by
    change (3^32*u)%16384=8193
    rw [physical]
    obtain ⟨t,ht⟩ := odd
    clear * - ht; omega
  have ue := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 (3^32)) eq
  have binary : b ≡ 225740723915988140032 [MOD 17592186044416] := by
    rw [base]
    exact (ue.mul_left' (2^30)).trans (by decide)
  have trit : b ≡ 225740723915988140032 [MOD 14348907] := charge
  have comb := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 17592186044416 14348907)).mp ⟨binary,trit⟩
  change b%252428641478023053312=225740723915988140032%252428641478023053312 at comb
  rw [Nat.mod_eq_of_lt (by decide : 225740723915988140032 < 252428641478023053312)] at comb
  let j := b/252428641478023053312
  have param : B j=b := by
    change 225740723915988140032+252428641478023053312*(b/252428641478023053312)=b
    rw [←comb,Nat.mod_add_div]
  exact param ▸ everyRow hp hw j (by rwa [param])

#print axioms triplingClockThirteenDepthThirtyPhysicalTenModThreeFifteen
end CollatzConjecture.TriplingClockThirteenDepthThirtyTenModThreeFifteen
