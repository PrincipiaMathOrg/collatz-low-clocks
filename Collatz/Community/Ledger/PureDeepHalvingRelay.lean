import Collatz.Community.Ledger.PureCanonicalHalvingCylinder
import Collatz.Community.Ledger.PureScaledOffsetEveryMod384Cap34

namespace CollatzConjecture.PureDeepHalvingRelay
open Function TriplingNineStackedThree PureScaledOffsetRelay
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private phaseInRow exactDonor from Collatz.Community.Ledger.PureScaledOffsetRelay
open private ninePeriod from Collatz.Community.Ledger.PureCanonicalHalvingCylinder

set_option exponentiation.threshold 1400000
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def donorTemplate : Template := PureScaledOffsetEveryMod384Cap34.templates 16
def grade (v : ℕ) : ℕ := 1503125740 + donorTemplate.scale*2^18*v

theorem gradeFormula (v : ℕ) : grade v = 1503125740+5159780352*v := by
  unfold grade
  rw [show donorTemplate.scale*2^18 = 5159780352 by decide +kernel]

private theorem valid : donorTemplate.Valid :=
  PureScaledOffsetEveryMod384Cap34.validTemplate 16

private theorem low : OffsetCheck 2 (donorTemplate.lowerExp+66*1503125740)
    (808-donorTemplate.lowerExp) 1 1 := by decide +kernel

private theorem high : OffsetCheck 21 (donorTemplate.upperExp+42*1503125740)
    (517-donorTemplate.upperExp) donorTemplate.upperDeficit 17 := by decide +kernel

theorem receipts (v : ℕ) :
    let t := grade v
    let C := donorTemplate.donor t
    let B := parent t
    let A := 809+66*t
    0 < C ∧ C%576=244 ∧ 4*C<B ∧ 19683*C+281252=2^(823+66*t) ∧
    2^(A-1) ≤ C ∧ C < 2^A ∧
    shortcutStep^[16+A] C = shortcutStep^[2+PureDyadicShiftedDonor.clock t] B ∧
    shortcutStep^[35+A] (9*C-1) = shortcutStep^[21+PureDyadicShiftedDonor.clock t] (9*B-1) ∧
    ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := grade v
  let s := donorTemplate
  have phase : 1503125740%s.scale = s.phase := by decide
  have loc : t = s.phase+s.scale*(1503125740/s.scale+2^18*v) :=
    phaseInRow 1503125740 18 v phase
  have size := (purchases valid 1503125740 2 21 18 phase (by decide) (by decide)
    (by decide) (by decide) low high v (P := fun _ => True) (fun _ => Iff.rfl)).1
  have ⟨lower,upper⟩ := contacts valid 1503125740 2 21 18 phase (by decide) (by decide)
    (by decide) (by decide) low high v
  have window := donorWindow valid (1503125740/s.scale+2^18*v) 14
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  change 2^(s.exponent (s.phase+s.scale*(1503125740/s.scale+2^18*v))-14-1) ≤
    s.donor (s.phase+s.scale*(1503125740/s.scale+2^18*v)) ∧
    s.donor (s.phase+s.scale*(1503125740/s.scale+2^18*v)) <
      2^(s.exponent (s.phase+s.scale*(1503125740/s.scale+2^18*v))-14) at window
  rw [←loc] at window
  have exp : s.exponent t = 823+66*t := rfl
  have expShift : s.exponent t - 14 = 809+66*t := by omega
  rw [expShift] at window
  have pos : 0 < s.donor t := by unfold Template.donor; omega
  have row : s.donor t%576 = 244 := by
    unfold Template.donor
    rw [Nat.add_mod]
    simp [Nat.mul_mod]
  have coordinate : s.scale*s.donor t+s.offset=2^(s.exponent t) := by
    rw [loc]
    exact exactDonor valid _
  change 19683*s.donor t+281252=2^(823+66*t) at coordinate
  have lc : 2+s.exponent t=16+(809+66*t) := by omega
  have uc : 21+s.exponent t=35+(809+66*t) := by omega
  change shortcutStep^[2+s.exponent t] (s.donor t) = _ at lower
  change shortcutStep^[21+s.exponent t] (9*s.donor t-1) = _ at upper
  rw [lc] at lower
  rw [uc] at upper
  exact ⟨pos,row,size,coordinate,window.1,window.2,lower,upper,fun inv =>
    (purchases valid 1503125740 2 21 18 phase (by decide) (by decide)
      (by decide) (by decide) low high v inv).2⟩

private theorem lift (n : ℕ) : ∃ first < (2:ℕ)^n, 2^n ∣ 189221+649539*first := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨first,hfirst,q,hq⟩ := ih
    have power : (2:ℕ)^(n+1)=2*2^n := by rw [pow_succ]; ring
    by_cases even : q%2=0
    · refine ⟨first, by rw [power]; omega, q/2, ?_⟩
      rw [power,hq]
      calc
        _ = 2^n*(2*(q/2)) := congrArg ((2:ℕ)^n * ·) (by omega)
        _ = _ := by ring
    · refine ⟨first+2^n, by rw [power]; omega, (q+649539)/2, ?_⟩
      rw [power]
      calc
        _ = (189221+649539*first)+2^n*649539 := by ring
        _ = 2^n*(q+649539) := by rw [hq]; ring
        _ = 2^n*(2*((q+649539)/2)) := by congr 1; omega
        _ = _ := by ring

/-- The explicitly paying family meets arbitrarily deep initial halving cylinders. -/
theorem everyDepth (n : ℕ) : ∃ first < (2:ℕ)^n, ∀ w : ℕ,
    2^(n+21) ∣ ((3:ℕ)^(808+66*grade (first+2^n*w))-1) := by
  obtain ⟨first,hfirst,k,hk⟩ := lift n
  obtain ⟨q,hq⟩ := ninePeriod (n+18)
  have unit : Nat.ModEq (2^(n+21)) ((9:ℕ)^(2^(n+18))) 1 := by
    change (9:ℕ)^(2^(n+18))%2^(n+21)=1%2^(n+21)
    rw [hq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),Nat.add_zero,Nat.mod_mod]
  refine ⟨first,hfirst,fun w => ?_⟩
  let t := grade (first+2^n*w)
  have exponent : 808+66*t=2*(2^(n+18)*(k+649539*w)) := by
    calc
      _ = 2*(2^18*((189221+649539*first)+2^n*(649539*w))) := by
        dsimp only [t]
        rw [gradeFormula]
        ring
      _ = _ := by rw [hk,pow_add (2:ℕ) n 18]; ring
  change 2^(n+21) ∣ ((3:ℕ)^(808+66*t)-1)
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (3:ℕ)^(808+66*t) from
    Nat.succ_le_of_lt (by positivity))).mp
  rw [exponent,pow_mul (3:ℕ) 2,pow_mul]
  simpa only [one_pow,show (3:ℕ)^2=9 by decide] using (unit.pow (k+649539*w)).symm

#print axioms receipts
#print axioms everyDepth
end CollatzConjecture.PureDeepHalvingRelay
