import Collatz.Community.Ledger.PureScaledOffsetRelay

namespace CollatzConjecture.PureDeepHalvingEveryMod27
open Function TriplingNineStackedThree PureScaledOffsetRelay
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private phaseInRow from Collatz.Community.Ledger.PureScaledOffsetRelay

set_option exponentiation.threshold 20000
set_option maxRecDepth 160000
set_option maxHeartbeats 65000000

def templates : Fin 27 → Template := ![
  ⟨13, 830, 35701348, 146448, 807, 516, 61, 4⟩,
  ⟨12, 829, 16466636, 307099, 807, 516, 61, 4⟩,
  ⟨15, 833, 347492804, 3431270, 807, 515, 25, 4⟩,
  ⟨16, 835, 1462552652, 27017013, 807, 515, 25, 4⟩,
  ⟨14, 832, 186039916, 3970300, 807, 515, 25, 4⟩,
  ⟨16, 835, 1112872268, 883256, 807, 516, 61, 4⟩,
  ⟨12, 829, 14883212, 444480, 807, 515, 25, 4⟩,
  ⟨13, 830, 35553892, 883339, 807, 516, 61, 4⟩,
  ⟨15, 833, 335106500, 7351379, 807, 515, 25, 4⟩,
  ⟨16, 835, 1132262732, 26004735, 807, 516, 61, 4⟩,
  ⟨13, 829, 22679012, 837307, 807, 515, 25, 4⟩,
  ⟨14, 832, 131552044, 174404, 807, 516, 61, 4⟩,
  ⟨18, 838, 9172983724, 123534705, 807, 516, 61, 4⟩,
  ⟨16, 835, 1110512972, 6738079, 807, 516, 61, 4⟩,
  ⟨16, 835, 1112208716, 10305806, 807, 516, 61, 4⟩,
  ⟨11, 827, 4401284, 70404, 807, 516, 61, 4⟩,
  ⟨11, 827, 4327556, 101104, 807, 516, 61, 4⟩,
  ⟨13, 829, 23268836, 424025, 807, 515, 25, 4⟩,
  ⟨14, 832, 122807788, 130536, 807, 516, 61, 4⟩,
  ⟨9, 823, 281252, 13762, 807, 516, 61, 4⟩,
  ⟨16, 835, 1110439244, 10947845, 807, 516, 61, 4⟩,
  ⟨14, 831, 74533292, 1441119, 807, 516, 61, 4⟩,
  ⟨14, 831, 73353644, 3988057, 807, 516, 61, 4⟩,
  ⟨13, 830, 35406436, 1324481, 807, 516, 61, 4⟩,
  ⟨14, 831, 74975660, 4385040, 807, 516, 61, 4⟩,
  ⟨14, 831, 73796012, 666817, 807, 516, 61, 4⟩,
  ⟨12, 829, 17408972, 83645, 807, 516, 61, 4⟩
]

private theorem modularBase (i : Fin 27) :
    let s := templates i
    Nat.powMod 2 (s.exponent s.phase) (576*s.scale) = (s.offset+s.scale*244)%(576*s.scale) := by
  fin_cases i <;> decide +kernel

private theorem modularLoop (i : Fin 27) :
    let s := templates i
    (((s.offset+s.scale*244)%(576*s.scale))*Nat.powMod 2 (66*s.scale) (576*s.scale))%
      (576*s.scale) = (s.offset+s.scale*244)%(576*s.scale) := by
  fin_cases i <;> decide +kernel

private theorem checkedTemplates (i : Fin 27) : (templates i).Valid := by
  constructor
  case rowBase => simpa only [Nat.powMod_def] using modularBase i
  case rowLoop => simpa only [Nat.powMod_def] using modularLoop i
  all_goals fin_cases i <;> decide +kernel

theorem validTemplate (i : Fin 27) : (templates i).Valid :=
  checkedTemplates i

structure Row where
  template : Fin 27
  base : ℕ
  depth : ℕ
  slip : ℕ
  lower : ℕ
  upper : ℕ

def rows : Fin 27 → Row := ![
  ⟨0, 17225212140, 18, 20, 2, 21⟩,
  ⟨1, 45084041452, 18, 19, 2, 21⟩,
  ⟨2, 1814881886444, 18, 23, 2, 21⟩,
  ⟨3, 4088044970220, 18, 25, 2, 21⟩,
  ⟨4, 861321027820, 18, 22, 2, 21⟩,
  ⟨5, 2266841211116, 18, 25, 2, 21⟩,
  ⟨6, 43457437932, 18, 19, 2, 21⟩,
  ⟨7, 143864619244, 18, 20, 2, 21⟩,
  ⟨8, 345457287404, 18, 23, 2, 21⟩,
  ⟨9, 9495659143404, 18, 25, 2, 21⟩,
  ⟨10, 213632147692, 18, 20, 2, 21⟩,
  ⟨11, 434561605868, 18, 22, 2, 21⟩,
  ⟨12, 8196003979500, 18, 28, 2, 21⟩,
  ⟨13, 10249129681132, 18, 25, 2, 21⟩,
  ⟨14, 246495830252, 18, 25, 2, 21⟩,
  ⟨15, 1325129964, 18, 17, 2, 21⟩,
  ⟨16, 42320519404, 18, 17, 2, 21⟩,
  ⟨17, 352742793452, 18, 20, 2, 21⟩,
  ⟨18, 1006662050028, 18, 22, 2, 21⟩,
  ⟨19, 1503125740, 18, 14, 2, 21⟩,
  ⟨20, 7858921660652, 18, 25, 2, 21⟩,
  ⟨21, 19233759468, 18, 22, 2, 21⟩,
  ⟨22, 1101287383276, 18, 22, 2, 21⟩,
  ⟨23, 279290044652, 18, 20, 2, 21⟩,
  ⟨24, 278851477740, 18, 22, 2, 21⟩,
  ⟨25, 822532628716, 18, 22, 2, 21⟩,
  ⟨26, 94706589932, 18, 19, 2, 21⟩
]

private def Verified (j : Fin 27) : Prop :=
  let r := rows j
  let s := templates r.template
  let period :=  s.scale*2^r.depth
  r.base%27=j.val ∧ r.base < period ∧ period ≤ 101559956668416 ∧ 27∣period ∧ 2^18∣period ∧ 2^18∣404+33*r.base ∧
  r.base%s.scale = s.phase ∧ r.slip < s.exponent0 ∧ 0 < s.offset ∧
  s.scale*2^(s.exponent0-r.slip-1)+s.offset ≤ 2^s.exponent0 ∧
  2^s.exponent0 ≤ s.scale*2^(s.exponent0-r.slip) ∧ s.factor=4 ∧
  r.lower+r.slip ≤ 49 ∧ r.upper+r.slip ≤ 49 ∧
  r.lower ≤ r.depth+3 ∧ r.upper ≤ r.depth+3 ∧
  s.upperDeficit ≤ 2^r.upper ∧ 17 ≤ 2^r.upper ∧
  OffsetCheck r.lower (s.lowerExp+66*r.base) (808-s.lowerExp) 1 1 ∧
  OffsetCheck r.upper (s.upperExp+42*r.base) (517-s.upperExp) s.upperDeficit 17

private instance (j : Fin 27) : Decidable (Verified j) := by
  unfold Verified OffsetCheck
  infer_instance

theorem checked : ∀ j : Fin 27, Verified j := by decide +kernel

theorem everyResidue (j : Fin 27) :
    ∃ first period l u donorSlip : ℕ, ∃ s : Template,
      first < period ∧ period ≤ 101559956668416 ∧ 0 < period ∧ l+donorSlip ≤ 49 ∧ u+donorSlip ≤ 49 ∧
      ∀ v : ℕ,
      let t := first+period*v
      let C :=  s.donor t
      let B := parent t
      t%27=j.val ∧ 2^18∣404+33*t ∧ 0<C ∧ 4*C<B ∧
      2^(s.exponent t-donorSlip-1) ≤ C ∧ C < 2^(s.exponent t-donorSlip) ∧
      shortcutStep^[(l+donorSlip)+(s.exponent t-donorSlip)] C =
        shortcutStep^[l+PureDyadicShiftedDonor.clock t] B ∧
      shortcutStep^[(u+donorSlip)+(s.exponent t-donorSlip)] (9*C-1) =
        shortcutStep^[u+PureDyadicShiftedDonor.clock t] (9*B-1) ∧
      ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let r := rows j
  let s := templates r.template
  let period :=  s.scale*2^r.depth
  have data : Verified j := checked j
  obtain ⟨grade, first, periodBound, dvd, dyadicPeriod, dyadicBase, phase, slipBound, offsetPos, windowLow,
    windowHigh, factor, lowCap, highCap,
    hl, hu, hc, hp, lo, hi⟩ := data
  have vTemplate := validTemplate r.template
  refine ⟨r.base,period,r.lower,r.upper,r.slip,s,first,periodBound,
    Nat.lt_of_le_of_lt (Nat.zero_le r.base) first,lowCap,highCap,?_⟩
  intro v
  let t := r.base+period*v
  have residue : t%27=j.val := by
    have dv : 27∣period*v := dvd_mul_of_dvd_left dvd _
    dsimp [t]
    rw [Nat.add_mod,grade,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_eq_of_lt j.isLt]
  have dyadic : 2^18∣404+33*t := by
    obtain ⟨q,hq⟩ := dyadicBase
    obtain ⟨p,hp⟩ := dyadicPeriod
    change period = 2^18*p at hp
    refine ⟨q+33*p*v, ?_⟩
    calc
      _ = (404+33*r.base)+33*period*v := by dsimp only [t]; ring
      _ = _ := by rw [hq,hp]; ring
  have pos : 0 < s.donor t := by unfold Template.donor; omega
  have growth : s.exponent0 ≤ s.exponent t := by
    unfold Template.exponent
    omega
  have prep : r.slip ≤ s.exponent t :=
    (Nat.le_of_lt (show r.slip < s.exponent0 from slipBound)).trans growth
  have window : 2^(s.exponent t-r.slip-1) ≤ s.donor t ∧ s.donor t < 2^(s.exponent t-r.slip) := by
    have inRow : t = s.phase+s.scale*(r.base/s.scale+2^r.depth*v) :=
      phaseInRow r.base r.depth v phase
    rw [inRow]
    exact donorWindow vTemplate _ r.slip slipBound offsetPos windowLow windowHigh
  have lc : (r.lower+r.slip)+(s.exponent t-r.slip)=r.lower+s.exponent t := by omega
  have uc : (r.upper+r.slip)+(s.exponent t-r.slip)=r.upper+s.exponent t := by omega
  obtain ⟨lower,upper⟩ := contacts vTemplate r.base r.lower r.upper r.depth
    phase hl hu hc hp lo hi v
  have size := (purchases vTemplate r.base r.lower r.upper r.depth
    phase hl hu hc hp lo hi v (P := fun _ => True) (fun _ => Iff.rfl)).1
  change s.factor*s.donor t < parent t at size
  have factorEq : s.factor = 4 := factor
  have size4 : 4*s.donor t < parent t := by
    rw [←factorEq]
    exact size
  refine ⟨residue,dyadic,pos,size4,window.1,window.2,?_,?_,?_⟩
  · change shortcutStep^[(r.lower+r.slip)+(s.exponent t-r.slip)] (s.donor t)=_
    rw [lc]
    exact lower
  · change shortcutStep^[(r.upper+r.slip)+(s.exponent t-r.slip)] (9*s.donor t-1)=_
    rw [uc]
    exact upper
  · intro P inv
    exact (purchases vTemplate r.base r.lower r.upper r.depth phase hl hu hc hp lo hi v inv).2

#print axioms checked
#print axioms everyResidue
end CollatzConjecture.PureDeepHalvingEveryMod27
