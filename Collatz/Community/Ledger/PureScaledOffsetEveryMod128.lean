import Collatz.Community.Ledger.PureScaledOffsetRelay

namespace CollatzConjecture.PureScaledOffsetEveryMod128
open Function TriplingNineStackedThree PureScaledOffsetRelay
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private phaseInRow from Collatz.Community.Ledger.PureScaledOffsetRelay

set_option exponentiation.threshold 20000
set_option maxRecDepth 160000
set_option maxHeartbeats 65000000

def templates : Fin 10 → Template := ![
  ⟨0, 806, 12, 0, 802, 514, 41, 4⟩,
  ⟨5, 817, 8228, 171, 805, 514, 17, 4⟩,
  ⟨3, 812, 580, 11, 803, 515, 91, 4⟩,
  ⟨4, 816, 3340, 71, 805, 515, 34, 4⟩,
  ⟨4, 815, 1868, 42, 805, 515, 37, 4⟩,
  ⟨2, 811, 812, 1, 801, 513, 37, 4⟩,
  ⟨5, 816, 4708, 33, 805, 516, 136, 4⟩,
  ⟨4, 814, 3148, 48, 803, 514, 41, 4⟩,
  ⟨3, 814, 3076, 17, 802, 513, 17, 4⟩,
  ⟨4, 814, 3724, 47, 803, 513, 17, 4⟩
]

private theorem checkedTemplates (i : Fin 10) : (templates i).Valid := by
  fin_cases i <;> constructor <;> decide +kernel

theorem validTemplate (i : Fin 10) : (templates i).Valid :=
  checkedTemplates i

structure Row where
  template : Fin 10
  base : ℕ
  depth : ℕ
  slip : ℕ
  lower : ℕ
  upper : ℕ

def rows : Fin 128 → Row := ![
  ⟨0, 4341376, 23, 0, 26, 24⟩,
  ⟨0, 1324801, 21, 0, 24, 18⟩,
  ⟨0, 2980354, 22, 0, 25, 16⟩,
  ⟨1, 30624003, 20, 7, 23, 22⟩,
  ⟨2, 8442884, 21, 4, 24, 24⟩,
  ⟨2, 27890309, 21, 4, 24, 22⟩,
  ⟨0, 1753734, 24, 0, 27, 25⟩,
  ⟨0, 7887623, 26, 0, 29, 26⟩,
  ⟨1, 6745608, 17, 7, 20, 16⟩,
  ⟨3, 2221577, 19, 6, 21, 22⟩,
  ⟨0, 444976266, 29, 0, 32, 31⟩,
  ⟨4, 14278155, 20, 6, 23, 23⟩,
  ⟨2, 1894412, 17, 4, 16, 20⟩,
  ⟨5, 258271885, 25, 3, 28, 28⟩,
  ⟨0, 57311886, 26, 0, 27, 29⟩,
  ⟨2, 46326287, 22, 4, 25, 21⟩,
  ⟨0, 26122896, 26, 0, 27, 29⟩,
  ⟨0, 94885521, 27, 0, 30, 27⟩,
  ⟨6, 406407570, 22, 7, 25, 20⟩,
  ⟨4, 4481043, 21, 6, 24, 17⟩,
  ⟨4, 1747860, 15, 6, 9, 18⟩,
  ⟨0, 140515477, 28, 0, 31, 28⟩,
  ⟨0, 9293206, 27, 0, 30, 20⟩,
  ⟨2, 6192407, 20, 4, 21, 23⟩,
  ⟨5, 76331800, 24, 3, 27, 25⟩,
  ⟨0, 166265241, 28, 0, 30, 31⟩,
  ⟨3, 2496410, 19, 6, 20, 22⟩,
  ⟨0, 2488731, 23, 0, 26, 19⟩,
  ⟨0, 64791836, 26, 0, 29, 26⟩,
  ⟨2, 40917917, 21, 4, 24, 24⟩,
  ⟨5, 261854110, 25, 3, 28, 21⟩,
  ⟨4, 5368479, 21, 6, 24, 23⟩,
  ⟨2, 4151072, 19, 4, 22, 22⟩,
  ⟨7, 6244257, 20, 6, 20, 23⟩,
  ⟨0, 3218082, 25, 0, 28, 26⟩,
  ⟨4, 305413539, 22, 6, 21, 25⟩,
  ⟨4, 48804, 15, 6, 10, 18⟩,
  ⟨3, 6189605, 18, 6, 21, 18⟩,
  ⟨4, 26837286, 19, 6, 18, 22⟩,
  ⟨0, 40204327, 27, 0, 30, 28⟩,
  ⟨0, 3711656, 26, 0, 29, 25⟩,
  ⟨0, 550825, 25, 0, 28, 26⟩,
  ⟨3, 548522, 21, 6, 18, 24⟩,
  ⟨3, 5394347, 21, 6, 24, 19⟩,
  ⟨8, 7444268, 19, 4, 21, 22⟩,
  ⟨0, 252466477, 29, 0, 30, 32⟩,
  ⟨0, 8790574, 24, 0, 24, 27⟩,
  ⟨2, 29169839, 25, 4, 26, 28⟩,
  ⟨0, 2748720, 25, 0, 28, 22⟩,
  ⟨0, 25385521, 25, 0, 28, 21⟩,
  ⟨0, 76819762, 27, 0, 28, 30⟩,
  ⟨3, 6452531, 19, 6, 19, 22⟩,
  ⟨2, 28183988, 21, 4, 19, 24⟩,
  ⟨0, 4569653, 24, 0, 27, 24⟩,
  ⟨0, 8937270, 25, 0, 28, 24⟩,
  ⟨0, 54173751, 26, 0, 29, 20⟩,
  ⟨0, 2335032, 26, 0, 29, 26⟩,
  ⟨0, 7603129, 23, 0, 26, 24⟩,
  ⟨4, 20975802, 19, 6, 16, 22⟩,
  ⟨4, 320656443, 23, 6, 25, 26⟩,
  ⟨0, 3729212, 22, 0, 25, 23⟩,
  ⟨2, 20581949, 20, 4, 23, 17⟩,
  ⟨0, 100418366, 27, 0, 30, 27⟩,
  ⟨0, 61232831, 26, 0, 29, 24⟩,
  ⟨0, 5369280, 24, 0, 27, 16⟩,
  ⟨0, 2878657, 27, 0, 30, 24⟩,
  ⟨0, 25376194, 27, 0, 30, 30⟩,
  ⟨3, 40460867, 19, 6, 22, 21⟩,
  ⟨2, 16517828, 21, 4, 23, 24⟩,
  ⟨2, 6129605, 22, 4, 23, 25⟩,
  ⟨0, 3794886, 23, 0, 26, 24⟩,
  ⟨0, 27010631, 26, 0, 29, 29⟩,
  ⟨0, 13290184, 24, 0, 27, 26⟩,
  ⟨4, 39656265, 19, 6, 22, 21⟩,
  ⟨1, 135591498, 20, 7, 23, 21⟩,
  ⟨4, 4692939, 18, 6, 21, 21⟩,
  ⟨1, 566604, 14, 7, 17, 14⟩,
  ⟨2, 17524685, 21, 4, 20, 24⟩,
  ⟨0, 274382, 21, 0, 24, 24⟩,
  ⟨3, 162073295, 21, 6, 24, 16⟩,
  ⟨0, 26246096, 25, 0, 27, 28⟩,
  ⟨0, 1226961, 23, 0, 26, 19⟩,
  ⟨0, 7198290, 25, 0, 28, 26⟩,
  ⟨4, 26030931, 20, 6, 22, 23⟩,
  ⟨3, 435284, 13, 6, 9, 16⟩,
  ⟨0, 30657749, 25, 0, 28, 21⟩,
  ⟨0, 1477206, 24, 0, 27, 23⟩,
  ⟨3, 33604055, 19, 6, 22, 22⟩,
  ⟨0, 255450456, 28, 0, 29, 31⟩,
  ⟨0, 13685465, 26, 0, 29, 28⟩,
  ⟨4, 4928730, 19, 6, 20, 22⟩,
  ⟨0, 135351259, 28, 0, 31, 29⟩,
  ⟨0, 5379804, 25, 0, 28, 27⟩,
  ⟨4, 420521181, 23, 6, 26, 25⟩,
  ⟨0, 49587038, 26, 0, 29, 26⟩,
  ⟨0, 30641247, 29, 0, 32, 32⟩,
  ⟨1, 3030624, 14, 7, 17, 15⟩,
  ⟨4, 13727841, 19, 6, 22, 18⟩,
  ⟨0, 822242, 28, 0, 31, 30⟩,
  ⟨4, 61853667, 21, 6, 24, 21⟩,
  ⟨4, 5953380, 17, 6, 19, 20⟩,
  ⟨2, 14022245, 22, 4, 24, 25⟩,
  ⟨4, 9310182, 18, 6, 16, 21⟩,
  ⟨0, 19874791, 25, 0, 28, 20⟩,
  ⟨0, 27057384, 29, 0, 31, 32⟩,
  ⟨0, 24215657, 27, 0, 30, 22⟩,
  ⟨4, 1228650, 21, 6, 24, 23⟩,
  ⟨3, 4632299, 19, 6, 22, 21⟩,
  ⟨2, 3025388, 17, 4, 16, 20⟩,
  ⟨2, 33815405, 21, 4, 24, 24⟩,
  ⟨0, 50741358, 26, 0, 28, 29⟩,
  ⟨9, 3188207, 17, 6, 20, 17⟩,
  ⟨0, 1003504, 22, 0, 25, 12⟩,
  ⟨0, 8074353, 25, 0, 28, 19⟩,
  ⟨0, 35897458, 26, 0, 29, 22⟩,
  ⟨3, 78784883, 21, 6, 20, 24⟩,
  ⟨4, 1102452, 19, 6, 22, 22⟩,
  ⟨0, 36850165, 26, 0, 29, 28⟩,
  ⟨0, 59923062, 28, 0, 29, 31⟩,
  ⟨0, 10214903, 25, 0, 28, 27⟩,
  ⟨0, 38027896, 26, 0, 28, 29⟩,
  ⟨0, 76025, 24, 0, 27, 16⟩,
  ⟨4, 11908986, 18, 6, 18, 21⟩,
  ⟨2, 6188411, 22, 4, 25, 17⟩,
  ⟨0, 33791868, 26, 0, 29, 29⟩,
  ⟨2, 2284157, 17, 4, 18, 20⟩,
  ⟨0, 7242110, 23, 0, 26, 23⟩,
  ⟨0, 21788543, 26, 0, 29, 21⟩
]

private def Verified (j : Fin 128) : Prop :=
  let r := rows j
  let s := templates r.template
  let period :=  s.scale*2^r.depth
  r.base%128=j.val ∧ r.base < period ∧ period ≤ 1019215872 ∧ 128∣period ∧
  r.base%s.scale = s.phase ∧ r.slip < s.exponent0 ∧ 0 < s.offset ∧
  s.scale*2^(s.exponent0-r.slip-1)+s.offset ≤ 2^s.exponent0 ∧
  2^s.exponent0 ≤ s.scale*2^(s.exponent0-r.slip) ∧ s.factor=4 ∧
  r.lower+r.slip ≤ 32 ∧ r.upper+r.slip ≤ 32 ∧
  r.lower ≤ r.depth+3 ∧ r.upper ≤ r.depth+3 ∧
  s.upperDeficit ≤ 2^r.upper ∧ 17 ≤ 2^r.upper ∧
  OffsetCheck r.lower (s.lowerExp+66*r.base) (808-s.lowerExp) 1 1 ∧
  OffsetCheck r.upper (s.upperExp+42*r.base) (517-s.upperExp) s.upperDeficit 17

private instance (j : Fin 128) : Decidable (Verified j) := by
  unfold Verified OffsetCheck
  infer_instance

theorem checked : ∀ j : Fin 128, Verified j := by decide +kernel

theorem everyResidue (j : Fin 128) :
    ∃ first period l u donorSlip : ℕ, ∃ s : Template,
      first < period ∧ period ≤ 1019215872 ∧ 0 < period ∧ l+donorSlip ≤ 32 ∧ u+donorSlip ≤ 32 ∧
      ∀ v : ℕ,
      let t := first+period*v
      let C :=  s.donor t
      let B := parent t
      t%128=j.val ∧ 0<C ∧ 4*C<B ∧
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
  obtain ⟨grade, first, periodBound, dvd, phase, slipBound, offsetPos, windowLow,
    windowHigh, factor, lowCap, highCap,
    hl, hu, hc, hp, lo, hi⟩ := data
  have vTemplate := validTemplate r.template
  refine ⟨r.base,period,r.lower,r.upper,r.slip,s,first,periodBound,
    Nat.lt_of_le_of_lt (Nat.zero_le r.base) first,lowCap,highCap,?_⟩
  intro v
  let t := r.base+period*v
  have residue : t%128=j.val := by
    have dv : 128∣period*v := dvd_mul_of_dvd_left dvd _
    dsimp [t]
    rw [Nat.add_mod,grade,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_eq_of_lt j.isLt]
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
  refine ⟨residue,pos,size4,window.1,window.2,?_,?_,?_⟩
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
end CollatzConjecture.PureScaledOffsetEveryMod128
