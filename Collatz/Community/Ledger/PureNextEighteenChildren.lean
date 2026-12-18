import Collatz.Community.Ledger.PureFirstNineChildren

namespace CollatzConjecture.PureNextEighteenChildren
open PurePeriodicPumpCatalogue PureMergedTariffPeriod TriplingNineStackedThree
open private Allowed from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

def entries : Fin 54 → Entry := ![
  ⟨9, 24, 36, 1371305295301, 1181, 729, 6, 1, false, ⟨8, 39, 3⟩, ⟨10, 40, 4⟩, 1, 1, 92827⟩,
  ⟨10, 24, 36, 1329835359685, 1181, 729, 6, 1, true, ⟨10, 36, 0⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨11, 26, 39, 11014217346029, 1181, 729, 6, 1, true, ⟨10, 39, 0⟩, ⟨8, 43, 4⟩, 1, 1, 92827⟩,
  ⟨12, 24, 34, 681866902981, 1181, 729, 6, 1, true, ⟨10, 37, 3⟩, ⟨8, 38, 4⟩, 1, 1, 92827⟩,
  ⟨13, 21, 31, 44100114335, 1181, 729, 6, 1, true, ⟨10, 36, 5⟩, ⟨8, 35, 4⟩, 1, 1, 92827⟩,
  ⟨14, 26, 37, 6113568886829, 415, 243, 5, 1, true, ⟨10, 37, 0⟩, ⟨7, 41, 4⟩, 1, 1, 46171⟩,
  ⟨15, 24, 36, 1320786169861, 415, 243, 5, 1, true, ⟨10, 36, 0⟩, ⟨7, 36, 0⟩, 1, 1, 46171⟩,
  ⟨16, 24, 36, 1306103201221, 1181, 729, 6, 1, true, ⟨10, 41, 5⟩, ⟨8, 44, 8⟩, 1, 1, 92827⟩,
  ⟨17, 24, 36, 1419401424901, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩,
  ⟨18, 24, 36, 1330212847045, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨19, 23, 34, 372604437847, 415, 243, 5, 1, true, ⟨10, 39, 5⟩, ⟨7, 42, 8⟩, 1, 1, 46171⟩,
  ⟨20, 24, 36, 1395846213637, 415, 243, 5, 1, false, ⟨7, 36, 0⟩, ⟨10, 51, 15⟩, 1, 1, 46171⟩,
  ⟨21, 24, 35, 919469211077, 1181, 729, 6, 1, true, ⟨10, 38, 3⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨22, 28, 42, 94439030296981, 415, 243, 5, 1, true, ⟨10, 42, 0⟩, ⟨7, 46, 4⟩, 1, 1, 46171⟩,
  ⟨23, 24, 36, 1335056481733, 1181, 729, 6, 1, true, ⟨10, 36, 0⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨24, 24, 35, 916776959429, 1181, 729, 6, 1, true, ⟨10, 35, 0⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨25, 28, 42, 107784126570901, 415, 243, 5, 1, false, ⟨7, 42, 0⟩, ⟨10, 50, 8⟩, 1, 1, 46171⟩,
  ⟨26, 24, 36, 1373656813573, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩,
  ⟨738, 26, 39, 11465818050605, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨739, 24, 35, 917624426501, 415, 243, 5, 1, true, ⟨10, 35, 0⟩, ⟨7, 39, 4⟩, 1, 1, 46171⟩,
  ⟨740, 26, 39, 10886942764013, 1181, 729, 6, 1, true, ⟨10, 39, 0⟩, ⟨8, 39, 0⟩, 1, 1, 92827⟩,
  ⟨741, 24, 35, 902750354885, 1181, 729, 6, 1, true, ⟨10, 38, 3⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨742, 26, 39, 11237447045165, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨743, 26, 38, 7879211487277, 415, 243, 5, 1, true, ⟨10, 38, 0⟩, ⟨7, 42, 4⟩, 1, 1, 46171⟩,
  ⟨744, 26, 39, 12216619397165, 415, 243, 5, 1, false, ⟨7, 42, 3⟩, ⟨10, 47, 8⟩, 1, 1, 46171⟩,
  ⟨745, 26, 39, 11074485751853, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 39, 0⟩, 1, 1, 46171⟩,
  ⟨746, 28, 42, 95634270884245, 415, 243, 5, 1, true, ⟨10, 42, 0⟩, ⟨7, 46, 4⟩, 1, 1, 46171⟩,
  ⟨747, 26, 39, 11071291265069, 415, 243, 5, 1, true, ⟨10, 42, 3⟩, ⟨7, 39, 0⟩, 1, 1, 46171⟩,
  ⟨748, 26, 39, 11146963324973, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 47, 8⟩, 1, 1, 46171⟩,
  ⟨749, 24, 36, 1333337624581, 415, 243, 5, 1, true, ⟨10, 36, 0⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩,
  ⟨750, 24, 36, 1257577312261, 415, 243, 5, 1, true, ⟨10, 42, 6⟩, ⟨7, 62, 26⟩, 1, 1, 46171⟩,
  ⟨751, 26, 39, 9704424280109, 415, 243, 5, 1, true, ⟨10, 45, 6⟩, ⟨7, 87, 48⟩, 1, 1, 46171⟩,
  ⟨752, 24, 36, 1312697433541, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨753, 24, 36, 1398476864965, 1181, 729, 6, 1, true, ⟨10, 36, 0⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨754, 26, 38, 7509188939821, 415, 243, 5, 1, true, ⟨10, 41, 3⟩, ⟨7, 57, 19⟩, 1, 1, 46171⟩,
  ⟨755, 24, 35, 902628741125, 415, 243, 5, 1, true, ⟨10, 38, 3⟩, ⟨7, 35, 0⟩, 1, 1, 46171⟩,
  ⟨1467, 24, 35, 879810919877, 1181, 729, 6, 1, true, ⟨10, 38, 3⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨1468, 24, 36, 1321235725765, 1181, 729, 6, 1, true, ⟨10, 36, 0⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨1469, 26, 39, 11043456101357, 1181, 729, 6, 1, false, ⟨8, 39, 0⟩, ⟨10, 47, 8⟩, 1, 1, 92827⟩,
  ⟨1470, 24, 35, 918945632261, 415, 243, 5, 1, true, ⟨10, 38, 3⟩, ⟨7, 39, 4⟩, 1, 1, 46171⟩,
  ⟨1471, 26, 39, 11099852902445, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 47, 8⟩, 1, 1, 46171⟩,
  ⟨1472, 22, 32, 106014508765, 1181, 729, 6, 1, true, ⟨10, 37, 5⟩, ⟨8, 36, 4⟩, 1, 1, 92827⟩,
  ⟨1473, 24, 36, 1344149208517, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 40, 4⟩, 1, 1, 92827⟩,
  ⟨1474, 26, 39, 11241318649901, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 47, 8⟩, 1, 1, 46171⟩,
  ⟨1475, 24, 36, 1329374007301, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 44, 8⟩, 1, 1, 46171⟩,
  ⟨1476, 26, 39, 11392917573677, 415, 243, 5, 1, true, ⟨10, 42, 3⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1477, 26, 39, 12044872601645, 415, 243, 5, 1, false, ⟨7, 39, 0⟩, ⟨10, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1478, 24, 36, 1285179674629, 415, 243, 5, 1, false, ⟨7, 39, 3⟩, ⟨10, 51, 15⟩, 1, 1, 46171⟩,
  ⟨1479, 24, 35, 917749284293, 1181, 729, 6, 1, true, ⟨10, 41, 6⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨1480, 24, 36, 1257336552901, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 47, 11⟩, 1, 1, 92827⟩,
  ⟨1481, 26, 39, 11374909067309, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1482, 24, 35, 916346977733, 1181, 729, 6, 1, false, ⟨8, 38, 3⟩, ⟨10, 39, 4⟩, 1, 1, 92827⟩,
  ⟨1483, 24, 36, 1315581377989, 1181, 729, 6, 1, true, ⟨10, 41, 5⟩, ⟨8, 44, 8⟩, 1, 1, 92827⟩,
  ⟨1484, 26, 39, 11480192651309, 415, 243, 5, 1, true, ⟨10, 42, 3⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩
]

def Verified (e : Entry) (j : ℕ) : Prop :=
  Valid e ∧ e.s + 9 ≤ e.m ∧ Nat.powMod 2 (812+e.d+66*e.first) 19683=e.b%19683 ∧
  e.clock=1 ∧ e.odd=1 ∧ e.m ≤ 30 ∧ e.b≤9*3^e.m ∧ e.u≤9*e.w ∧
  Allowed (e.safe%1024) ∧ e.first=729*(j/18)+j%18+9

instance (e : Entry) (j : ℕ) : Decidable (Verified e j) := by
  unfold Verified Allowed
  infer_instance

theorem checked : ∀ j : Fin 54, Verified (entries j) j.val := by
  decide +kernel

theorem allChildren (j : Fin 54) (M n : ℕ) (hm : 0<M)
    (budget : M*(2:ℕ)^n≤4*(3:ℕ)^n) :
    ∃ first period : ℕ, 0<period ∧ period≤3^(30+n) ∧ period ≤ first ∧ first<2*period ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%2187=729*(j.val/18)+j.val%18+9 ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let e := entries j
  obtain ⟨valid,depth,seed,clk,odd,mBound,bBound,uBound,safe,grade⟩ := checked j
  have phase : Nat.ModEq (9*3^7) ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%19683=e.b%19683
    rwa [←Nat.powMod_def]
  have clkEq : e.clock=1 := clk
  have oddEq : e.odd=1 := odd
  have budget' : M*(2:ℕ)^(e.clock*n)≤4*3^(e.odd*n) := by
    rw [clkEq,oddEq,one_mul]
    exact budget
  obtain ⟨first,firstLower,firstUpper,witnesses⟩ :=
    progressionExact e valid 7 depth phase M n hm budget' bBound uBound safe
  let period := (3:ℕ)^(e.m+e.odd*n)
  refine ⟨first,period,by dsimp [period]; positivity,?_,firstLower,firstUpper,?_⟩
  · change (3:ℕ)^(e.m+e.odd*n) ≤ 3^(30+n)
    apply Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
    rw [oddEq,one_mul]
    change e.m ≤ 30 at mBound
    omega
  · have firstEq : e.first=729*(j.val/18)+j.val%18+9 := grade
    have firstBound : e.first<2187 := by have := j.isLt; omega
    intro v
    obtain ⟨C,phaseEq,rest⟩ := witnesses v
    change (first+period*v)%2187=e.first%2187 at phaseEq
    exact ⟨C,phaseEq.trans (by rw [Nat.mod_eq_of_lt firstBound,firstEq]),rest⟩

theorem allFirstTwentySevenChildren (j : Fin 81) (M n : ℕ) (hm : 0<M)
    (budget : M*(2:ℕ)^n≤4*(3:ℕ)^n) :
    ∃ first period : ℕ, 0<period ∧ period≤3^(30+n) ∧ period ≤ first ∧ first<2*period ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%2187=729*(j.val/27)+j.val%27 ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  by_cases small : j.val%27 < 9
  · let i : Fin 27 := ⟨9*(j.val/27)+j.val%27, by have := j.isLt; omega⟩
    have phase : 729*(i.val/9)+i.val%9 = 729*(j.val/27)+j.val%27 := by
      dsimp [i]
      omega
    simpa only [phase] using PureFirstNineChildren.allChildren i M n hm budget
  · let i : Fin 54 := ⟨18*(j.val/27)+(j.val%27-9), by have := j.isLt; omega⟩
    have phase : 729*(i.val/18)+i.val%18+9 = 729*(j.val/27)+j.val%27 := by
      dsimp [i]
      omega
    simpa only [phase] using allChildren i M n hm budget

#print axioms checked
#print axioms allChildren
#print axioms allFirstTwentySevenChildren
end CollatzConjecture.PureNextEighteenChildren
