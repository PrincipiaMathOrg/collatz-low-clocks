import Collatz.Community.Ledger.PureMergedTariffPeriod

namespace CollatzConjecture.PureFirstNineChildren
open PurePeriodicPumpCatalogue PureMergedTariffPeriod TriplingNineStackedThree
open private Allowed from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

def entries : Fin 27 → Entry := ![
  ⟨0, 22, 32, 106445592349, 415, 243, 5, 1, true, ⟨10, 37, 5⟩, ⟨7, 40, 8⟩, 1, 1, 46171⟩,
  ⟨1, 30, 45, 793153711840829, 415, 243, 5, 1, false, ⟨7, 45, 0⟩, ⟨10, 53, 8⟩, 1, 1, 46171⟩,
  ⟨2, 23, 34, 379050034519, 415, 243, 5, 1, true, ⟨10, 39, 5⟩, ⟨7, 38, 4⟩, 1, 1, 46171⟩,
  ⟨3, 26, 38, 7526440112173, 415, 243, 5, 1, true, ⟨10, 41, 3⟩, ⟨7, 53, 15⟩, 1, 1, 46171⟩,
  ⟨4, 24, 36, 1386597773317, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩,
  ⟨5, 24, 36, 1363588517893, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩,
  ⟨6, 24, 34, 681764273605, 1181, 729, 6, 1, true, ⟨10, 37, 3⟩, ⟨8, 38, 4⟩, 1, 1, 92827⟩,
  ⟨7, 24, 36, 1303289740741, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 36, 0⟩, 1, 1, 92827⟩,
  ⟨8, 24, 34, 677795937733, 1181, 729, 6, 1, true, ⟨10, 37, 3⟩, ⟨8, 38, 4⟩, 1, 1, 92827⟩,
  ⟨729, 26, 38, 7840556781613, 415, 243, 5, 1, true, ⟨10, 38, 0⟩, ⟨7, 42, 4⟩, 1, 1, 46171⟩,
  ⟨730, 21, 31, 44018718623, 1181, 729, 6, 1, true, ⟨10, 36, 5⟩, ⟨8, 35, 4⟩, 1, 1, 92827⟩,
  ⟨731, 26, 39, 11575737946157, 415, 243, 5, 1, false, ⟨7, 39, 0⟩, ⟨10, 39, 0⟩, 1, 1, 46171⟩,
  ⟨732, 20, 29, 13089979253, 415, 243, 5, 1, true, ⟨10, 34, 5⟩, ⟨7, 33, 4⟩, 1, 1, 46171⟩,
  ⟨733, 26, 39, 11388508639277, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨734, 24, 35, 924683440133, 415, 243, 5, 1, true, ⟨10, 38, 3⟩, ⟨7, 39, 4⟩, 1, 1, 46171⟩,
  ⟨735, 24, 36, 1320743702533, 415, 243, 5, 1, true, ⟨10, 39, 3⟩, ⟨7, 36, 0⟩, 1, 1, 46171⟩,
  ⟨736, 24, 36, 1309309484485, 1181, 729, 6, 1, true, ⟨10, 39, 3⟩, ⟨8, 44, 8⟩, 1, 1, 92827⟩,
  ⟨737, 24, 35, 894608424389, 1181, 729, 6, 1, true, ⟨10, 35, 0⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨1458, 26, 39, 12031585046573, 415, 243, 5, 1, false, ⟨7, 42, 3⟩, ⟨10, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1459, 28, 42, 95291632685461, 415, 243, 5, 1, false, ⟨7, 42, 0⟩, ⟨10, 46, 4⟩, 1, 1, 46171⟩,
  ⟨1460, 26, 39, 11215628275757, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1461, 26, 37, 6030059245613, 415, 243, 5, 1, true, ⟨10, 37, 0⟩, ⟨7, 45, 8⟩, 1, 1, 46171⟩,
  ⟨1462, 26, 39, 11394098401325, 415, 243, 5, 1, true, ⟨10, 39, 0⟩, ⟨7, 43, 4⟩, 1, 1, 46171⟩,
  ⟨1463, 24, 36, 1314714631621, 1181, 729, 6, 1, false, ⟨8, 36, 0⟩, ⟨10, 40, 4⟩, 1, 1, 92827⟩,
  ⟨1464, 24, 35, 909424803269, 1181, 729, 6, 1, true, ⟨10, 38, 3⟩, ⟨8, 39, 4⟩, 1, 1, 92827⟩,
  ⟨1465, 26, 39, 11240095060013, 415, 243, 5, 1, true, ⟨10, 42, 3⟩, ⟨7, 47, 8⟩, 1, 1, 46171⟩,
  ⟨1466, 24, 36, 1365067796485, 415, 243, 5, 1, true, ⟨10, 36, 0⟩, ⟨7, 40, 4⟩, 1, 1, 46171⟩
]

def Verified (e : Entry) (j : ℕ) : Prop :=
  Valid e ∧ e.s + 9 ≤ e.m ∧ Nat.powMod 2 (812+e.d+66*e.first) 19683=e.b%19683 ∧
  e.clock=1 ∧ e.odd=1 ∧ e.m ≤ 30 ∧ e.b≤9*3^e.m ∧ e.u≤9*e.w ∧
  Allowed (e.safe%1024) ∧ e.first=729*(j/9)+j%9

instance (e : Entry) (j : ℕ) : Decidable (Verified e j) := by
  unfold Verified Allowed
  infer_instance

theorem checked : ∀ j : Fin 27, Verified (entries j) j.val := by
  decide +kernel

theorem allChildren (j : Fin 27) (M n : ℕ) (hm : 0<M)
    (budget : M*(2:ℕ)^n≤4*(3:ℕ)^n) :
    ∃ first period : ℕ, 0<period ∧ period≤3^(30+n) ∧ period ≤ first ∧ first<2*period ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%2187=729*(j.val/9)+j.val%9 ∧ 0<C ∧ M*C<B ∧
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
  · have firstEq : e.first=729*(j.val/9)+j.val%9 := grade
    have firstBound : e.first<2187 := by have := j.isLt; omega
    intro v
    obtain ⟨C,phaseEq,rest⟩ := witnesses v
    change (first+period*v)%2187=e.first%2187 at phaseEq
    exact ⟨C,phaseEq.trans (by rw [Nat.mod_eq_of_lt firstBound,firstEq]),rest⟩

#print axioms checked
#print axioms allChildren
end CollatzConjecture.PureFirstNineChildren
