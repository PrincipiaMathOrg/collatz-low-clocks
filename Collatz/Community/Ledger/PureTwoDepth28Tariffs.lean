import Collatz.Community.Ledger.PureFullTariffPump

namespace CollatzConjecture.PureTwoDepth28Tariffs
open PurePeriodicPumpCatalogue PureAllDyadicTariffs PureFullTariffPump
open TriplingNineStackedThree

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def entries : Fin 2 → Entry := ![
  ⟨1333, 28, 42, 96392781208309, 16165, 6561, 8, 1, true,
    ⟨12, 42, 0⟩, ⟨10, 42, 0⟩, 3, 2, 100603⟩,
  ⟨6553, 28, 42, 93073874590453, 16165, 6561, 8, 1, true,
    ⟨12, 42, 0⟩, ⟨10, 57, 15⟩, 3, 2, 100603⟩
]

def Checked (i : Fin 2) : Prop :=
  let e := entries i
  Valid e ∧ e.m=28 ∧ e.s+10≤e.m ∧
  Nat.powMod 2 (812+e.d+66*e.first) 59049=e.b%59049 ∧
  5*2^e.d<3^e.m ∧ e.b≤9*3^e.m ∧ e.u≤9*e.w ∧
  Full (e.safe%1024) ∧ e.first<6561

instance (i : Fin 2) : Decidable (Checked i) := by
  unfold Checked
  infer_instance

theorem checked : ∀ i : Fin 2, Checked i := by decide +kernel

theorem belowFifth (i : Fin 2) :
    ∃ first : ℕ, 3^28≤first ∧ first<2*3^28 ∧
      ∀ v : ℕ, ∃ C : ℕ,
        let t := first+3^28*v
        let B := 2^(812+66*t)-12
        t%6561=(entries i).first ∧ 0<C ∧ 5*C<B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let e := entries i
  obtain ⟨valid,den,depth,seed,slope,bBound,uBound,tariff,grade⟩ := checked i
  have phase : Nat.ModEq 59049 ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%59049=e.b%59049
    rwa [←Nat.powMod_def]
  have hSlope : 5*2^(e.d+e.clock*0)<3^(e.m+e.odd*0) := by simpa using slope
  obtain ⟨first,lo,hi,cert⟩ :=
    progressionAtSlope e valid 8 depth phase 5 0 (by decide) hSlope bBound uBound tariff
  have hPeriod : (3:ℕ)^(e.m+e.odd*0)=3^28 := by
    change e.m=28 at den
    simp [den]
  rw [hPeriod] at lo hi cert
  refine ⟨first,lo,hi,fun v => ?_⟩
  obtain ⟨C,hGrade,rest⟩ := cert v
  change (first+3^28*v)%6561=e.first%6561 at hGrade
  exact ⟨C,hGrade.trans (Nat.mod_eq_of_lt grade),rest⟩

#print axioms checked
#print axioms belowFifth
end CollatzConjecture.PureTwoDepth28Tariffs
