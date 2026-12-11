import Collatz.Community.Ledger.OriginalCenteredLinkRelay
import Collatz.Community.Ledger.OriginalCenteredAdjacentResidual

/-! # Removing a four-call progression from the adjacent-link residual

Every call stays in the published induction on positive multiples of four.
The induction can use any number of smaller calls. The concrete example
and its exceptional smaller successor are in OriginalFourLinkWitness.
-/
namespace CollatzConjecture.OriginalFourLinkResidual

open Function ForwardLinkOnEG
open OriginalSinglePairReduction (Invariant)
open OriginalCenteredLinkRelay (parent first second third reduced)
open OriginalCenteredAdjacentResidual (Previous Centered)
open private digits from Collatz.Community.Ledger.OriginalCenteredAdjacentResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000

def Family (u : ℕ) : Prop := ∃ w, 0<w ∧ w%3=1 ∧ u=parent w
def Residual (u : ℕ) : Prop := OriginalCenteredAdjacentResidual.Residual u ∧ ¬Family u

private theorem old {P : ℕ→Prop} (inv : Invariant P) {u : ℕ} (up : 0<u) (four : 4∣u)
    (outside : ¬EG u) (ih : ∀ v<u, 0<v → 4∣v → G P v) : G P u := by
  by_cases div : 3∣u
  · obtain ⟨q,rfl⟩:=div
    exact (link_two_three inv q (by omega)).mpr (ih (2*q) (by omega) (by omega) (by omega))
  by_cases joined : ∃ t, T^[t] (4*u-1)=T^[t+1] (8*u-1)
  · obtain ⟨t,hit⟩:=joined
    exact (meet_iff inv u t hit).mp
  obtain ⟨a,m,odd,form⟩:=Nat.exists_eq_two_pow_mul_odd (n:=u) (by omega)
  have core:=Nat.odd_iff.mp odd
  have rem:=Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul odd : Odd (3^a*m))
  by_cases bad : (3^a*m)%4=1
  · exact (outside ⟨up,div,⟨a,m,core,bad,form⟩,fun t h => joined ⟨t,h⟩⟩).elim
  · rw [form]
    exact (link_free inv core (by omega)).mp

/-- A deletion can make finitely many calls and the calls can leave EG.
All that is needed of an auxiliary link is a smaller positive multiple of four. -/
theorem erase {P : ℕ→Prop} (inv : Invariant P) (cut : ℕ→Prop)
    (step : ∀ u, cut u → (∀ v<u, 0<v → 4∣v → G P v) → G P u) :
    (∀ u, OriginalCenteredAdjacentResidual.Residual u → G P u) ↔
    ∀ u, OriginalCenteredAdjacentResidual.Residual u ∧ ¬cut u → G P u := by
  constructor
  · exact fun all u h => all u h.1
  · intro rule
    have all (u : ℕ) : 0<u → 4∣u → G P u := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro up four
        by_cases eg : EG u
        · by_cases home : Centered u
          · obtain ⟨w,wp,phase,form⟩:=home
            have orig : Previous (2*OriginalCenteredPairAndTowerReturn.label 9 w) := by
              rw [←form];exact ⟨eg,four⟩
            have good:=(OriginalCenteredAdjacentResidual.child_iff wp orig).mpr phase
            have less:= (digits wp).2.2
            have earlier : 2*OriginalCenteredPairAndTowerReturn.label 8 w<u := by
              rw [form]
              exact Nat.mul_lt_mul_of_pos_left less (by decide : 0<2)
            rw [form]
            exact (OriginalCenteredAdjacentResidual.return_link
              (OriginalCenteredPairAndTowerReturn.one wp) inv).mpr
              (ih _ earlier good.1.1 good.2)
          · by_cases hit : cut u
            · exact step u hit ih
            · exact rule u ⟨⟨⟨eg,four⟩,home⟩,hit⟩
        · exact old inv up four eg ih
    exact fun u h => all u h.1.1.1 h.1.2

theorem links_iff {P : ℕ→Prop} (inv : Invariant P) :
    (∀ u, OriginalCenteredAdjacentResidual.Residual u → G P u) ↔ ∀ u, Residual u → G P u := by
  apply erase inv Family
  rintro u ⟨w,wp,phase,rfl⟩ ih
  apply OriginalCenteredLinkRelay.transfer wp phase inv
  intro v hv
  obtain ⟨pos,less,four⟩:=OriginalCenteredLinkRelay.smaller wp phase v hv
  exact ih v less pos four

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ ∀ u, Residual u → G ReachesOne u :=
  OriginalCenteredAdjacentResidual.collatz_iff.trans
    (links_iff TowerJumpLevelFour.reaches_invariant)

#print axioms links_iff
#print axioms collatz_iff
end CollatzConjecture.OriginalFourLinkResidual
