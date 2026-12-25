import Collatz.Community.Ledger.PureUpperFirstEntries22
import Collatz.Community.Ledger.PureFractionalSeedRelays

namespace CollatzConjecture.PureUpperFirstEntriesCRT
open TriplingNineStackedThree
open PureIntegerRelayTail (B)
open PureFractionalSeedRelays (phase_1512 phase_4356 phase_1929 phase_1590)
open PureUpperFirstEntries22 (paid_5 paid_11)
set_option maxHeartbeats 8000000

def LowerPhase (t : ℕ) : Prop :=
  t%6561=1512 ∨ t%6561=4356 ∨ t%6561=1929 ∨ t%2187=1590

theorem lower_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : LowerPhase t)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P 1 := by
  rcases phase with ph|ph|ph|ph
  · obtain ⟨C,p⟩ := phase_1512 (t/6561)
    rw [show 1512+6561*(t/6561)=t by omega] at p
    exact p.paid P inv (B t) below p.smaller
  · obtain ⟨C,p⟩ := phase_4356 (t/6561)
    rw [show 4356+6561*(t/6561)=t by omega] at p
    exact p.paid P inv (B t) below p.smaller
  · obtain ⟨C,p⟩ := phase_1929 (t/6561)
    rw [show 1929+6561*(t/6561)=t by omega] at p
    exact p.paid P inv (B t) below p.smaller
  · obtain ⟨C,p⟩ := phase_1590 (t/2187)
    rw [show 1590+2187*(t/2187)=t by omega] at p
    exact p.paid P inv (B t) below p.smaller

theorem joint_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (up : t%262144=5) (lo : LowerPhase t)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (lower_paid inv t lo below).trans (paid_5 inv t up below).symm

theorem crt_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%1719926784=387973125 ∨
      t%1719926784=687603717 ∨
      t%1719926784=858259461 ∨
      t%1719926784=748158981 ∨
      t%1719926784=1321467909 ∨
      t%1719926784=174850053)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  apply joint_5 inv t _ _ below
  · rcases phase with h|h|h|h|h|h <;> omega
  · change t%6561=1512 ∨ t%6561=4356 ∨ t%6561=1929 ∨ t%2187=1590
    rcases phase with h|h|h|h|h|h <;> omega

theorem joint_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (up : t%524288=11) (lo : LowerPhase t)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  (lower_paid inv t lo below).trans (paid_11 inv t up below).symm

theorem crt_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%3439853568=2212495371 ∨
      t%3439853568=792199179 ∨
      t%3439853568=2682781707 ∨
      t%3439853568=2572681227 ∨
      t%3439853568=1426063371 ∨
      t%3439853568=279445515)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  apply joint_11 inv t _ _ below
  · rcases phase with h|h|h|h|h|h <;> omega
  · change t%6561=1512 ∨ t%6561=4356 ∨ t%6561=1929 ∨ t%2187=1590
    rcases phase with h|h|h|h|h|h <;> omega

#print axioms lower_paid
#print axioms joint_5
#print axioms joint_11
#print axioms crt_5
#print axioms crt_11
end CollatzConjecture.PureUpperFirstEntriesCRT
