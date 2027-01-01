import Collatz.Community.Ledger.Row314StratifiedCompSixJoin0
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin1
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin2
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin3
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin4
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin5
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin6
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin7
import Collatz.Community.Ledger.Row314StratifiedCompSixJoin8

namespace CollatzConjecture.Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node3_0 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (946+13824*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (946+13824*z)) :
    Q P (946+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+13824*z=946+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_0 inv _ live below
  · have e : 946+13824*z=14770+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_3 inv _ live below
  · have e : 946+13824*z=28594+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_6 inv _ live below

theorem node3_1 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5554+13824*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (5554+13824*z)) :
    Q P (5554+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554+13824*z=5554+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_1 inv _ live below
  · have e : 5554+13824*z=19378+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_4 inv _ live below
  · have e : 5554+13824*z=33202+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_7 inv _ live below

theorem node3_2 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10162+13824*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (10162+13824*z)) :
    Q P (10162+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+13824*z=10162+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_2 inv _ live below
  · have e : 10162+13824*z=23986+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_5 inv _ live below
  · have e : 10162+13824*z=37810+41472*(z/3) := by omega
    rw [e] at live below ⊢
    exact node9_8 inv _ live below

theorem node1_0 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (946+4608*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (946+4608*z)) :
    Q P (946+4608*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+4608*z=946+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_0 inv _ live below
  · have e : 946+4608*z=5554+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_1 inv _ live below
  · have e : 946+4608*z=10162+13824*(z/3) := by omega
    rw [e] at live below ⊢
    exact node3_2 inv _ live below
theorem compSix_paid {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hh : h%16=3) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) :
    Q P (82+288*h) := by
  have eq : 82+288*h=946+4608*(h/16) := by omega
  rw [eq] at live below ⊢
  exact node1_0 inv _ live below

#print axioms compSix_paid
end CollatzConjecture.Row314StratifiedPrice
