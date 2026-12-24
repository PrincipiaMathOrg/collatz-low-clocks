import Collatz.Community.Ledger.Row314CompFiveHighJoin0
import Collatz.Community.Ledger.Row314CompFiveHighJoin1
import Collatz.Community.Ledger.Row314CompFiveHighJoin2
import Collatz.Community.Ledger.Row314CompFiveHighJoin3
import Collatz.Community.Ledger.Row314CompFiveHighJoin4
import Collatz.Community.Ledger.Row314CompFiveHighJoin5
import Collatz.Community.Ledger.Row314CompFiveHighJoin6
import Collatz.Community.Ledger.Row314CompFiveHighJoin7
import Collatz.Community.Ledger.Row314CompFiveHighJoin8

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node3_0 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2098+6912*z)) (large : base*unit≤fee (2098+6912*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2098+6912*z)) : Q P (2098+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2098+6912*z=2098+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_0 tar inv _ live large below
  · have e : 2098+6912*z=9010+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_3 tar inv _ live large below
  · have e : 2098+6912*z=15922+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_6 tar inv _ live large below

theorem node3_1 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4402+6912*z)) (large : base*unit≤fee (4402+6912*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4402+6912*z)) : Q P (4402+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4402+6912*z=4402+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_1 tar inv _ live large below
  · have e : 4402+6912*z=11314+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_4 tar inv _ live large below
  · have e : 4402+6912*z=18226+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_7 tar inv _ live large below

theorem node3_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+6912*z)) (large : base*unit≤fee (6706+6912*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+6912*z)) : Q P (6706+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+6912*z=6706+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_2 tar inv _ live large below
  · have e : 6706+6912*z=13618+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_5 tar inv _ live large below
  · have e : 6706+6912*z=20530+20736*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node9_8 tar inv _ live large below

theorem node1_0 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2098+2304*z)) (large : base*unit≤fee (2098+2304*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2098+2304*z)) : Q P (2098+2304*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2098+2304*z=2098+6912*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node3_0 tar inv _ live large below
  · have e : 2098+2304*z=4402+6912*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node3_1 tar inv _ live large below
  · have e : 2098+2304*z=6706+6912*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node3_2 tar inv _ live large below

/-- Every high-priced member of companion height five is paid by the same helper book. -/
theorem compFive_paid {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (family : h%8=7)
    (live : Live (82+288*h)) (large : base*unit≤fee (82+288*h))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+288*h)) : Q P (82+288*h) := by
  have eq : 82+288*h=2098+2304*(h/8) := by omega
  rw [eq] at live large below ⊢
  exact node1_0 tar inv _ live large below

#print axioms compFive_paid

end CollatzConjecture.Row314CompFiveHigh
