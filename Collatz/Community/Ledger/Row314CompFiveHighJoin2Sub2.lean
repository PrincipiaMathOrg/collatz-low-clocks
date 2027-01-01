import Collatz.Community.Ledger.Row314CompFiveHighPage006
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage011
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage016
import Collatz.Community.Ledger.Row314CompFiveHighPage017
import Collatz.Community.Ledger.Row314CompFiveHighPage018

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node2187_344 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (794674+5038848*z)) (large : base*unit≤fee (794674+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (794674+5038848*z)) : Q P (794674+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 794674+5038848*z=794674+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_344 tar inv _ live large below
  · have e : 794674+5038848*z=5833522+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2531 tar inv _ live large below
  · have e : 794674+5038848*z=10872370+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4718 tar inv _ live large below

theorem node6561_1073 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2474290+15116544*z)) (large : base*unit≤fee (2474290+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2474290+15116544*z)) : Q P (2474290+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2474290+15116544*z=2474290+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1073 tar inv _ live large below
  · have e : 2474290+15116544*z=17590834+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7634 tar inv _ live large below
  · have e : 2474290+15116544*z=32707378+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14195 tar inv _ live large below

theorem node6561_3260 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7513138+15116544*z)) (large : base*unit≤fee (7513138+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7513138+15116544*z)) : Q P (7513138+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7513138+15116544*z=7513138+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3260 tar inv _ live large below
  · have e : 7513138+15116544*z=22629682+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9821 tar inv _ live large below
  · have e : 7513138+15116544*z=37746226+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16382 tar inv _ live large below

theorem node2187_1073 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2474290+5038848*z)) (large : base*unit≤fee (2474290+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2474290+5038848*z)) : Q P (2474290+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2474290+5038848*z=2474290+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1073 tar inv _ live large below
  · have e : 2474290+5038848*z=7513138+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3260 tar inv _ live large below
  · have e : 2474290+5038848*z=12551986+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5447 tar inv _ live large below

theorem node729_344 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (794674+1679616*z)) (large : base*unit≤fee (794674+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (794674+1679616*z)) : Q P (794674+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 794674+1679616*z=794674+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_344 tar inv _ live large below
  · have e : 794674+1679616*z=2474290+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1073 tar inv _ live large below
  · have e : 794674+1679616*z=4153906+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1802 tar inv _ live large below

theorem node243_101 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (234802+559872*z)) (large : base*unit≤fee (234802+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (234802+559872*z)) : Q P (234802+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 234802+559872*z=234802+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_101 tar inv _ live large below
  · have e : 234802+559872*z=794674+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_344 tar inv _ live large below
  · have e : 234802+559872*z=1354546+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_587 tar inv _ live large below

theorem node81_20 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (48178+186624*z)) (large : base*unit≤fee (48178+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (48178+186624*z)) : Q P (48178+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 48178+186624*z=48178+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_20 tar inv _ live large below
  · have e : 48178+186624*z=234802+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_101 tar inv _ live large below
  · have e : 48178+186624*z=421426+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_182 tar inv _ live large below

theorem node243_209 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (483634+559872*z)) (large : base*unit≤fee (483634+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (483634+559872*z)) : Q P (483634+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 483634+559872*z=483634+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_209 tar inv _ live large below
  · have e : 483634+559872*z=1043506+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_452 tar inv _ live large below
  · have e : 483634+559872*z=1603378+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_695 tar inv _ live large below

theorem node81_47 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (110386+186624*z)) (large : base*unit≤fee (110386+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (110386+186624*z)) : Q P (110386+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 110386+186624*z=110386+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_47 tar inv _ live large below
  · have e : 110386+186624*z=297010+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_128 tar inv _ live large below
  · have e : 110386+186624*z=483634+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_209 tar inv _ live large below

theorem node243_236 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (545842+559872*z)) (large : base*unit≤fee (545842+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (545842+559872*z)) : Q P (545842+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 545842+559872*z=545842+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_236 tar inv _ live large below
  · have e : 545842+559872*z=1105714+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_479 tar inv _ live large below
  · have e : 545842+559872*z=1665586+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_722 tar inv _ live large below

theorem node81_74 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (172594+186624*z)) (large : base*unit≤fee (172594+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (172594+186624*z)) : Q P (172594+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 172594+186624*z=172594+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_74 tar inv _ live large below
  · have e : 172594+186624*z=359218+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_155 tar inv _ live large below
  · have e : 172594+186624*z=545842+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_236 tar inv _ live large below

theorem node27_20 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (48178+62208*z)) (large : base*unit≤fee (48178+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (48178+62208*z)) : Q P (48178+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 48178+62208*z=48178+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_20 tar inv _ live large below
  · have e : 48178+62208*z=110386+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_47 tar inv _ live large below
  · have e : 48178+62208*z=172594+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_74 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
