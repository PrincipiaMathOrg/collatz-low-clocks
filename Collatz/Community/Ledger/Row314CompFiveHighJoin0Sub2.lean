import Collatz.Community.Ledger.Row314CompFiveHighPage001
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage014
import Collatz.Community.Ledger.Row314CompFiveHighPage019
import Collatz.Community.Ledger.Row314CompFiveHighPage020
import Collatz.Community.Ledger.Row314CompFiveHighPage021
import Collatz.Community.Ledger.Row314CompFiveHighPage022

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node19683_3744 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8628274+45349632*z)) (large : base*unit≤fee (8628274+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8628274+45349632*z)) : Q P (8628274+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8628274+45349632*z=8628274+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_3744 tar inv _ live large below
  · have e : 8628274+45349632*z=53977906+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_23427 tar inv _ live large below
  · have e : 8628274+45349632*z=99327538+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_43110 tar inv _ live large below

theorem node19683_16866 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38861362+45349632*z)) (large : base*unit≤fee (38861362+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (38861362+45349632*z)) : Q P (38861362+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38861362+45349632*z=38861362+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_16866 tar inv _ live large below
  · have e : 38861362+45349632*z=84210994+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_36549 tar inv _ live large below
  · have e : 38861362+45349632*z=129560626+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_56232 tar inv _ live large below

theorem node6561_3744 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8628274+15116544*z)) (large : base*unit≤fee (8628274+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8628274+15116544*z)) : Q P (8628274+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8628274+15116544*z=8628274+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_3744 tar inv _ live large below
  · have e : 8628274+15116544*z=23744818+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10305 tar inv _ live large below
  · have e : 8628274+15116544*z=38861362+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_16866 tar inv _ live large below

theorem node2187_1557 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3589426+5038848*z)) (large : base*unit≤fee (3589426+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3589426+5038848*z)) : Q P (3589426+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3589426+5038848*z=3589426+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1557 tar inv _ live large below
  · have e : 3589426+5038848*z=8628274+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3744 tar inv _ live large below
  · have e : 3589426+5038848*z=13667122+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5931 tar inv _ live large below

theorem node729_99 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (230194+1679616*z)) (large : base*unit≤fee (230194+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (230194+1679616*z)) : Q P (230194+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 230194+1679616*z=230194+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_99 tar inv _ live large below
  · have e : 230194+1679616*z=1909810+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_828 tar inv _ live large below
  · have e : 230194+1679616*z=3589426+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1557 tar inv _ live large below

theorem node243_99 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (230194+559872*z)) (large : base*unit≤fee (230194+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (230194+559872*z)) : Q P (230194+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 230194+559872*z=230194+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_99 tar inv _ live large below
  · have e : 230194+559872*z=790066+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_342 tar inv _ live large below
  · have e : 230194+559872*z=1349938+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_585 tar inv _ live large below

theorem node729_180 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (416818+1679616*z)) (large : base*unit≤fee (416818+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (416818+1679616*z)) : Q P (416818+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 416818+1679616*z=416818+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_180 tar inv _ live large below
  · have e : 416818+1679616*z=2096434+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_909 tar inv _ live large below
  · have e : 416818+1679616*z=3776050+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1638 tar inv _ live large below

theorem node243_180 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (416818+559872*z)) (large : base*unit≤fee (416818+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (416818+559872*z)) : Q P (416818+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 416818+559872*z=416818+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_180 tar inv _ live large below
  · have e : 416818+559872*z=976690+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_423 tar inv _ live large below
  · have e : 416818+559872*z=1536562+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_666 tar inv _ live large below

theorem node81_18 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43570+186624*z)) (large : base*unit≤fee (43570+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43570+186624*z)) : Q P (43570+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43570+186624*z=43570+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_18 tar inv _ live large below
  · have e : 43570+186624*z=230194+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_99 tar inv _ live large below
  · have e : 43570+186624*z=416818+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_180 tar inv _ live large below

theorem node81_45 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (105778+186624*z)) (large : base*unit≤fee (105778+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (105778+186624*z)) : Q P (105778+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 105778+186624*z=105778+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_45 tar inv _ live large below
  · have e : 105778+186624*z=292402+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_126 tar inv _ live large below
  · have e : 105778+186624*z=479026+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_207 tar inv _ live large below

theorem node729_720 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1660978+1679616*z)) (large : base*unit≤fee (1660978+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1660978+1679616*z)) : Q P (1660978+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1660978+1679616*z=1660978+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_720 tar inv _ live large below
  · have e : 1660978+1679616*z=3340594+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1449 tar inv _ live large below
  · have e : 1660978+1679616*z=5020210+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2178 tar inv _ live large below

theorem node243_234 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (541234+559872*z)) (large : base*unit≤fee (541234+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (541234+559872*z)) : Q P (541234+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 541234+559872*z=541234+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_234 tar inv _ live large below
  · have e : 541234+559872*z=1101106+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_477 tar inv _ live large below
  · have e : 541234+559872*z=1660978+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_720 tar inv _ live large below

theorem node81_72 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (167986+186624*z)) (large : base*unit≤fee (167986+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (167986+186624*z)) : Q P (167986+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 167986+186624*z=167986+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_72 tar inv _ live large below
  · have e : 167986+186624*z=354610+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_153 tar inv _ live large below
  · have e : 167986+186624*z=541234+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_234 tar inv _ live large below

theorem node27_18 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43570+62208*z)) (large : base*unit≤fee (43570+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43570+62208*z)) : Q P (43570+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43570+62208*z=43570+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_18 tar inv _ live large below
  · have e : 43570+62208*z=105778+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_45 tar inv _ live large below
  · have e : 43570+62208*z=167986+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_72 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
