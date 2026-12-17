import Collatz.Community.Ledger.Row314CompFiveHighPage000
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage011
import Collatz.Community.Ledger.Row314CompFiveHighPage012
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage014
import Collatz.Community.Ledger.Row314CompFiveHighPage015
import Collatz.Community.Ledger.Row314CompFiveHighPage022
import Collatz.Community.Ledger.Row314CompFiveHighPage025
import Collatz.Community.Ledger.Row314CompFiveHighPage028

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node729_324 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (748594+1679616*z)) (large : base*unit≤fee (748594+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (748594+1679616*z)) : Q P (748594+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 748594+1679616*z=748594+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_324 tar inv _ live large below
  · have e : 748594+1679616*z=2428210+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1053 tar inv _ live large below
  · have e : 748594+1679616*z=4107826+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1782 tar inv _ live large below

theorem node243_81 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (188722+559872*z)) (large : base*unit≤fee (188722+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (188722+559872*z)) : Q P (188722+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 188722+559872*z=188722+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_81 tar inv _ live large below
  · have e : 188722+559872*z=748594+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_324 tar inv _ live large below
  · have e : 188722+559872*z=1308466+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_567 tar inv _ live large below

theorem node243_162 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (375346+559872*z)) (large : base*unit≤fee (375346+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (375346+559872*z)) : Q P (375346+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 375346+559872*z=375346+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_162 tar inv _ live large below
  · have e : 375346+559872*z=935218+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_405 tar inv _ live large below
  · have e : 375346+559872*z=1495090+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_648 tar inv _ live large below

theorem node81_0 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2098+186624*z)) (large : base*unit≤fee (2098+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2098+186624*z)) : Q P (2098+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2098+186624*z=2098+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_0 tar inv _ live large below
  · have e : 2098+186624*z=188722+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_81 tar inv _ live large below
  · have e : 2098+186624*z=375346+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_162 tar inv _ live large below

theorem node729_270 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (624178+1679616*z)) (large : base*unit≤fee (624178+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (624178+1679616*z)) : Q P (624178+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 624178+1679616*z=624178+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_270 tar inv _ live large below
  · have e : 624178+1679616*z=2303794+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_999 tar inv _ live large below
  · have e : 624178+1679616*z=3983410+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1728 tar inv _ live large below

theorem node243_27 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (64306+559872*z)) (large : base*unit≤fee (64306+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (64306+559872*z)) : Q P (64306+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 64306+559872*z=64306+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_27 tar inv _ live large below
  · have e : 64306+559872*z=624178+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_270 tar inv _ live large below
  · have e : 64306+559872*z=1184050+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_513 tar inv _ live large below

theorem node729_108 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (250930+1679616*z)) (large : base*unit≤fee (250930+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (250930+1679616*z)) : Q P (250930+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 250930+1679616*z=250930+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_108 tar inv _ live large below
  · have e : 250930+1679616*z=1930546+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_837 tar inv _ live large below
  · have e : 250930+1679616*z=3610162+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1566 tar inv _ live large below

theorem node2187_351 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (810802+5038848*z)) (large : base*unit≤fee (810802+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (810802+5038848*z)) : Q P (810802+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 810802+5038848*z=810802+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_351 tar inv _ live large below
  · have e : 810802+5038848*z=5849650+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2538 tar inv _ live large below
  · have e : 810802+5038848*z=10888498+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4725 tar inv _ live large below

theorem node6561_1080 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2490418+15116544*z)) (large : base*unit≤fee (2490418+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2490418+15116544*z)) : Q P (2490418+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2490418+15116544*z=2490418+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1080 tar inv _ live large below
  · have e : 2490418+15116544*z=17606962+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7641 tar inv _ live large below
  · have e : 2490418+15116544*z=32723506+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14202 tar inv _ live large below

theorem node6561_3267 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7529266+15116544*z)) (large : base*unit≤fee (7529266+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7529266+15116544*z)) : Q P (7529266+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7529266+15116544*z=7529266+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3267 tar inv _ live large below
  · have e : 7529266+15116544*z=22645810+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9828 tar inv _ live large below
  · have e : 7529266+15116544*z=37762354+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16389 tar inv _ live large below

theorem node2187_1080 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2490418+5038848*z)) (large : base*unit≤fee (2490418+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2490418+5038848*z)) : Q P (2490418+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2490418+5038848*z=2490418+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1080 tar inv _ live large below
  · have e : 2490418+5038848*z=7529266+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3267 tar inv _ live large below
  · have e : 2490418+5038848*z=12568114+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5454 tar inv _ live large below

theorem node729_351 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (810802+1679616*z)) (large : base*unit≤fee (810802+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (810802+1679616*z)) : Q P (810802+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 810802+1679616*z=810802+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_351 tar inv _ live large below
  · have e : 810802+1679616*z=2490418+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1080 tar inv _ live large below
  · have e : 810802+1679616*z=4170034+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1809 tar inv _ live large below

theorem node243_108 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (250930+559872*z)) (large : base*unit≤fee (250930+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (250930+559872*z)) : Q P (250930+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 250930+559872*z=250930+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_108 tar inv _ live large below
  · have e : 250930+559872*z=810802+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_351 tar inv _ live large below
  · have e : 250930+559872*z=1370674+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_594 tar inv _ live large below

theorem node81_27 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (64306+186624*z)) (large : base*unit≤fee (64306+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (64306+186624*z)) : Q P (64306+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 64306+186624*z=64306+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_27 tar inv _ live large below
  · have e : 64306+186624*z=250930+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_108 tar inv _ live large below
  · have e : 64306+186624*z=437554+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_189 tar inv _ live large below

theorem node729_297 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (686386+1679616*z)) (large : base*unit≤fee (686386+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (686386+1679616*z)) : Q P (686386+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 686386+1679616*z=686386+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_297 tar inv _ live large below
  · have e : 686386+1679616*z=2366002+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1026 tar inv _ live large below
  · have e : 686386+1679616*z=4045618+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1755 tar inv _ live large below

theorem node729_540 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1246258+1679616*z)) (large : base*unit≤fee (1246258+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1246258+1679616*z)) : Q P (1246258+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1246258+1679616*z=1246258+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_540 tar inv _ live large below
  · have e : 1246258+1679616*z=2925874+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1269 tar inv _ live large below
  · have e : 1246258+1679616*z=4605490+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1998 tar inv _ live large below

theorem node243_54 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (126514+559872*z)) (large : base*unit≤fee (126514+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (126514+559872*z)) : Q P (126514+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 126514+559872*z=126514+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_54 tar inv _ live large below
  · have e : 126514+559872*z=686386+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_297 tar inv _ live large below
  · have e : 126514+559872*z=1246258+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_540 tar inv _ live large below

theorem node19683_18927 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43609906+45349632*z)) (large : base*unit≤fee (43609906+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43609906+45349632*z)) : Q P (43609906+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43609906+45349632*z=43609906+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_18927 tar inv _ live large below
  · have e : 43609906+45349632*z=88959538+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38610 tar inv _ live large below
  · have e : 43609906+45349632*z=134309170+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58293 tar inv _ live large below

theorem node6561_5805 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13376818+15116544*z)) (large : base*unit≤fee (13376818+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13376818+15116544*z)) : Q P (13376818+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13376818+15116544*z=13376818+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5805 tar inv _ live large below
  · have e : 13376818+15116544*z=28493362+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12366 tar inv _ live large below
  · have e : 13376818+15116544*z=43609906+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_18927 tar inv _ live large below

theorem node2187_1431 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3299122+5038848*z)) (large : base*unit≤fee (3299122+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3299122+5038848*z)) : Q P (3299122+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3299122+5038848*z=3299122+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1431 tar inv _ live large below
  · have e : 3299122+5038848*z=8337970+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3618 tar inv _ live large below
  · have e : 3299122+5038848*z=13376818+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5805 tar inv _ live large below

theorem node729_702 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1619506+1679616*z)) (large : base*unit≤fee (1619506+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1619506+1679616*z)) : Q P (1619506+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1619506+1679616*z=1619506+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_702 tar inv _ live large below
  · have e : 1619506+1679616*z=3299122+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1431 tar inv _ live large below
  · have e : 1619506+1679616*z=4978738+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2160 tar inv _ live large below

theorem node243_216 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (499762+559872*z)) (large : base*unit≤fee (499762+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (499762+559872*z)) : Q P (499762+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 499762+559872*z=499762+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_216 tar inv _ live large below
  · have e : 499762+559872*z=1059634+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_459 tar inv _ live large below
  · have e : 499762+559872*z=1619506+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_702 tar inv _ live large below

theorem node81_54 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (126514+186624*z)) (large : base*unit≤fee (126514+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (126514+186624*z)) : Q P (126514+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 126514+186624*z=126514+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_54 tar inv _ live large below
  · have e : 126514+186624*z=313138+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_135 tar inv _ live large below
  · have e : 126514+186624*z=499762+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_216 tar inv _ live large below

theorem node27_0 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2098+62208*z)) (large : base*unit≤fee (2098+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2098+62208*z)) : Q P (2098+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2098+62208*z=2098+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_0 tar inv _ live large below
  · have e : 2098+62208*z=64306+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_27 tar inv _ live large below
  · have e : 2098+62208*z=126514+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_54 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
