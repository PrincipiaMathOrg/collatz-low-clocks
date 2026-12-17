import Collatz.Community.Ledger.Row314CompFiveHighPage004
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage011
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage014
import Collatz.Community.Ledger.Row314CompFiveHighPage015
import Collatz.Community.Ledger.Row314CompFiveHighPage019
import Collatz.Community.Ledger.Row314CompFiveHighPage020
import Collatz.Community.Ledger.Row314CompFiveHighPage021
import Collatz.Community.Ledger.Row314CompFiveHighPage022
import Collatz.Community.Ledger.Row314CompFiveHighPage026

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node243_7 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (18226+559872*z)) (large : base*unit≤fee (18226+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (18226+559872*z)) : Q P (18226+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18226+559872*z=18226+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_7 tar inv _ live large below
  · have e : 18226+559872*z=578098+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_250 tar inv _ live large below
  · have e : 18226+559872*z=1137970+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_493 tar inv _ live large below

theorem node81_7 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (18226+186624*z)) (large : base*unit≤fee (18226+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (18226+186624*z)) : Q P (18226+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18226+186624*z=18226+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_7 tar inv _ live large below
  · have e : 18226+186624*z=204850+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_88 tar inv _ live large below
  · have e : 18226+186624*z=391474+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_169 tar inv _ live large below

theorem node19683_9673 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22288690+45349632*z)) (large : base*unit≤fee (22288690+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22288690+45349632*z)) : Q P (22288690+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22288690+45349632*z=22288690+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_9673 tar inv _ live large below
  · have e : 22288690+45349632*z=67638322+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29356 tar inv _ live large below
  · have e : 22288690+45349632*z=112987954+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49039 tar inv _ live large below

theorem node19683_16234 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37405234+45349632*z)) (large : base*unit≤fee (37405234+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (37405234+45349632*z)) : Q P (37405234+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37405234+45349632*z=37405234+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_16234 tar inv _ live large below
  · have e : 37405234+45349632*z=82754866+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_35917 tar inv _ live large below
  · have e : 37405234+45349632*z=128104498+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_55600 tar inv _ live large below

theorem node6561_3112 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7172146+15116544*z)) (large : base*unit≤fee (7172146+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7172146+15116544*z)) : Q P (7172146+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7172146+15116544*z=7172146+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3112 tar inv _ live large below
  · have e : 7172146+15116544*z=22288690+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_9673 tar inv _ live large below
  · have e : 7172146+15116544*z=37405234+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_16234 tar inv _ live large below

theorem node6561_5299 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12210994+15116544*z)) (large : base*unit≤fee (12210994+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12210994+15116544*z)) : Q P (12210994+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12210994+15116544*z=12210994+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5299 tar inv _ live large below
  · have e : 12210994+15116544*z=27327538+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11860 tar inv _ live large below
  · have e : 12210994+15116544*z=42444082+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18421 tar inv _ live large below

theorem node2187_925 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2133298+5038848*z)) (large : base*unit≤fee (2133298+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2133298+5038848*z)) : Q P (2133298+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2133298+5038848*z=2133298+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_925 tar inv _ live large below
  · have e : 2133298+5038848*z=7172146+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3112 tar inv _ live large below
  · have e : 2133298+5038848*z=12210994+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5299 tar inv _ live large below

theorem node729_196 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (453682+1679616*z)) (large : base*unit≤fee (453682+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (453682+1679616*z)) : Q P (453682+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 453682+1679616*z=453682+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_196 tar inv _ live large below
  · have e : 453682+1679616*z=2133298+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_925 tar inv _ live large below
  · have e : 453682+1679616*z=3812914+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1654 tar inv _ live large below

theorem node243_196 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (453682+559872*z)) (large : base*unit≤fee (453682+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (453682+559872*z)) : Q P (453682+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 453682+559872*z=453682+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_196 tar inv _ live large below
  · have e : 453682+559872*z=1013554+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_439 tar inv _ live large below
  · have e : 453682+559872*z=1573426+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_682 tar inv _ live large below

theorem node81_34 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (80434+186624*z)) (large : base*unit≤fee (80434+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (80434+186624*z)) : Q P (80434+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 80434+186624*z=80434+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_34 tar inv _ live large below
  · have e : 80434+186624*z=267058+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_115 tar inv _ live large below
  · have e : 80434+186624*z=453682+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_196 tar inv _ live large below

theorem node19683_2410 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5554738+45349632*z)) (large : base*unit≤fee (5554738+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5554738+45349632*z)) : Q P (5554738+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554738+45349632*z=5554738+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_2410 tar inv _ live large below
  · have e : 5554738+45349632*z=50904370+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_22093 tar inv _ live large below
  · have e : 5554738+45349632*z=96254002+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_41776 tar inv _ live large below

theorem node6561_2410 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5554738+15116544*z)) (large : base*unit≤fee (5554738+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5554738+15116544*z)) : Q P (5554738+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554738+15116544*z=5554738+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_2410 tar inv _ live large below
  · have e : 5554738+15116544*z=20671282+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8971 tar inv _ live large below
  · have e : 5554738+15116544*z=35787826+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15532 tar inv _ live large below

theorem node19683_4597 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10593586+45349632*z)) (large : base*unit≤fee (10593586+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10593586+45349632*z)) : Q P (10593586+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10593586+45349632*z=10593586+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_4597 tar inv _ live large below
  · have e : 10593586+45349632*z=55943218+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_24280 tar inv _ live large below
  · have e : 10593586+45349632*z=101292850+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_43963 tar inv _ live large below

theorem node19683_11158 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (25710130+45349632*z)) (large : base*unit≤fee (25710130+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (25710130+45349632*z)) : Q P (25710130+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 25710130+45349632*z=25710130+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_11158 tar inv _ live large below
  · have e : 25710130+45349632*z=71059762+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_30841 tar inv _ live large below
  · have e : 25710130+45349632*z=116409394+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_50524 tar inv _ live large below

theorem node19683_17719 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (40826674+45349632*z)) (large : base*unit≤fee (40826674+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (40826674+45349632*z)) : Q P (40826674+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 40826674+45349632*z=40826674+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_17719 tar inv _ live large below
  · have e : 40826674+45349632*z=86176306+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37402 tar inv _ live large below
  · have e : 40826674+45349632*z=131525938+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_57085 tar inv _ live large below

theorem node6561_4597 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10593586+15116544*z)) (large : base*unit≤fee (10593586+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10593586+15116544*z)) : Q P (10593586+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10593586+15116544*z=10593586+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_4597 tar inv _ live large below
  · have e : 10593586+15116544*z=25710130+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_11158 tar inv _ live large below
  · have e : 10593586+15116544*z=40826674+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_17719 tar inv _ live large below

theorem node2187_223 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (515890+5038848*z)) (large : base*unit≤fee (515890+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (515890+5038848*z)) : Q P (515890+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 515890+5038848*z=515890+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_223 tar inv _ live large below
  · have e : 515890+5038848*z=5554738+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2410 tar inv _ live large below
  · have e : 515890+5038848*z=10593586+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4597 tar inv _ live large below

theorem node729_223 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (515890+1679616*z)) (large : base*unit≤fee (515890+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (515890+1679616*z)) : Q P (515890+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 515890+1679616*z=515890+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_223 tar inv _ live large below
  · have e : 515890+1679616*z=2195506+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_952 tar inv _ live large below
  · have e : 515890+1679616*z=3875122+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1681 tar inv _ live large below

theorem node243_223 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (515890+559872*z)) (large : base*unit≤fee (515890+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (515890+559872*z)) : Q P (515890+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 515890+559872*z=515890+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_223 tar inv _ live large below
  · have e : 515890+559872*z=1075762+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_466 tar inv _ live large below
  · have e : 515890+559872*z=1635634+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_709 tar inv _ live large below

theorem node81_61 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (142642+186624*z)) (large : base*unit≤fee (142642+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (142642+186624*z)) : Q P (142642+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 142642+186624*z=142642+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_61 tar inv _ live large below
  · have e : 142642+186624*z=329266+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_142 tar inv _ live large below
  · have e : 142642+186624*z=515890+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_223 tar inv _ live large below

theorem node27_7 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (18226+62208*z)) (large : base*unit≤fee (18226+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (18226+62208*z)) : Q P (18226+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18226+62208*z=18226+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_7 tar inv _ live large below
  · have e : 18226+62208*z=80434+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_34 tar inv _ live large below
  · have e : 18226+62208*z=142642+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_61 tar inv _ live large below

theorem node81_43 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (101170+186624*z)) (large : base*unit≤fee (101170+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (101170+186624*z)) : Q P (101170+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 101170+186624*z=101170+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_43 tar inv _ live large below
  · have e : 101170+186624*z=287794+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_124 tar inv _ live large below
  · have e : 101170+186624*z=474418+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_205 tar inv _ live large below

theorem node27_16 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38962+62208*z)) (large : base*unit≤fee (38962+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (38962+62208*z)) : Q P (38962+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38962+62208*z=38962+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_16 tar inv _ live large below
  · have e : 38962+62208*z=101170+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_43 tar inv _ live large below
  · have e : 38962+62208*z=163378+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_70 tar inv _ live large below

theorem node9_7 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (18226+20736*z)) (large : base*unit≤fee (18226+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (18226+20736*z)) : Q P (18226+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18226+20736*z=18226+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_7 tar inv _ live large below
  · have e : 18226+20736*z=38962+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_16 tar inv _ live large below
  · have e : 18226+20736*z=59698+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_25 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
