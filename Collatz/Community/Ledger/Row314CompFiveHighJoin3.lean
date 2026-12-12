import Collatz.Community.Ledger.Row314CompFiveHighPage001
import Collatz.Community.Ledger.Row314CompFiveHighPage002
import Collatz.Community.Ledger.Row314CompFiveHighPage007
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage011
import Collatz.Community.Ledger.Row314CompFiveHighPage012
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage014
import Collatz.Community.Ledger.Row314CompFiveHighPage015
import Collatz.Community.Ledger.Row314CompFiveHighPage016
import Collatz.Community.Ledger.Row314CompFiveHighPage017
import Collatz.Community.Ledger.Row314CompFiveHighPage018
import Collatz.Community.Ledger.Row314CompFiveHighPage019
import Collatz.Community.Ledger.Row314CompFiveHighPage021
import Collatz.Community.Ledger.Row314CompFiveHighPage022
import Collatz.Community.Ledger.Row314CompFiveHighPage023
import Collatz.Community.Ledger.Row314CompFiveHighPage025
import Collatz.Community.Ledger.Row314CompFiveHighPage026
import Collatz.Community.Ledger.Row314CompFiveHighPage027

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node2187_1947 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4487986+5038848*z)) (large : base*unit≤fee (4487986+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4487986+5038848*z)) : Q P (4487986+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4487986+5038848*z=4487986+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1947 tar inv _ live large below
  · have e : 4487986+5038848*z=9526834+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4134 tar inv _ live large below
  · have e : 4487986+5038848*z=14565682+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6321 tar inv _ live large below

theorem node729_489 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1128754+1679616*z)) (large : base*unit≤fee (1128754+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1128754+1679616*z)) : Q P (1128754+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1128754+1679616*z=1128754+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_489 tar inv _ live large below
  · have e : 1128754+1679616*z=2808370+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1218 tar inv _ live large below
  · have e : 1128754+1679616*z=4487986+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1947 tar inv _ live large below

theorem node243_3 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9010+559872*z)) (large : base*unit≤fee (9010+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9010+559872*z)) : Q P (9010+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9010+559872*z=9010+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_3 tar inv _ live large below
  · have e : 9010+559872*z=568882+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_246 tar inv _ live large below
  · have e : 9010+559872*z=1128754+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_489 tar inv _ live large below

theorem node19683_7941 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (18298162+45349632*z)) (large : base*unit≤fee (18298162+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (18298162+45349632*z)) : Q P (18298162+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18298162+45349632*z=18298162+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_7941 tar inv _ live large below
  · have e : 18298162+45349632*z=63647794+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_27624 tar inv _ live large below
  · have e : 18298162+45349632*z=108997426+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_47307 tar inv _ live large below

theorem node6561_1380 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3181618+15116544*z)) (large : base*unit≤fee (3181618+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3181618+15116544*z)) : Q P (3181618+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3181618+15116544*z=3181618+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1380 tar inv _ live large below
  · have e : 3181618+15116544*z=18298162+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_7941 tar inv _ live large below
  · have e : 3181618+15116544*z=33414706+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14502 tar inv _ live large below

theorem node2187_1380 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3181618+5038848*z)) (large : base*unit≤fee (3181618+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3181618+5038848*z)) : Q P (3181618+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3181618+5038848*z=3181618+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1380 tar inv _ live large below
  · have e : 3181618+5038848*z=8220466+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3567 tar inv _ live large below
  · have e : 3181618+5038848*z=13259314+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5754 tar inv _ live large below

theorem node729_651 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1502002+1679616*z)) (large : base*unit≤fee (1502002+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1502002+1679616*z)) : Q P (1502002+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1502002+1679616*z=1502002+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_651 tar inv _ live large below
  · have e : 1502002+1679616*z=3181618+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1380 tar inv _ live large below
  · have e : 1502002+1679616*z=4861234+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2109 tar inv _ live large below

theorem node243_165 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (382258+559872*z)) (large : base*unit≤fee (382258+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (382258+559872*z)) : Q P (382258+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 382258+559872*z=382258+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_165 tar inv _ live large below
  · have e : 382258+559872*z=942130+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_408 tar inv _ live large below
  · have e : 382258+559872*z=1502002+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_651 tar inv _ live large below

theorem node81_3 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9010+186624*z)) (large : base*unit≤fee (9010+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9010+186624*z)) : Q P (9010+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9010+186624*z=9010+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_3 tar inv _ live large below
  · have e : 9010+186624*z=195634+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_84 tar inv _ live large below
  · have e : 9010+186624*z=382258+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_165 tar inv _ live large below

theorem node19683_1191 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2746162+45349632*z)) (large : base*unit≤fee (2746162+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2746162+45349632*z)) : Q P (2746162+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2746162+45349632*z=2746162+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_1191 tar inv _ live large below
  · have e : 2746162+45349632*z=48095794+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_20874 tar inv _ live large below
  · have e : 2746162+45349632*z=93445426+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_40557 tar inv _ live large below

theorem node6561_1191 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2746162+15116544*z)) (large : base*unit≤fee (2746162+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2746162+15116544*z)) : Q P (2746162+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2746162+15116544*z=2746162+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_1191 tar inv _ live large below
  · have e : 2746162+15116544*z=17862706+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7752 tar inv _ live large below
  · have e : 2746162+15116544*z=32979250+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14313 tar inv _ live large below

theorem node19683_3378 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7785010+45349632*z)) (large : base*unit≤fee (7785010+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7785010+45349632*z)) : Q P (7785010+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7785010+45349632*z=7785010+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_3378 tar inv _ live large below
  · have e : 7785010+45349632*z=53134642+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_23061 tar inv _ live large below
  · have e : 7785010+45349632*z=98484274+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_42744 tar inv _ live large below

theorem node19683_9939 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22901554+45349632*z)) (large : base*unit≤fee (22901554+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22901554+45349632*z)) : Q P (22901554+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22901554+45349632*z=22901554+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_9939 tar inv _ live large below
  · have e : 22901554+45349632*z=68251186+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29622 tar inv _ live large below
  · have e : 22901554+45349632*z=113600818+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49305 tar inv _ live large below

theorem node6561_3378 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7785010+15116544*z)) (large : base*unit≤fee (7785010+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7785010+15116544*z)) : Q P (7785010+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7785010+15116544*z=7785010+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_3378 tar inv _ live large below
  · have e : 7785010+15116544*z=22901554+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_9939 tar inv _ live large below
  · have e : 7785010+15116544*z=38018098+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16500 tar inv _ live large below

theorem node6561_5565 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12823858+15116544*z)) (large : base*unit≤fee (12823858+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12823858+15116544*z)) : Q P (12823858+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12823858+15116544*z=12823858+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5565 tar inv _ live large below
  · have e : 12823858+15116544*z=27940402+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12126 tar inv _ live large below
  · have e : 12823858+15116544*z=43056946+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18687 tar inv _ live large below

theorem node2187_1191 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2746162+5038848*z)) (large : base*unit≤fee (2746162+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2746162+5038848*z)) : Q P (2746162+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2746162+5038848*z=2746162+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1191 tar inv _ live large below
  · have e : 2746162+5038848*z=7785010+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3378 tar inv _ live large below
  · have e : 2746162+5038848*z=12823858+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5565 tar inv _ live large below

theorem node729_462 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1066546+1679616*z)) (large : base*unit≤fee (1066546+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1066546+1679616*z)) : Q P (1066546+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1066546+1679616*z=1066546+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_462 tar inv _ live large below
  · have e : 1066546+1679616*z=2746162+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1191 tar inv _ live large below
  · have e : 1066546+1679616*z=4425778+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1920 tar inv _ live large below

theorem node243_219 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (506674+559872*z)) (large : base*unit≤fee (506674+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (506674+559872*z)) : Q P (506674+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 506674+559872*z=506674+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_219 tar inv _ live large below
  · have e : 506674+559872*z=1066546+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_462 tar inv _ live large below
  · have e : 506674+559872*z=1626418+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_705 tar inv _ live large below

theorem node81_57 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (133426+186624*z)) (large : base*unit≤fee (133426+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (133426+186624*z)) : Q P (133426+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 133426+186624*z=133426+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_57 tar inv _ live large below
  · have e : 133426+186624*z=320050+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_138 tar inv _ live large below
  · have e : 133426+186624*z=506674+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_219 tar inv _ live large below

theorem node27_3 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9010+62208*z)) (large : base*unit≤fee (9010+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9010+62208*z)) : Q P (9010+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9010+62208*z=9010+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_3 tar inv _ live large below
  · have e : 9010+62208*z=71218+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_30 tar inv _ live large below
  · have e : 9010+62208*z=133426+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_57 tar inv _ live large below

theorem node6561_984 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2269234+15116544*z)) (large : base*unit≤fee (2269234+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2269234+15116544*z)) : Q P (2269234+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2269234+15116544*z=2269234+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_984 tar inv _ live large below
  · have e : 2269234+15116544*z=17385778+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7545 tar inv _ live large below
  · have e : 2269234+15116544*z=32502322+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14106 tar inv _ live large below

theorem node6561_3171 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7308082+15116544*z)) (large : base*unit≤fee (7308082+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7308082+15116544*z)) : Q P (7308082+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7308082+15116544*z=7308082+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3171 tar inv _ live large below
  · have e : 7308082+15116544*z=22424626+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9732 tar inv _ live large below
  · have e : 7308082+15116544*z=37541170+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16293 tar inv _ live large below

theorem node6561_5358 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12346930+15116544*z)) (large : base*unit≤fee (12346930+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12346930+15116544*z)) : Q P (12346930+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12346930+15116544*z=12346930+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5358 tar inv _ live large below
  · have e : 12346930+15116544*z=27463474+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11919 tar inv _ live large below
  · have e : 12346930+15116544*z=42580018+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18480 tar inv _ live large below

theorem node2187_984 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2269234+5038848*z)) (large : base*unit≤fee (2269234+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2269234+5038848*z)) : Q P (2269234+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2269234+5038848*z=2269234+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_984 tar inv _ live large below
  · have e : 2269234+5038848*z=7308082+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3171 tar inv _ live large below
  · have e : 2269234+5038848*z=12346930+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5358 tar inv _ live large below

theorem node6561_3900 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8987698+15116544*z)) (large : base*unit≤fee (8987698+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8987698+15116544*z)) : Q P (8987698+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8987698+15116544*z=8987698+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3900 tar inv _ live large below
  · have e : 8987698+15116544*z=24104242+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10461 tar inv _ live large below
  · have e : 8987698+15116544*z=39220786+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17022 tar inv _ live large below

theorem node6561_6087 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (14026546+15116544*z)) (large : base*unit≤fee (14026546+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14026546+15116544*z)) : Q P (14026546+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14026546+15116544*z=14026546+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6087 tar inv _ live large below
  · have e : 14026546+15116544*z=29143090+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12648 tar inv _ live large below
  · have e : 14026546+15116544*z=44259634+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_19209 tar inv _ live large below

theorem node2187_1713 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3948850+5038848*z)) (large : base*unit≤fee (3948850+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3948850+5038848*z)) : Q P (3948850+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3948850+5038848*z=3948850+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1713 tar inv _ live large below
  · have e : 3948850+5038848*z=8987698+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3900 tar inv _ live large below
  · have e : 3948850+5038848*z=14026546+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6087 tar inv _ live large below

theorem node729_255 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (589618+1679616*z)) (large : base*unit≤fee (589618+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (589618+1679616*z)) : Q P (589618+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 589618+1679616*z=589618+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_255 tar inv _ live large below
  · have e : 589618+1679616*z=2269234+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_984 tar inv _ live large below
  · have e : 589618+1679616*z=3948850+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1713 tar inv _ live large below

theorem node6561_498 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1149490+15116544*z)) (large : base*unit≤fee (1149490+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1149490+15116544*z)) : Q P (1149490+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1149490+15116544*z=1149490+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_498 tar inv _ live large below
  · have e : 1149490+15116544*z=16266034+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7059 tar inv _ live large below
  · have e : 1149490+15116544*z=31382578+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13620 tar inv _ live large below

theorem node6561_2685 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6188338+15116544*z)) (large : base*unit≤fee (6188338+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6188338+15116544*z)) : Q P (6188338+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6188338+15116544*z=6188338+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2685 tar inv _ live large below
  · have e : 6188338+15116544*z=21304882+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9246 tar inv _ live large below
  · have e : 6188338+15116544*z=36421426+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15807 tar inv _ live large below

theorem node6561_4872 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11227186+15116544*z)) (large : base*unit≤fee (11227186+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11227186+15116544*z)) : Q P (11227186+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11227186+15116544*z=11227186+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4872 tar inv _ live large below
  · have e : 11227186+15116544*z=26343730+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11433 tar inv _ live large below
  · have e : 11227186+15116544*z=41460274+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17994 tar inv _ live large below

theorem node2187_498 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1149490+5038848*z)) (large : base*unit≤fee (1149490+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1149490+5038848*z)) : Q P (1149490+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1149490+5038848*z=1149490+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_498 tar inv _ live large below
  · have e : 1149490+5038848*z=6188338+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2685 tar inv _ live large below
  · have e : 1149490+5038848*z=11227186+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4872 tar inv _ live large below

theorem node729_498 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1149490+1679616*z)) (large : base*unit≤fee (1149490+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1149490+1679616*z)) : Q P (1149490+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1149490+1679616*z=1149490+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_498 tar inv _ live large below
  · have e : 1149490+1679616*z=2829106+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1227 tar inv _ live large below
  · have e : 1149490+1679616*z=4508722+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1956 tar inv _ live large below

theorem node243_12 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (29746+559872*z)) (large : base*unit≤fee (29746+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29746+559872*z)) : Q P (29746+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29746+559872*z=29746+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_12 tar inv _ live large below
  · have e : 29746+559872*z=589618+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_255 tar inv _ live large below
  · have e : 29746+559872*z=1149490+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_498 tar inv _ live large below

theorem node81_12 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (29746+186624*z)) (large : base*unit≤fee (29746+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29746+186624*z)) : Q P (29746+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29746+186624*z=29746+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_12 tar inv _ live large below
  · have e : 29746+186624*z=216370+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_93 tar inv _ live large below
  · have e : 29746+186624*z=402994+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_174 tar inv _ live large below

theorem node81_66 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (154162+186624*z)) (large : base*unit≤fee (154162+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (154162+186624*z)) : Q P (154162+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 154162+186624*z=154162+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_66 tar inv _ live large below
  · have e : 154162+186624*z=340786+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_147 tar inv _ live large below
  · have e : 154162+186624*z=527410+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_228 tar inv _ live large below

theorem node27_12 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (29746+62208*z)) (large : base*unit≤fee (29746+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29746+62208*z)) : Q P (29746+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29746+62208*z=29746+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_12 tar inv _ live large below
  · have e : 29746+62208*z=91954+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_39 tar inv _ live large below
  · have e : 29746+62208*z=154162+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_66 tar inv _ live large below

theorem node243_21 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (50482+559872*z)) (large : base*unit≤fee (50482+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (50482+559872*z)) : Q P (50482+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 50482+559872*z=50482+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_21 tar inv _ live large below
  · have e : 50482+559872*z=610354+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_264 tar inv _ live large below
  · have e : 50482+559872*z=1170226+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_507 tar inv _ live large below

theorem node6561_1398 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3223090+15116544*z)) (large : base*unit≤fee (3223090+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3223090+15116544*z)) : Q P (3223090+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3223090+15116544*z=3223090+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1398 tar inv _ live large below
  · have e : 3223090+15116544*z=18339634+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7959 tar inv _ live large below
  · have e : 3223090+15116544*z=33456178+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14520 tar inv _ live large below

theorem node6561_3585 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8261938+15116544*z)) (large : base*unit≤fee (8261938+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8261938+15116544*z)) : Q P (8261938+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8261938+15116544*z=8261938+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3585 tar inv _ live large below
  · have e : 8261938+15116544*z=23378482+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10146 tar inv _ live large below
  · have e : 8261938+15116544*z=38495026+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16707 tar inv _ live large below

theorem node6561_5772 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13300786+15116544*z)) (large : base*unit≤fee (13300786+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13300786+15116544*z)) : Q P (13300786+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13300786+15116544*z=13300786+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5772 tar inv _ live large below
  · have e : 13300786+15116544*z=28417330+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12333 tar inv _ live large below
  · have e : 13300786+15116544*z=43533874+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18894 tar inv _ live large below

theorem node2187_1398 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3223090+5038848*z)) (large : base*unit≤fee (3223090+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3223090+5038848*z)) : Q P (3223090+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3223090+5038848*z=3223090+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1398 tar inv _ live large below
  · have e : 3223090+5038848*z=8261938+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3585 tar inv _ live large below
  · have e : 3223090+5038848*z=13300786+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5772 tar inv _ live large below

theorem node729_669 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1543474+1679616*z)) (large : base*unit≤fee (1543474+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1543474+1679616*z)) : Q P (1543474+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1543474+1679616*z=1543474+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_669 tar inv _ live large below
  · have e : 1543474+1679616*z=3223090+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1398 tar inv _ live large below
  · have e : 1543474+1679616*z=4902706+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2127 tar inv _ live large below

theorem node243_183 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (423730+559872*z)) (large : base*unit≤fee (423730+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (423730+559872*z)) : Q P (423730+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 423730+559872*z=423730+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_183 tar inv _ live large below
  · have e : 423730+559872*z=983602+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_426 tar inv _ live large below
  · have e : 423730+559872*z=1543474+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_669 tar inv _ live large below

theorem node81_21 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (50482+186624*z)) (large : base*unit≤fee (50482+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (50482+186624*z)) : Q P (50482+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 50482+186624*z=50482+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_21 tar inv _ live large below
  · have e : 50482+186624*z=237106+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_102 tar inv _ live large below
  · have e : 50482+186624*z=423730+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_183 tar inv _ live large below

theorem node81_48 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (112690+186624*z)) (large : base*unit≤fee (112690+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (112690+186624*z)) : Q P (112690+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 112690+186624*z=112690+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_48 tar inv _ live large below
  · have e : 112690+186624*z=299314+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_129 tar inv _ live large below
  · have e : 112690+186624*z=485938+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_210 tar inv _ live large below

theorem node27_21 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (50482+62208*z)) (large : base*unit≤fee (50482+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (50482+62208*z)) : Q P (50482+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 50482+62208*z=50482+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_21 tar inv _ live large below
  · have e : 50482+62208*z=112690+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_48 tar inv _ live large below
  · have e : 50482+62208*z=174898+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_75 tar inv _ live large below

theorem node9_3 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9010+20736*z)) (large : base*unit≤fee (9010+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9010+20736*z)) : Q P (9010+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9010+20736*z=9010+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_3 tar inv _ live large below
  · have e : 9010+20736*z=29746+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_12 tar inv _ live large below
  · have e : 9010+20736*z=50482+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_21 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
