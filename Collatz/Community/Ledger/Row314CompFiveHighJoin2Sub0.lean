import Collatz.Community.Ledger.Row314CompFiveHighPage004
import Collatz.Community.Ledger.Row314CompFiveHighPage005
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
import Collatz.Community.Ledger.Row314CompFiveHighPage024
import Collatz.Community.Ledger.Row314CompFiveHighPage026
import Collatz.Community.Ledger.Row314CompFiveHighPage027

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node6561_2189 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5045554+15116544*z)) (large : base*unit≤fee (5045554+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5045554+15116544*z)) : Q P (5045554+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5045554+15116544*z=5045554+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2189 tar inv _ live large below
  · have e : 5045554+15116544*z=20162098+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8750 tar inv _ live large below
  · have e : 5045554+15116544*z=35278642+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15311 tar inv _ live large below

theorem node2187_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+5038848*z)) (large : base*unit≤fee (6706+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+5038848*z)) : Q P (6706+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+5038848*z=6706+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2 tar inv _ live large below
  · have e : 6706+5038848*z=5045554+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2189 tar inv _ live large below
  · have e : 6706+5038848*z=10084402+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4376 tar inv _ live large below

theorem node729_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+1679616*z)) (large : base*unit≤fee (6706+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+1679616*z)) : Q P (6706+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+1679616*z=6706+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2 tar inv _ live large below
  · have e : 6706+1679616*z=1686322+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_731 tar inv _ live large below
  · have e : 6706+1679616*z=3365938+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1460 tar inv _ live large below

theorem node19683_8993 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (20721970+45349632*z)) (large : base*unit≤fee (20721970+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (20721970+45349632*z)) : Q P (20721970+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 20721970+45349632*z=20721970+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_8993 tar inv _ live large below
  · have e : 20721970+45349632*z=66071602+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_28676 tar inv _ live large below
  · have e : 20721970+45349632*z=111421234+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_48359 tar inv _ live large below

theorem node6561_2432 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5605426+15116544*z)) (large : base*unit≤fee (5605426+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5605426+15116544*z)) : Q P (5605426+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5605426+15116544*z=5605426+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2432 tar inv _ live large below
  · have e : 5605426+15116544*z=20721970+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_8993 tar inv _ live large below
  · have e : 5605426+15116544*z=35838514+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15554 tar inv _ live large below

theorem node19683_4619 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10644274+45349632*z)) (large : base*unit≤fee (10644274+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10644274+45349632*z)) : Q P (10644274+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10644274+45349632*z=10644274+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_4619 tar inv _ live large below
  · have e : 10644274+45349632*z=55993906+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_24302 tar inv _ live large below
  · have e : 10644274+45349632*z=101343538+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_43985 tar inv _ live large below

theorem node19683_11180 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (25760818+45349632*z)) (large : base*unit≤fee (25760818+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (25760818+45349632*z)) : Q P (25760818+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 25760818+45349632*z=25760818+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_11180 tar inv _ live large below
  · have e : 25760818+45349632*z=71110450+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_30863 tar inv _ live large below
  · have e : 25760818+45349632*z=116460082+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_50546 tar inv _ live large below

theorem node19683_17741 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (40877362+45349632*z)) (large : base*unit≤fee (40877362+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (40877362+45349632*z)) : Q P (40877362+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 40877362+45349632*z=40877362+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_17741 tar inv _ live large below
  · have e : 40877362+45349632*z=86226994+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37424 tar inv _ live large below
  · have e : 40877362+45349632*z=131576626+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_57107 tar inv _ live large below

theorem node6561_4619 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10644274+15116544*z)) (large : base*unit≤fee (10644274+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10644274+15116544*z)) : Q P (10644274+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10644274+15116544*z=10644274+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_4619 tar inv _ live large below
  · have e : 10644274+15116544*z=25760818+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_11180 tar inv _ live large below
  · have e : 10644274+15116544*z=40877362+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_17741 tar inv _ live large below

theorem node2187_245 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (566578+5038848*z)) (large : base*unit≤fee (566578+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (566578+5038848*z)) : Q P (566578+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 566578+5038848*z=566578+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_245 tar inv _ live large below
  · have e : 566578+5038848*z=5605426+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2432 tar inv _ live large below
  · have e : 566578+5038848*z=10644274+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4619 tar inv _ live large below

theorem node729_245 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (566578+1679616*z)) (large : base*unit≤fee (566578+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (566578+1679616*z)) : Q P (566578+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 566578+1679616*z=566578+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_245 tar inv _ live large below
  · have e : 566578+1679616*z=2246194+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_974 tar inv _ live large below
  · have e : 566578+1679616*z=3925810+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1703 tar inv _ live large below

theorem node243_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+559872*z)) (large : base*unit≤fee (6706+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+559872*z)) : Q P (6706+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+559872*z=6706+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_2 tar inv _ live large below
  · have e : 6706+559872*z=566578+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_245 tar inv _ live large below
  · have e : 6706+559872*z=1126450+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_488 tar inv _ live large below

theorem node6561_812 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1872946+15116544*z)) (large : base*unit≤fee (1872946+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1872946+15116544*z)) : Q P (1872946+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1872946+15116544*z=1872946+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_812 tar inv _ live large below
  · have e : 1872946+15116544*z=16989490+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7373 tar inv _ live large below
  · have e : 1872946+15116544*z=32106034+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13934 tar inv _ live large below

theorem node6561_2999 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6911794+15116544*z)) (large : base*unit≤fee (6911794+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6911794+15116544*z)) : Q P (6911794+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6911794+15116544*z=6911794+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2999 tar inv _ live large below
  · have e : 6911794+15116544*z=22028338+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9560 tar inv _ live large below
  · have e : 6911794+15116544*z=37144882+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16121 tar inv _ live large below

theorem node6561_5186 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11950642+15116544*z)) (large : base*unit≤fee (11950642+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11950642+15116544*z)) : Q P (11950642+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11950642+15116544*z=11950642+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5186 tar inv _ live large below
  · have e : 11950642+15116544*z=27067186+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11747 tar inv _ live large below
  · have e : 11950642+15116544*z=42183730+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18308 tar inv _ live large below

theorem node2187_812 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1872946+5038848*z)) (large : base*unit≤fee (1872946+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1872946+5038848*z)) : Q P (1872946+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1872946+5038848*z=1872946+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_812 tar inv _ live large below
  · have e : 1872946+5038848*z=6911794+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2999 tar inv _ live large below
  · have e : 1872946+5038848*z=11950642+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5186 tar inv _ live large below

theorem node729_83 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (193330+1679616*z)) (large : base*unit≤fee (193330+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (193330+1679616*z)) : Q P (193330+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 193330+1679616*z=193330+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_83 tar inv _ live large below
  · have e : 193330+1679616*z=1872946+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_812 tar inv _ live large below
  · have e : 193330+1679616*z=3552562+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1541 tar inv _ live large below

theorem node19683_10046 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23148082+45349632*z)) (large : base*unit≤fee (23148082+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (23148082+45349632*z)) : Q P (23148082+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23148082+45349632*z=23148082+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_10046 tar inv _ live large below
  · have e : 23148082+45349632*z=68497714+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29729 tar inv _ live large below
  · have e : 23148082+45349632*z=113847346+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49412 tar inv _ live large below

theorem node6561_3485 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8031538+15116544*z)) (large : base*unit≤fee (8031538+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8031538+15116544*z)) : Q P (8031538+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8031538+15116544*z=8031538+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3485 tar inv _ live large below
  · have e : 8031538+15116544*z=23148082+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_10046 tar inv _ live large below
  · have e : 8031538+15116544*z=38264626+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16607 tar inv _ live large below

theorem node19683_5672 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13070386+45349632*z)) (large : base*unit≤fee (13070386+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13070386+45349632*z)) : Q P (13070386+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13070386+45349632*z=13070386+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5672 tar inv _ live large below
  · have e : 13070386+45349632*z=58420018+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25355 tar inv _ live large below
  · have e : 13070386+45349632*z=103769650+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45038 tar inv _ live large below

theorem node19683_12233 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28186930+45349632*z)) (large : base*unit≤fee (28186930+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28186930+45349632*z)) : Q P (28186930+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28186930+45349632*z=28186930+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12233 tar inv _ live large below
  · have e : 28186930+45349632*z=73536562+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_31916 tar inv _ live large below
  · have e : 28186930+45349632*z=118886194+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51599 tar inv _ live large below

theorem node6561_5672 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13070386+15116544*z)) (large : base*unit≤fee (13070386+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13070386+15116544*z)) : Q P (13070386+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13070386+15116544*z=13070386+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5672 tar inv _ live large below
  · have e : 13070386+15116544*z=28186930+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12233 tar inv _ live large below
  · have e : 13070386+15116544*z=43303474+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18794 tar inv _ live large below

theorem node2187_1298 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2992690+5038848*z)) (large : base*unit≤fee (2992690+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2992690+5038848*z)) : Q P (2992690+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2992690+5038848*z=2992690+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1298 tar inv _ live large below
  · have e : 2992690+5038848*z=8031538+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3485 tar inv _ live large below
  · have e : 2992690+5038848*z=13070386+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5672 tar inv _ live large below

theorem node729_569 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1313074+1679616*z)) (large : base*unit≤fee (1313074+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1313074+1679616*z)) : Q P (1313074+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1313074+1679616*z=1313074+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_569 tar inv _ live large below
  · have e : 1313074+1679616*z=2992690+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1298 tar inv _ live large below
  · have e : 1313074+1679616*z=4672306+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2027 tar inv _ live large below

theorem node243_83 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (193330+559872*z)) (large : base*unit≤fee (193330+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (193330+559872*z)) : Q P (193330+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 193330+559872*z=193330+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_83 tar inv _ live large below
  · have e : 193330+559872*z=753202+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_326 tar inv _ live large below
  · have e : 193330+559872*z=1313074+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_569 tar inv _ live large below

theorem node6561_5024 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11577394+15116544*z)) (large : base*unit≤fee (11577394+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11577394+15116544*z)) : Q P (11577394+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11577394+15116544*z=11577394+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5024 tar inv _ live large below
  · have e : 11577394+15116544*z=26693938+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11585 tar inv _ live large below
  · have e : 11577394+15116544*z=41810482+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18146 tar inv _ live large below

theorem node2187_650 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1499698+5038848*z)) (large : base*unit≤fee (1499698+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1499698+5038848*z)) : Q P (1499698+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1499698+5038848*z=1499698+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_650 tar inv _ live large below
  · have e : 1499698+5038848*z=6538546+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2837 tar inv _ live large below
  · have e : 1499698+5038848*z=11577394+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5024 tar inv _ live large below

theorem node19683_17417 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (40130866+45349632*z)) (large : base*unit≤fee (40130866+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (40130866+45349632*z)) : Q P (40130866+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 40130866+45349632*z=40130866+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_17417 tar inv _ live large below
  · have e : 40130866+45349632*z=85480498+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37100 tar inv _ live large below
  · have e : 40130866+45349632*z=130830130+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_56783 tar inv _ live large below

theorem node6561_4295 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9897778+15116544*z)) (large : base*unit≤fee (9897778+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9897778+15116544*z)) : Q P (9897778+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9897778+15116544*z=9897778+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4295 tar inv _ live large below
  · have e : 9897778+15116544*z=25014322+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10856 tar inv _ live large below
  · have e : 9897778+15116544*z=40130866+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_17417 tar inv _ live large below

theorem node2187_2108 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4858930+5038848*z)) (large : base*unit≤fee (4858930+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4858930+5038848*z)) : Q P (4858930+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4858930+5038848*z=4858930+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2108 tar inv _ live large below
  · have e : 4858930+5038848*z=9897778+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4295 tar inv _ live large below
  · have e : 4858930+5038848*z=14936626+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6482 tar inv _ live large below

theorem node729_650 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1499698+1679616*z)) (large : base*unit≤fee (1499698+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1499698+1679616*z)) : Q P (1499698+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1499698+1679616*z=1499698+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_650 tar inv _ live large below
  · have e : 1499698+1679616*z=3179314+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1379 tar inv _ live large below
  · have e : 1499698+1679616*z=4858930+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2108 tar inv _ live large below

theorem node243_164 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (379954+559872*z)) (large : base*unit≤fee (379954+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (379954+559872*z)) : Q P (379954+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 379954+559872*z=379954+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_164 tar inv _ live large below
  · have e : 379954+559872*z=939826+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_407 tar inv _ live large below
  · have e : 379954+559872*z=1499698+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_650 tar inv _ live large below

theorem node81_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+186624*z)) (large : base*unit≤fee (6706+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+186624*z)) : Q P (6706+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+186624*z=6706+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_2 tar inv _ live large below
  · have e : 6706+186624*z=193330+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_83 tar inv _ live large below
  · have e : 6706+186624*z=379954+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_164 tar inv _ live large below

theorem node2187_1001 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2308402+5038848*z)) (large : base*unit≤fee (2308402+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2308402+5038848*z)) : Q P (2308402+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2308402+5038848*z=2308402+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1001 tar inv _ live large below
  · have e : 2308402+5038848*z=7347250+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3188 tar inv _ live large below
  · have e : 2308402+5038848*z=12386098+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5375 tar inv _ live large below

theorem node729_272 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (628786+1679616*z)) (large : base*unit≤fee (628786+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (628786+1679616*z)) : Q P (628786+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 628786+1679616*z=628786+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_272 tar inv _ live large below
  · have e : 628786+1679616*z=2308402+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1001 tar inv _ live large below
  · have e : 628786+1679616*z=3988018+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1730 tar inv _ live large below

theorem node6561_5618 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12945970+15116544*z)) (large : base*unit≤fee (12945970+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12945970+15116544*z)) : Q P (12945970+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12945970+15116544*z=12945970+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5618 tar inv _ live large below
  · have e : 12945970+15116544*z=28062514+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12179 tar inv _ live large below
  · have e : 12945970+15116544*z=43179058+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18740 tar inv _ live large below

theorem node2187_1244 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2868274+5038848*z)) (large : base*unit≤fee (2868274+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2868274+5038848*z)) : Q P (2868274+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2868274+5038848*z=2868274+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1244 tar inv _ live large below
  · have e : 2868274+5038848*z=7907122+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3431 tar inv _ live large below
  · have e : 2868274+5038848*z=12945970+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5618 tar inv _ live large below

theorem node729_515 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1188658+1679616*z)) (large : base*unit≤fee (1188658+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1188658+1679616*z)) : Q P (1188658+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1188658+1679616*z=1188658+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_515 tar inv _ live large below
  · have e : 1188658+1679616*z=2868274+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1244 tar inv _ live large below
  · have e : 1188658+1679616*z=4547890+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1973 tar inv _ live large below

theorem node243_29 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (68914+559872*z)) (large : base*unit≤fee (68914+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68914+559872*z)) : Q P (68914+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 68914+559872*z=68914+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_29 tar inv _ live large below
  · have e : 68914+559872*z=628786+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_272 tar inv _ live large below
  · have e : 68914+559872*z=1188658+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_515 tar inv _ live large below

theorem node729_110 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (255538+1679616*z)) (large : base*unit≤fee (255538+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (255538+1679616*z)) : Q P (255538+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 255538+1679616*z=255538+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_110 tar inv _ live large below
  · have e : 255538+1679616*z=1935154+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_839 tar inv _ live large below
  · have e : 255538+1679616*z=3614770+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1568 tar inv _ live large below

theorem node243_110 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (255538+559872*z)) (large : base*unit≤fee (255538+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (255538+559872*z)) : Q P (255538+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 255538+559872*z=255538+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_110 tar inv _ live large below
  · have e : 255538+559872*z=815410+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_353 tar inv _ live large below
  · have e : 255538+559872*z=1375282+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_596 tar inv _ live large below

theorem node81_29 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (68914+186624*z)) (large : base*unit≤fee (68914+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68914+186624*z)) : Q P (68914+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 68914+186624*z=68914+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_29 tar inv _ live large below
  · have e : 68914+186624*z=255538+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_110 tar inv _ live large below
  · have e : 68914+186624*z=442162+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_191 tar inv _ live large below

theorem node2187_137 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (317746+5038848*z)) (large : base*unit≤fee (317746+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (317746+5038848*z)) : Q P (317746+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 317746+5038848*z=317746+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_137 tar inv _ live large below
  · have e : 317746+5038848*z=5356594+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2324 tar inv _ live large below
  · have e : 317746+5038848*z=10395442+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4511 tar inv _ live large below

theorem node6561_866 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1997362+15116544*z)) (large : base*unit≤fee (1997362+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1997362+15116544*z)) : Q P (1997362+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1997362+15116544*z=1997362+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_866 tar inv _ live large below
  · have e : 1997362+15116544*z=17113906+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7427 tar inv _ live large below
  · have e : 1997362+15116544*z=32230450+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13988 tar inv _ live large below

theorem node19683_9614 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22152754+45349632*z)) (large : base*unit≤fee (22152754+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22152754+45349632*z)) : Q P (22152754+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22152754+45349632*z=22152754+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_9614 tar inv _ live large below
  · have e : 22152754+45349632*z=67502386+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29297 tar inv _ live large below
  · have e : 22152754+45349632*z=112852018+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_48980 tar inv _ live large below

theorem node6561_3053 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7036210+15116544*z)) (large : base*unit≤fee (7036210+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7036210+15116544*z)) : Q P (7036210+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7036210+15116544*z=7036210+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3053 tar inv _ live large below
  · have e : 7036210+15116544*z=22152754+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_9614 tar inv _ live large below
  · have e : 7036210+15116544*z=37269298+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16175 tar inv _ live large below

theorem node19683_5240 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12075058+45349632*z)) (large : base*unit≤fee (12075058+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12075058+45349632*z)) : Q P (12075058+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12075058+45349632*z=12075058+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5240 tar inv _ live large below
  · have e : 12075058+45349632*z=57424690+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_24923 tar inv _ live large below
  · have e : 12075058+45349632*z=102774322+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_44606 tar inv _ live large below

theorem node6561_5240 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12075058+15116544*z)) (large : base*unit≤fee (12075058+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12075058+15116544*z)) : Q P (12075058+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12075058+15116544*z=12075058+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5240 tar inv _ live large below
  · have e : 12075058+15116544*z=27191602+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11801 tar inv _ live large below
  · have e : 12075058+15116544*z=42308146+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18362 tar inv _ live large below

theorem node2187_866 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1997362+5038848*z)) (large : base*unit≤fee (1997362+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1997362+5038848*z)) : Q P (1997362+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1997362+5038848*z=1997362+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_866 tar inv _ live large below
  · have e : 1997362+5038848*z=7036210+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3053 tar inv _ live large below
  · have e : 1997362+5038848*z=12075058+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5240 tar inv _ live large below

theorem node729_137 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (317746+1679616*z)) (large : base*unit≤fee (317746+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (317746+1679616*z)) : Q P (317746+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 317746+1679616*z=317746+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_137 tar inv _ live large below
  · have e : 317746+1679616*z=1997362+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_866 tar inv _ live large below
  · have e : 317746+1679616*z=3676978+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1595 tar inv _ live large below

theorem node243_137 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (317746+559872*z)) (large : base*unit≤fee (317746+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (317746+559872*z)) : Q P (317746+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 317746+559872*z=317746+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_137 tar inv _ live large below
  · have e : 317746+559872*z=877618+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_380 tar inv _ live large below
  · have e : 317746+559872*z=1437490+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_623 tar inv _ live large below

theorem node2187_1919 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4423474+5038848*z)) (large : base*unit≤fee (4423474+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4423474+5038848*z)) : Q P (4423474+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4423474+5038848*z=4423474+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1919 tar inv _ live large below
  · have e : 4423474+5038848*z=9462322+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4106 tar inv _ live large below
  · have e : 4423474+5038848*z=14501170+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6293 tar inv _ live large below

theorem node729_461 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1064242+1679616*z)) (large : base*unit≤fee (1064242+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1064242+1679616*z)) : Q P (1064242+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1064242+1679616*z=1064242+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_461 tar inv _ live large below
  · have e : 1064242+1679616*z=2743858+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1190 tar inv _ live large below
  · have e : 1064242+1679616*z=4423474+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1919 tar inv _ live large below

theorem node243_218 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (504370+559872*z)) (large : base*unit≤fee (504370+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (504370+559872*z)) : Q P (504370+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 504370+559872*z=504370+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_218 tar inv _ live large below
  · have e : 504370+559872*z=1064242+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_461 tar inv _ live large below
  · have e : 504370+559872*z=1624114+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_704 tar inv _ live large below

theorem node81_56 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (131122+186624*z)) (large : base*unit≤fee (131122+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (131122+186624*z)) : Q P (131122+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 131122+186624*z=131122+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_56 tar inv _ live large below
  · have e : 131122+186624*z=317746+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_137 tar inv _ live large below
  · have e : 131122+186624*z=504370+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_218 tar inv _ live large below

theorem node27_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+62208*z)) (large : base*unit≤fee (6706+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+62208*z)) : Q P (6706+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+62208*z=6706+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_2 tar inv _ live large below
  · have e : 6706+62208*z=68914+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_29 tar inv _ live large below
  · have e : 6706+62208*z=131122+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_56 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
