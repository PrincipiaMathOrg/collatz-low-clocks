import Collatz.Community.Ledger.Row314CompFiveHighPage002
import Collatz.Community.Ledger.Row314CompFiveHighPage003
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

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node81_1 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4402+186624*z)) (large : base*unit≤fee (4402+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4402+186624*z)) : Q P (4402+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4402+186624*z=4402+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_1 tar inv _ live large below
  · have e : 4402+186624*z=191026+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_82 tar inv _ live large below
  · have e : 4402+186624*z=377650+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_163 tar inv _ live large below

theorem node243_109 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (253234+559872*z)) (large : base*unit≤fee (253234+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (253234+559872*z)) : Q P (253234+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 253234+559872*z=253234+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_109 tar inv _ live large below
  · have e : 253234+559872*z=813106+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_352 tar inv _ live large below
  · have e : 253234+559872*z=1372978+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_595 tar inv _ live large below

theorem node81_28 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (66610+186624*z)) (large : base*unit≤fee (66610+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (66610+186624*z)) : Q P (66610+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 66610+186624*z=66610+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_28 tar inv _ live large below
  · have e : 66610+186624*z=253234+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_109 tar inv _ live large below
  · have e : 66610+186624*z=439858+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_190 tar inv _ live large below

theorem node243_55 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (128818+559872*z)) (large : base*unit≤fee (128818+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (128818+559872*z)) : Q P (128818+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 128818+559872*z=128818+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_55 tar inv _ live large below
  · have e : 128818+559872*z=688690+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_298 tar inv _ live large below
  · have e : 128818+559872*z=1248562+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_541 tar inv _ live large below

theorem node729_379 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (875314+1679616*z)) (large : base*unit≤fee (875314+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (875314+1679616*z)) : Q P (875314+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 875314+1679616*z=875314+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_379 tar inv _ live large below
  · have e : 875314+1679616*z=2554930+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1108 tar inv _ live large below
  · have e : 875314+1679616*z=4234546+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1837 tar inv _ live large below

theorem node6561_2809 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6474034+15116544*z)) (large : base*unit≤fee (6474034+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6474034+15116544*z)) : Q P (6474034+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6474034+15116544*z=6474034+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2809 tar inv _ live large below
  · have e : 6474034+15116544*z=21590578+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9370 tar inv _ live large below
  · have e : 6474034+15116544*z=36707122+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15931 tar inv _ live large below

theorem node6561_4996 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11512882+15116544*z)) (large : base*unit≤fee (11512882+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11512882+15116544*z)) : Q P (11512882+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11512882+15116544*z=11512882+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4996 tar inv _ live large below
  · have e : 11512882+15116544*z=26629426+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11557 tar inv _ live large below
  · have e : 11512882+15116544*z=41745970+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18118 tar inv _ live large below

theorem node2187_622 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1435186+5038848*z)) (large : base*unit≤fee (1435186+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1435186+5038848*z)) : Q P (1435186+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1435186+5038848*z=1435186+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_622 tar inv _ live large below
  · have e : 1435186+5038848*z=6474034+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2809 tar inv _ live large below
  · have e : 1435186+5038848*z=11512882+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4996 tar inv _ live large below

theorem node729_622 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1435186+1679616*z)) (large : base*unit≤fee (1435186+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1435186+1679616*z)) : Q P (1435186+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1435186+1679616*z=1435186+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_622 tar inv _ live large below
  · have e : 1435186+1679616*z=3114802+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1351 tar inv _ live large below
  · have e : 1435186+1679616*z=4794418+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2080 tar inv _ live large below

theorem node243_136 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (315442+559872*z)) (large : base*unit≤fee (315442+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (315442+559872*z)) : Q P (315442+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 315442+559872*z=315442+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_136 tar inv _ live large below
  · have e : 315442+559872*z=875314+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_379 tar inv _ live large below
  · have e : 315442+559872*z=1435186+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_622 tar inv _ live large below

theorem node729_460 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1061938+1679616*z)) (large : base*unit≤fee (1061938+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1061938+1679616*z)) : Q P (1061938+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1061938+1679616*z=1061938+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_460 tar inv _ live large below
  · have e : 1061938+1679616*z=2741554+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1189 tar inv _ live large below
  · have e : 1061938+1679616*z=4421170+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1918 tar inv _ live large below

theorem node6561_703 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1621810+15116544*z)) (large : base*unit≤fee (1621810+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1621810+15116544*z)) : Q P (1621810+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1621810+15116544*z=1621810+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_703 tar inv _ live large below
  · have e : 1621810+15116544*z=16738354+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7264 tar inv _ live large below
  · have e : 1621810+15116544*z=31854898+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13825 tar inv _ live large below

theorem node19683_11638 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (26816050+45349632*z)) (large : base*unit≤fee (26816050+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (26816050+45349632*z)) : Q P (26816050+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 26816050+45349632*z=26816050+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_11638 tar inv _ live large below
  · have e : 26816050+45349632*z=72165682+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_31321 tar inv _ live large below
  · have e : 26816050+45349632*z=117515314+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51004 tar inv _ live large below

theorem node19683_18199 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (41932594+45349632*z)) (large : base*unit≤fee (41932594+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (41932594+45349632*z)) : Q P (41932594+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 41932594+45349632*z=41932594+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_18199 tar inv _ live large below
  · have e : 41932594+45349632*z=87282226+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37882 tar inv _ live large below
  · have e : 41932594+45349632*z=132631858+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_57565 tar inv _ live large below

theorem node6561_5077 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11699506+15116544*z)) (large : base*unit≤fee (11699506+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11699506+15116544*z)) : Q P (11699506+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11699506+15116544*z=11699506+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5077 tar inv _ live large below
  · have e : 11699506+15116544*z=26816050+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_11638 tar inv _ live large below
  · have e : 11699506+15116544*z=41932594+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_18199 tar inv _ live large below

theorem node2187_703 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1621810+5038848*z)) (large : base*unit≤fee (1621810+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1621810+5038848*z)) : Q P (1621810+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1621810+5038848*z=1621810+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_703 tar inv _ live large below
  · have e : 1621810+5038848*z=6660658+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2890 tar inv _ live large below
  · have e : 1621810+5038848*z=11699506+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5077 tar inv _ live large below

theorem node6561_6535 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (15058738+15116544*z)) (large : base*unit≤fee (15058738+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15058738+15116544*z)) : Q P (15058738+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15058738+15116544*z=15058738+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6535 tar inv _ live large below
  · have e : 15058738+15116544*z=30175282+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13096 tar inv _ live large below
  · have e : 15058738+15116544*z=45291826+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_19657 tar inv _ live large below

theorem node2187_2161 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4981042+5038848*z)) (large : base*unit≤fee (4981042+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4981042+5038848*z)) : Q P (4981042+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4981042+5038848*z=4981042+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2161 tar inv _ live large below
  · have e : 4981042+5038848*z=10019890+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4348 tar inv _ live large below
  · have e : 4981042+5038848*z=15058738+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6535 tar inv _ live large below

theorem node729_703 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1621810+1679616*z)) (large : base*unit≤fee (1621810+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1621810+1679616*z)) : Q P (1621810+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1621810+1679616*z=1621810+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_703 tar inv _ live large below
  · have e : 1621810+1679616*z=3301426+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1432 tar inv _ live large below
  · have e : 1621810+1679616*z=4981042+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2161 tar inv _ live large below

theorem node243_217 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (502066+559872*z)) (large : base*unit≤fee (502066+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (502066+559872*z)) : Q P (502066+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 502066+559872*z=502066+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_217 tar inv _ live large below
  · have e : 502066+559872*z=1061938+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_460 tar inv _ live large below
  · have e : 502066+559872*z=1621810+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_703 tar inv _ live large below

theorem node81_55 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (128818+186624*z)) (large : base*unit≤fee (128818+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (128818+186624*z)) : Q P (128818+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 128818+186624*z=128818+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_55 tar inv _ live large below
  · have e : 128818+186624*z=315442+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_136 tar inv _ live large below
  · have e : 128818+186624*z=502066+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_217 tar inv _ live large below

theorem node27_1 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4402+62208*z)) (large : base*unit≤fee (4402+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4402+62208*z)) : Q P (4402+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4402+62208*z=4402+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_1 tar inv _ live large below
  · have e : 4402+62208*z=66610+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_28 tar inv _ live large below
  · have e : 4402+62208*z=128818+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_55 tar inv _ live large below

theorem node243_91 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (211762+559872*z)) (large : base*unit≤fee (211762+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (211762+559872*z)) : Q P (211762+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 211762+559872*z=211762+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_91 tar inv _ live large below
  · have e : 211762+559872*z=771634+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_334 tar inv _ live large below
  · have e : 211762+559872*z=1331506+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_577 tar inv _ live large below

theorem node81_10 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (25138+186624*z)) (large : base*unit≤fee (25138+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (25138+186624*z)) : Q P (25138+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 25138+186624*z=25138+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_10 tar inv _ live large below
  · have e : 25138+186624*z=211762+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_91 tar inv _ live large below
  · have e : 25138+186624*z=398386+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_172 tar inv _ live large below

theorem node6561_1117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2575666+15116544*z)) (large : base*unit≤fee (2575666+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2575666+15116544*z)) : Q P (2575666+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2575666+15116544*z=2575666+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1117 tar inv _ live large below
  · have e : 2575666+15116544*z=17692210+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7678 tar inv _ live large below
  · have e : 2575666+15116544*z=32808754+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14239 tar inv _ live large below

theorem node6561_5491 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12653362+15116544*z)) (large : base*unit≤fee (12653362+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12653362+15116544*z)) : Q P (12653362+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12653362+15116544*z=12653362+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5491 tar inv _ live large below
  · have e : 12653362+15116544*z=27769906+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12052 tar inv _ live large below
  · have e : 12653362+15116544*z=42886450+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18613 tar inv _ live large below

theorem node2187_1117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2575666+5038848*z)) (large : base*unit≤fee (2575666+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2575666+5038848*z)) : Q P (2575666+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2575666+5038848*z=2575666+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1117 tar inv _ live large below
  · have e : 2575666+5038848*z=7614514+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3304 tar inv _ live large below
  · have e : 2575666+5038848*z=12653362+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5491 tar inv _ live large below

theorem node729_388 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (896050+1679616*z)) (large : base*unit≤fee (896050+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (896050+1679616*z)) : Q P (896050+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 896050+1679616*z=896050+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_388 tar inv _ live large below
  · have e : 896050+1679616*z=2575666+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1117 tar inv _ live large below
  · have e : 896050+1679616*z=4255282+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1846 tar inv _ live large below

theorem node243_145 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (336178+559872*z)) (large : base*unit≤fee (336178+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (336178+559872*z)) : Q P (336178+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 336178+559872*z=336178+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_145 tar inv _ live large below
  · have e : 336178+559872*z=896050+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_388 tar inv _ live large below
  · have e : 336178+559872*z=1455922+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_631 tar inv _ live large below

theorem node81_64 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (149554+186624*z)) (large : base*unit≤fee (149554+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (149554+186624*z)) : Q P (149554+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 149554+186624*z=149554+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_64 tar inv _ live large below
  · have e : 149554+186624*z=336178+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_145 tar inv _ live large below
  · have e : 149554+186624*z=522802+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_226 tar inv _ live large below

theorem node27_10 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (25138+62208*z)) (large : base*unit≤fee (25138+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (25138+62208*z)) : Q P (25138+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 25138+62208*z=25138+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_10 tar inv _ live large below
  · have e : 25138+62208*z=87346+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_37 tar inv _ live large below
  · have e : 25138+62208*z=149554+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_64 tar inv _ live large below

theorem node9_1 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4402+20736*z)) (large : base*unit≤fee (4402+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4402+20736*z)) : Q P (4402+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4402+20736*z=4402+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_1 tar inv _ live large below
  · have e : 4402+20736*z=25138+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_10 tar inv _ live large below
  · have e : 4402+20736*z=45874+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_19 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
