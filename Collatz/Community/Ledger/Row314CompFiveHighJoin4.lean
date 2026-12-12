import Collatz.Community.Ledger.Row314CompFiveHighPage003
import Collatz.Community.Ledger.Row314CompFiveHighPage004
import Collatz.Community.Ledger.Row314CompFiveHighPage007
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage012
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage015
import Collatz.Community.Ledger.Row314CompFiveHighPage016
import Collatz.Community.Ledger.Row314CompFiveHighPage017
import Collatz.Community.Ledger.Row314CompFiveHighPage019
import Collatz.Community.Ledger.Row314CompFiveHighPage022
import Collatz.Community.Ledger.Row314CompFiveHighPage023
import Collatz.Community.Ledger.Row314CompFiveHighPage024
import Collatz.Community.Ledger.Row314CompFiveHighPage025
import Collatz.Community.Ledger.Row314CompFiveHighPage026
import Collatz.Community.Ledger.Row314CompFiveHighPage028

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node729_85 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (197938+1679616*z)) (large : base*unit≤fee (197938+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (197938+1679616*z)) : Q P (197938+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 197938+1679616*z=197938+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_85 tar inv _ live large below
  · have e : 197938+1679616*z=1877554+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_814 tar inv _ live large below
  · have e : 197938+1679616*z=3557170+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1543 tar inv _ live large below

theorem node243_85 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (197938+559872*z)) (large : base*unit≤fee (197938+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (197938+559872*z)) : Q P (197938+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 197938+559872*z=197938+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_85 tar inv _ live large below
  · have e : 197938+559872*z=757810+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_328 tar inv _ live large below
  · have e : 197938+559872*z=1317682+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_571 tar inv _ live large below

theorem node81_4 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11314+186624*z)) (large : base*unit≤fee (11314+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11314+186624*z)) : Q P (11314+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11314+186624*z=11314+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_4 tar inv _ live large below
  · have e : 11314+186624*z=197938+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_85 tar inv _ live large below
  · have e : 11314+186624*z=384562+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_166 tar inv _ live large below

theorem node6561_2785 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6418738+15116544*z)) (large : base*unit≤fee (6418738+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6418738+15116544*z)) : Q P (6418738+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6418738+15116544*z=6418738+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2785 tar inv _ live large below
  · have e : 6418738+15116544*z=21535282+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9346 tar inv _ live large below
  · have e : 6418738+15116544*z=36651826+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15907 tar inv _ live large below

theorem node2187_598 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1379890+5038848*z)) (large : base*unit≤fee (1379890+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1379890+5038848*z)) : Q P (1379890+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1379890+5038848*z=1379890+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_598 tar inv _ live large below
  · have e : 1379890+5038848*z=6418738+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2785 tar inv _ live large below
  · have e : 1379890+5038848*z=11457586+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4972 tar inv _ live large below

theorem node729_598 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1379890+1679616*z)) (large : base*unit≤fee (1379890+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1379890+1679616*z)) : Q P (1379890+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1379890+1679616*z=1379890+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_598 tar inv _ live large below
  · have e : 1379890+1679616*z=3059506+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1327 tar inv _ live large below
  · have e : 1379890+1679616*z=4739122+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2056 tar inv _ live large below

theorem node243_112 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (260146+559872*z)) (large : base*unit≤fee (260146+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (260146+559872*z)) : Q P (260146+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 260146+559872*z=260146+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_112 tar inv _ live large below
  · have e : 260146+559872*z=820018+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_355 tar inv _ live large below
  · have e : 260146+559872*z=1379890+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_598 tar inv _ live large below

theorem node81_31 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (73522+186624*z)) (large : base*unit≤fee (73522+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (73522+186624*z)) : Q P (73522+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 73522+186624*z=73522+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_31 tar inv _ live large below
  · have e : 73522+186624*z=260146+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_112 tar inv _ live large below
  · have e : 73522+186624*z=446770+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_193 tar inv _ live large below

theorem node19683_139 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (322354+45349632*z)) (large : base*unit≤fee (322354+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (322354+45349632*z)) : Q P (322354+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 322354+45349632*z=322354+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_139 tar inv _ live large below
  · have e : 322354+45349632*z=45671986+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_19822 tar inv _ live large below
  · have e : 322354+45349632*z=91021618+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_39505 tar inv _ live large below

theorem node19683_6700 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (15438898+45349632*z)) (large : base*unit≤fee (15438898+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15438898+45349632*z)) : Q P (15438898+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15438898+45349632*z=15438898+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_6700 tar inv _ live large below
  · have e : 15438898+45349632*z=60788530+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_26383 tar inv _ live large below
  · have e : 15438898+45349632*z=106138162+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_46066 tar inv _ live large below

theorem node6561_139 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (322354+15116544*z)) (large : base*unit≤fee (322354+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (322354+15116544*z)) : Q P (322354+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 322354+15116544*z=322354+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_139 tar inv _ live large below
  · have e : 322354+15116544*z=15438898+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_6700 tar inv _ live large below
  · have e : 322354+15116544*z=30555442+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13261 tar inv _ live large below

theorem node6561_4513 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10400050+15116544*z)) (large : base*unit≤fee (10400050+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10400050+15116544*z)) : Q P (10400050+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10400050+15116544*z=10400050+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4513 tar inv _ live large below
  · have e : 10400050+15116544*z=25516594+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11074 tar inv _ live large below
  · have e : 10400050+15116544*z=40633138+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17635 tar inv _ live large below

theorem node2187_139 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (322354+5038848*z)) (large : base*unit≤fee (322354+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (322354+5038848*z)) : Q P (322354+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 322354+5038848*z=322354+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_139 tar inv _ live large below
  · have e : 322354+5038848*z=5361202+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2326 tar inv _ live large below
  · have e : 322354+5038848*z=10400050+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4513 tar inv _ live large below

theorem node729_139 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (322354+1679616*z)) (large : base*unit≤fee (322354+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (322354+1679616*z)) : Q P (322354+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 322354+1679616*z=322354+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_139 tar inv _ live large below
  · have e : 322354+1679616*z=2001970+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_868 tar inv _ live large below
  · have e : 322354+1679616*z=3681586+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1597 tar inv _ live large below

theorem node243_139 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (322354+559872*z)) (large : base*unit≤fee (322354+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (322354+559872*z)) : Q P (322354+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 322354+559872*z=322354+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_139 tar inv _ live large below
  · have e : 322354+559872*z=882226+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_382 tar inv _ live large below
  · have e : 322354+559872*z=1442098+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_625 tar inv _ live large below

theorem node729_463 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1068850+1679616*z)) (large : base*unit≤fee (1068850+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1068850+1679616*z)) : Q P (1068850+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1068850+1679616*z=1068850+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_463 tar inv _ live large below
  · have e : 1068850+1679616*z=2748466+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1192 tar inv _ live large below
  · have e : 1068850+1679616*z=4428082+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1921 tar inv _ live large below

theorem node243_220 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (508978+559872*z)) (large : base*unit≤fee (508978+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (508978+559872*z)) : Q P (508978+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 508978+559872*z=508978+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_220 tar inv _ live large below
  · have e : 508978+559872*z=1068850+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_463 tar inv _ live large below
  · have e : 508978+559872*z=1628722+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_706 tar inv _ live large below

theorem node81_58 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (135730+186624*z)) (large : base*unit≤fee (135730+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (135730+186624*z)) : Q P (135730+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 135730+186624*z=135730+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_58 tar inv _ live large below
  · have e : 135730+186624*z=322354+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_139 tar inv _ live large below
  · have e : 135730+186624*z=508978+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_220 tar inv _ live large below

theorem node27_4 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11314+62208*z)) (large : base*unit≤fee (11314+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11314+62208*z)) : Q P (11314+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11314+62208*z=11314+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_4 tar inv _ live large below
  · have e : 11314+62208*z=73522+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_31 tar inv _ live large below
  · have e : 11314+62208*z=135730+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_58 tar inv _ live large below

theorem node729_256 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (591922+1679616*z)) (large : base*unit≤fee (591922+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (591922+1679616*z)) : Q P (591922+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 591922+1679616*z=591922+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_256 tar inv _ live large below
  · have e : 591922+1679616*z=2271538+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_985 tar inv _ live large below
  · have e : 591922+1679616*z=3951154+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1714 tar inv _ live large below

theorem node243_13 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (32050+559872*z)) (large : base*unit≤fee (32050+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (32050+559872*z)) : Q P (32050+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32050+559872*z=32050+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_13 tar inv _ live large below
  · have e : 32050+559872*z=591922+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_256 tar inv _ live large below
  · have e : 32050+559872*z=1151794+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_499 tar inv _ live large below

theorem node81_13 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (32050+186624*z)) (large : base*unit≤fee (32050+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (32050+186624*z)) : Q P (32050+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32050+186624*z=32050+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_13 tar inv _ live large below
  · have e : 32050+186624*z=218674+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_94 tar inv _ live large below
  · have e : 32050+186624*z=405298+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_175 tar inv _ live large below

theorem node2187_1282 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2955826+5038848*z)) (large : base*unit≤fee (2955826+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2955826+5038848*z)) : Q P (2955826+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2955826+5038848*z=2955826+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1282 tar inv _ live large below
  · have e : 2955826+5038848*z=7994674+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3469 tar inv _ live large below
  · have e : 2955826+5038848*z=13033522+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5656 tar inv _ live large below

theorem node6561_2011 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4635442+15116544*z)) (large : base*unit≤fee (4635442+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4635442+15116544*z)) : Q P (4635442+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4635442+15116544*z=4635442+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2011 tar inv _ live large below
  · have e : 4635442+15116544*z=19751986+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8572 tar inv _ live large below
  · have e : 4635442+15116544*z=34868530+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15133 tar inv _ live large below

theorem node19683_17320 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (39907378+45349632*z)) (large : base*unit≤fee (39907378+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (39907378+45349632*z)) : Q P (39907378+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 39907378+45349632*z=39907378+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_17320 tar inv _ live large below
  · have e : 39907378+45349632*z=85257010+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37003 tar inv _ live large below
  · have e : 39907378+45349632*z=130606642+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_56686 tar inv _ live large below

theorem node6561_4198 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9674290+15116544*z)) (large : base*unit≤fee (9674290+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9674290+15116544*z)) : Q P (9674290+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9674290+15116544*z=9674290+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4198 tar inv _ live large below
  · have e : 9674290+15116544*z=24790834+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10759 tar inv _ live large below
  · have e : 9674290+15116544*z=39907378+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_17320 tar inv _ live large below

theorem node19683_19507 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (44946226+45349632*z)) (large : base*unit≤fee (44946226+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (44946226+45349632*z)) : Q P (44946226+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 44946226+45349632*z=44946226+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_19507 tar inv _ live large below
  · have e : 44946226+45349632*z=90295858+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_39190 tar inv _ live large below
  · have e : 44946226+45349632*z=135645490+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58873 tar inv _ live large below

theorem node6561_6385 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (14713138+15116544*z)) (large : base*unit≤fee (14713138+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14713138+15116544*z)) : Q P (14713138+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14713138+15116544*z=14713138+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6385 tar inv _ live large below
  · have e : 14713138+15116544*z=29829682+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12946 tar inv _ live large below
  · have e : 14713138+15116544*z=44946226+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_19507 tar inv _ live large below

theorem node2187_2011 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4635442+5038848*z)) (large : base*unit≤fee (4635442+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4635442+5038848*z)) : Q P (4635442+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4635442+5038848*z=4635442+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2011 tar inv _ live large below
  · have e : 4635442+5038848*z=9674290+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4198 tar inv _ live large below
  · have e : 4635442+5038848*z=14713138+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6385 tar inv _ live large below

theorem node729_553 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1276210+1679616*z)) (large : base*unit≤fee (1276210+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1276210+1679616*z)) : Q P (1276210+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1276210+1679616*z=1276210+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_553 tar inv _ live large below
  · have e : 1276210+1679616*z=2955826+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1282 tar inv _ live large below
  · have e : 1276210+1679616*z=4635442+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2011 tar inv _ live large below

theorem node243_67 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (156466+559872*z)) (large : base*unit≤fee (156466+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (156466+559872*z)) : Q P (156466+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 156466+559872*z=156466+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_67 tar inv _ live large below
  · have e : 156466+559872*z=716338+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_310 tar inv _ live large below
  · have e : 156466+559872*z=1276210+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_553 tar inv _ live large below

theorem node81_67 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (156466+186624*z)) (large : base*unit≤fee (156466+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (156466+186624*z)) : Q P (156466+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 156466+186624*z=156466+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_67 tar inv _ live large below
  · have e : 156466+186624*z=343090+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_148 tar inv _ live large below
  · have e : 156466+186624*z=529714+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_229 tar inv _ live large below

theorem node27_13 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (32050+62208*z)) (large : base*unit≤fee (32050+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (32050+62208*z)) : Q P (32050+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32050+62208*z=32050+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_13 tar inv _ live large below
  · have e : 32050+62208*z=94258+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_40 tar inv _ live large below
  · have e : 32050+62208*z=156466+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_67 tar inv _ live large below

theorem node19683_14710 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (33893938+45349632*z)) (large : base*unit≤fee (33893938+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (33893938+45349632*z)) : Q P (33893938+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33893938+45349632*z=33893938+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_14710 tar inv _ live large below
  · have e : 33893938+45349632*z=79243570+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_34393 tar inv _ live large below
  · have e : 33893938+45349632*z=124593202+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_54076 tar inv _ live large below

theorem node6561_1588 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3660850+15116544*z)) (large : base*unit≤fee (3660850+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3660850+15116544*z)) : Q P (3660850+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3660850+15116544*z=3660850+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1588 tar inv _ live large below
  · have e : 3660850+15116544*z=18777394+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8149 tar inv _ live large below
  · have e : 3660850+15116544*z=33893938+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_14710 tar inv _ live large below

theorem node2187_1588 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3660850+5038848*z)) (large : base*unit≤fee (3660850+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3660850+5038848*z)) : Q P (3660850+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3660850+5038848*z=3660850+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1588 tar inv _ live large below
  · have e : 3660850+5038848*z=8699698+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3775 tar inv _ live large below
  · have e : 3660850+5038848*z=13738546+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5962 tar inv _ live large below

theorem node729_130 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (301618+1679616*z)) (large : base*unit≤fee (301618+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (301618+1679616*z)) : Q P (301618+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 301618+1679616*z=301618+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_130 tar inv _ live large below
  · have e : 301618+1679616*z=1981234+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_859 tar inv _ live large below
  · have e : 301618+1679616*z=3660850+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1588 tar inv _ live large below

theorem node19683_6934 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (15978034+45349632*z)) (large : base*unit≤fee (15978034+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15978034+45349632*z)) : Q P (15978034+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15978034+45349632*z=15978034+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_6934 tar inv _ live large below
  · have e : 15978034+45349632*z=61327666+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_26617 tar inv _ live large below
  · have e : 15978034+45349632*z=106677298+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_46300 tar inv _ live large below

theorem node19683_13495 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (31094578+45349632*z)) (large : base*unit≤fee (31094578+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (31094578+45349632*z)) : Q P (31094578+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 31094578+45349632*z=31094578+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_13495 tar inv _ live large below
  · have e : 31094578+45349632*z=76444210+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_33178 tar inv _ live large below
  · have e : 31094578+45349632*z=121793842+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_52861 tar inv _ live large below

theorem node6561_373 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (861490+15116544*z)) (large : base*unit≤fee (861490+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (861490+15116544*z)) : Q P (861490+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 861490+15116544*z=861490+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_373 tar inv _ live large below
  · have e : 861490+15116544*z=15978034+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_6934 tar inv _ live large below
  · have e : 861490+15116544*z=31094578+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_13495 tar inv _ live large below

theorem node19683_17869 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (41172274+45349632*z)) (large : base*unit≤fee (41172274+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (41172274+45349632*z)) : Q P (41172274+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 41172274+45349632*z=41172274+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_17869 tar inv _ live large below
  · have e : 41172274+45349632*z=86521906+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_37552 tar inv _ live large below
  · have e : 41172274+45349632*z=131871538+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_57235 tar inv _ live large below

theorem node6561_4747 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10939186+15116544*z)) (large : base*unit≤fee (10939186+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (10939186+15116544*z)) : Q P (10939186+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10939186+15116544*z=10939186+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4747 tar inv _ live large below
  · have e : 10939186+15116544*z=26055730+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_11308 tar inv _ live large below
  · have e : 10939186+15116544*z=41172274+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_17869 tar inv _ live large below

theorem node2187_373 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (861490+5038848*z)) (large : base*unit≤fee (861490+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (861490+5038848*z)) : Q P (861490+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 861490+5038848*z=861490+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_373 tar inv _ live large below
  · have e : 861490+5038848*z=5900338+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2560 tar inv _ live large below
  · have e : 861490+5038848*z=10939186+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4747 tar inv _ live large below

theorem node6561_4018 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9259570+15116544*z)) (large : base*unit≤fee (9259570+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9259570+15116544*z)) : Q P (9259570+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9259570+15116544*z=9259570+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4018 tar inv _ live large below
  · have e : 9259570+15116544*z=24376114+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10579 tar inv _ live large below
  · have e : 9259570+15116544*z=39492658+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17140 tar inv _ live large below

theorem node2187_1831 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4220722+5038848*z)) (large : base*unit≤fee (4220722+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4220722+5038848*z)) : Q P (4220722+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4220722+5038848*z=4220722+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1831 tar inv _ live large below
  · have e : 4220722+5038848*z=9259570+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4018 tar inv _ live large below
  · have e : 4220722+5038848*z=14298418+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6205 tar inv _ live large below

theorem node729_373 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (861490+1679616*z)) (large : base*unit≤fee (861490+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (861490+1679616*z)) : Q P (861490+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 861490+1679616*z=861490+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_373 tar inv _ live large below
  · have e : 861490+1679616*z=2541106+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1102 tar inv _ live large below
  · have e : 861490+1679616*z=4220722+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1831 tar inv _ live large below

theorem node243_130 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (301618+559872*z)) (large : base*unit≤fee (301618+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (301618+559872*z)) : Q P (301618+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 301618+559872*z=301618+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_130 tar inv _ live large below
  · have e : 301618+559872*z=861490+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_373 tar inv _ live large below
  · have e : 301618+559872*z=1421362+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_616 tar inv _ live large below

theorem node81_49 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (114994+186624*z)) (large : base*unit≤fee (114994+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (114994+186624*z)) : Q P (114994+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 114994+186624*z=114994+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_49 tar inv _ live large below
  · have e : 114994+186624*z=301618+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_130 tar inv _ live large below
  · have e : 114994+186624*z=488242+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_211 tar inv _ live large below

theorem node27_22 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (52786+62208*z)) (large : base*unit≤fee (52786+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (52786+62208*z)) : Q P (52786+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 52786+62208*z=52786+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_22 tar inv _ live large below
  · have e : 52786+62208*z=114994+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_49 tar inv _ live large below
  · have e : 52786+62208*z=177202+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_76 tar inv _ live large below

theorem node9_4 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11314+20736*z)) (large : base*unit≤fee (11314+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (11314+20736*z)) : Q P (11314+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11314+20736*z=11314+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_4 tar inv _ live large below
  · have e : 11314+20736*z=32050+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_13 tar inv _ live large below
  · have e : 11314+20736*z=52786+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_22 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
