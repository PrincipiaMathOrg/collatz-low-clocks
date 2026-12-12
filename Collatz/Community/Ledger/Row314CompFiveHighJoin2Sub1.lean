import Collatz.Community.Ledger.Row314CompFiveHighPage005
import Collatz.Community.Ledger.Row314CompFiveHighPage006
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
import Collatz.Community.Ledger.Row314CompFiveHighPage025

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node243_92 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (214066+559872*z)) (large : base*unit≤fee (214066+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (214066+559872*z)) : Q P (214066+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 214066+559872*z=214066+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_92 tar inv _ live large below
  · have e : 214066+559872*z=773938+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_335 tar inv _ live large below
  · have e : 214066+559872*z=1333810+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_578 tar inv _ live large below

theorem node2187_173 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (400690+5038848*z)) (large : base*unit≤fee (400690+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (400690+5038848*z)) : Q P (400690+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 400690+5038848*z=400690+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_173 tar inv _ live large below
  · have e : 400690+5038848*z=5439538+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2360 tar inv _ live large below
  · have e : 400690+5038848*z=10478386+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4547 tar inv _ live large below

theorem node729_173 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (400690+1679616*z)) (large : base*unit≤fee (400690+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (400690+1679616*z)) : Q P (400690+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 400690+1679616*z=400690+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_173 tar inv _ live large below
  · have e : 400690+1679616*z=2080306+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_902 tar inv _ live large below
  · have e : 400690+1679616*z=3759922+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1631 tar inv _ live large below

theorem node19683_6977 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (16077106+45349632*z)) (large : base*unit≤fee (16077106+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (16077106+45349632*z)) : Q P (16077106+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 16077106+45349632*z=16077106+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_6977 tar inv _ live large below
  · have e : 16077106+45349632*z=61426738+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_26660 tar inv _ live large below
  · have e : 16077106+45349632*z=106776370+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_46343 tar inv _ live large below

theorem node19683_13538 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (31193650+45349632*z)) (large : base*unit≤fee (31193650+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (31193650+45349632*z)) : Q P (31193650+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 31193650+45349632*z=31193650+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_13538 tar inv _ live large below
  · have e : 31193650+45349632*z=76543282+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_33221 tar inv _ live large below
  · have e : 31193650+45349632*z=121892914+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_52904 tar inv _ live large below

theorem node6561_416 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (960562+15116544*z)) (large : base*unit≤fee (960562+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (960562+15116544*z)) : Q P (960562+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 960562+15116544*z=960562+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_416 tar inv _ live large below
  · have e : 960562+15116544*z=16077106+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_6977 tar inv _ live large below
  · have e : 960562+15116544*z=31193650+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_13538 tar inv _ live large below

theorem node2187_416 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (960562+5038848*z)) (large : base*unit≤fee (960562+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (960562+5038848*z)) : Q P (960562+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 960562+5038848*z=960562+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_416 tar inv _ live large below
  · have e : 960562+5038848*z=5999410+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2603 tar inv _ live large below
  · have e : 960562+5038848*z=11038258+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4790 tar inv _ live large below

theorem node19683_10622 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (24475186+45349632*z)) (large : base*unit≤fee (24475186+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (24475186+45349632*z)) : Q P (24475186+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 24475186+45349632*z=24475186+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_10622 tar inv _ live large below
  · have e : 24475186+45349632*z=69824818+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_30305 tar inv _ live large below
  · have e : 24475186+45349632*z=115174450+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49988 tar inv _ live large below

theorem node6561_4061 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9358642+15116544*z)) (large : base*unit≤fee (9358642+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (9358642+15116544*z)) : Q P (9358642+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9358642+15116544*z=9358642+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_4061 tar inv _ live large below
  · have e : 9358642+15116544*z=24475186+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_10622 tar inv _ live large below
  · have e : 9358642+15116544*z=39591730+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17183 tar inv _ live large below

theorem node2187_1874 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4319794+5038848*z)) (large : base*unit≤fee (4319794+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4319794+5038848*z)) : Q P (4319794+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4319794+5038848*z=4319794+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1874 tar inv _ live large below
  · have e : 4319794+5038848*z=9358642+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_4061 tar inv _ live large below
  · have e : 4319794+5038848*z=14397490+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6248 tar inv _ live large below

theorem node729_416 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (960562+1679616*z)) (large : base*unit≤fee (960562+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (960562+1679616*z)) : Q P (960562+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 960562+1679616*z=960562+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_416 tar inv _ live large below
  · have e : 960562+1679616*z=2640178+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1145 tar inv _ live large below
  · have e : 960562+1679616*z=4319794+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1874 tar inv _ live large below

theorem node6561_659 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1520434+15116544*z)) (large : base*unit≤fee (1520434+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1520434+15116544*z)) : Q P (1520434+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1520434+15116544*z=1520434+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_659 tar inv _ live large below
  · have e : 1520434+15116544*z=16636978+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7220 tar inv _ live large below
  · have e : 1520434+15116544*z=31753522+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13781 tar inv _ live large below

theorem node6561_2846 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6559282+15116544*z)) (large : base*unit≤fee (6559282+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6559282+15116544*z)) : Q P (6559282+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6559282+15116544*z=6559282+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2846 tar inv _ live large below
  · have e : 6559282+15116544*z=21675826+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9407 tar inv _ live large below
  · have e : 6559282+15116544*z=36792370+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15968 tar inv _ live large below

theorem node2187_659 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1520434+5038848*z)) (large : base*unit≤fee (1520434+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1520434+5038848*z)) : Q P (1520434+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1520434+5038848*z=1520434+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_659 tar inv _ live large below
  · have e : 1520434+5038848*z=6559282+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2846 tar inv _ live large below
  · have e : 1520434+5038848*z=11598130+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5033 tar inv _ live large below

theorem node19683_18884 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43510834+45349632*z)) (large : base*unit≤fee (43510834+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43510834+45349632*z)) : Q P (43510834+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43510834+45349632*z=43510834+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_18884 tar inv _ live large below
  · have e : 43510834+45349632*z=88860466+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38567 tar inv _ live large below
  · have e : 43510834+45349632*z=134210098+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58250 tar inv _ live large below

theorem node6561_5762 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13277746+15116544*z)) (large : base*unit≤fee (13277746+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13277746+15116544*z)) : Q P (13277746+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13277746+15116544*z=13277746+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5762 tar inv _ live large below
  · have e : 13277746+15116544*z=28394290+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12323 tar inv _ live large below
  · have e : 13277746+15116544*z=43510834+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_18884 tar inv _ live large below

theorem node2187_1388 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3200050+5038848*z)) (large : base*unit≤fee (3200050+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3200050+5038848*z)) : Q P (3200050+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3200050+5038848*z=3200050+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1388 tar inv _ live large below
  · have e : 3200050+5038848*z=8238898+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3575 tar inv _ live large below
  · have e : 3200050+5038848*z=13277746+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5762 tar inv _ live large below

theorem node729_659 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1520434+1679616*z)) (large : base*unit≤fee (1520434+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1520434+1679616*z)) : Q P (1520434+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1520434+1679616*z=1520434+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_659 tar inv _ live large below
  · have e : 1520434+1679616*z=3200050+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1388 tar inv _ live large below
  · have e : 1520434+1679616*z=4879666+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2117 tar inv _ live large below

theorem node243_173 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (400690+559872*z)) (large : base*unit≤fee (400690+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (400690+559872*z)) : Q P (400690+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 400690+559872*z=400690+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_173 tar inv _ live large below
  · have e : 400690+559872*z=960562+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_416 tar inv _ live large below
  · have e : 400690+559872*z=1520434+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_659 tar inv _ live large below

theorem node81_11 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (27442+186624*z)) (large : base*unit≤fee (27442+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (27442+186624*z)) : Q P (27442+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 27442+186624*z=27442+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_11 tar inv _ live large below
  · have e : 27442+186624*z=214066+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_92 tar inv _ live large below
  · have e : 27442+186624*z=400690+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_173 tar inv _ live large below

theorem node81_38 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (89650+186624*z)) (large : base*unit≤fee (89650+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (89650+186624*z)) : Q P (89650+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 89650+186624*z=89650+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_38 tar inv _ live large below
  · have e : 89650+186624*z=276274+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_119 tar inv _ live large below
  · have e : 89650+186624*z=462898+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_200 tar inv _ live large below

theorem node19683_7274 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (16761394+45349632*z)) (large : base*unit≤fee (16761394+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (16761394+45349632*z)) : Q P (16761394+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 16761394+45349632*z=16761394+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_7274 tar inv _ live large below
  · have e : 16761394+45349632*z=62111026+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_26957 tar inv _ live large below
  · have e : 16761394+45349632*z=107460658+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_46640 tar inv _ live large below

theorem node6561_713 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1644850+15116544*z)) (large : base*unit≤fee (1644850+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1644850+15116544*z)) : Q P (1644850+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1644850+15116544*z=1644850+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_713 tar inv _ live large below
  · have e : 1644850+15116544*z=16761394+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_7274 tar inv _ live large below
  · have e : 1644850+15116544*z=31877938+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13835 tar inv _ live large below

theorem node2187_713 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1644850+5038848*z)) (large : base*unit≤fee (1644850+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1644850+5038848*z)) : Q P (1644850+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1644850+5038848*z=1644850+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_713 tar inv _ live large below
  · have e : 1644850+5038848*z=6683698+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2900 tar inv _ live large below
  · have e : 1644850+5038848*z=11722546+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5087 tar inv _ live large below

theorem node19683_10190 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23479858+45349632*z)) (large : base*unit≤fee (23479858+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (23479858+45349632*z)) : Q P (23479858+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23479858+45349632*z=23479858+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_10190 tar inv _ live large below
  · have e : 23479858+45349632*z=68829490+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29873 tar inv _ live large below
  · have e : 23479858+45349632*z=114179122+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49556 tar inv _ live large below

theorem node6561_3629 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8363314+15116544*z)) (large : base*unit≤fee (8363314+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8363314+15116544*z)) : Q P (8363314+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8363314+15116544*z=8363314+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3629 tar inv _ live large below
  · have e : 8363314+15116544*z=23479858+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_10190 tar inv _ live large below
  · have e : 8363314+15116544*z=38596402+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16751 tar inv _ live large below

theorem node19683_5816 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13402162+45349632*z)) (large : base*unit≤fee (13402162+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13402162+45349632*z)) : Q P (13402162+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13402162+45349632*z=13402162+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5816 tar inv _ live large below
  · have e : 13402162+45349632*z=58751794+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25499 tar inv _ live large below
  · have e : 13402162+45349632*z=104101426+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45182 tar inv _ live large below

theorem node19683_12377 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28518706+45349632*z)) (large : base*unit≤fee (28518706+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28518706+45349632*z)) : Q P (28518706+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28518706+45349632*z=28518706+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12377 tar inv _ live large below
  · have e : 28518706+45349632*z=73868338+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_32060 tar inv _ live large below
  · have e : 28518706+45349632*z=119217970+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51743 tar inv _ live large below

theorem node19683_18938 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43635250+45349632*z)) (large : base*unit≤fee (43635250+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43635250+45349632*z)) : Q P (43635250+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43635250+45349632*z=43635250+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_18938 tar inv _ live large below
  · have e : 43635250+45349632*z=88984882+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38621 tar inv _ live large below
  · have e : 43635250+45349632*z=134334514+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58304 tar inv _ live large below

theorem node6561_5816 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13402162+15116544*z)) (large : base*unit≤fee (13402162+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13402162+15116544*z)) : Q P (13402162+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13402162+15116544*z=13402162+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5816 tar inv _ live large below
  · have e : 13402162+15116544*z=28518706+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12377 tar inv _ live large below
  · have e : 13402162+15116544*z=43635250+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_18938 tar inv _ live large below

theorem node2187_1442 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3324466+5038848*z)) (large : base*unit≤fee (3324466+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3324466+5038848*z)) : Q P (3324466+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3324466+5038848*z=3324466+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1442 tar inv _ live large below
  · have e : 3324466+5038848*z=8363314+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3629 tar inv _ live large below
  · have e : 3324466+5038848*z=13402162+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5816 tar inv _ live large below

theorem node2187_2171 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5004082+5038848*z)) (large : base*unit≤fee (5004082+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5004082+5038848*z)) : Q P (5004082+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5004082+5038848*z=5004082+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2171 tar inv _ live large below
  · have e : 5004082+5038848*z=10042930+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4358 tar inv _ live large below
  · have e : 5004082+5038848*z=15081778+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6545 tar inv _ live large below

theorem node729_713 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1644850+1679616*z)) (large : base*unit≤fee (1644850+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1644850+1679616*z)) : Q P (1644850+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1644850+1679616*z=1644850+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_713 tar inv _ live large below
  · have e : 1644850+1679616*z=3324466+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1442 tar inv _ live large below
  · have e : 1644850+1679616*z=5004082+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2171 tar inv _ live large below

theorem node243_227 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (525106+559872*z)) (large : base*unit≤fee (525106+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (525106+559872*z)) : Q P (525106+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 525106+559872*z=525106+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_227 tar inv _ live large below
  · have e : 525106+559872*z=1084978+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_470 tar inv _ live large below
  · have e : 525106+559872*z=1644850+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_713 tar inv _ live large below

theorem node81_65 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (151858+186624*z)) (large : base*unit≤fee (151858+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (151858+186624*z)) : Q P (151858+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 151858+186624*z=151858+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_65 tar inv _ live large below
  · have e : 151858+186624*z=338482+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_146 tar inv _ live large below
  · have e : 151858+186624*z=525106+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_227 tar inv _ live large below

theorem node27_11 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (27442+62208*z)) (large : base*unit≤fee (27442+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (27442+62208*z)) : Q P (27442+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 27442+62208*z=27442+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_11 tar inv _ live large below
  · have e : 27442+62208*z=89650+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_38 tar inv _ live large below
  · have e : 27442+62208*z=151858+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_65 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
