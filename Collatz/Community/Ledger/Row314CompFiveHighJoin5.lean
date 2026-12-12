import Collatz.Community.Ledger.Row314CompFiveHighPage006
import Collatz.Community.Ledger.Row314CompFiveHighPage007
import Collatz.Community.Ledger.Row314CompFiveHighPage008
import Collatz.Community.Ledger.Row314CompFiveHighPage009
import Collatz.Community.Ledger.Row314CompFiveHighPage010
import Collatz.Community.Ledger.Row314CompFiveHighPage012
import Collatz.Community.Ledger.Row314CompFiveHighPage013
import Collatz.Community.Ledger.Row314CompFiveHighPage015
import Collatz.Community.Ledger.Row314CompFiveHighPage016
import Collatz.Community.Ledger.Row314CompFiveHighPage017
import Collatz.Community.Ledger.Row314CompFiveHighPage018
import Collatz.Community.Ledger.Row314CompFiveHighPage019
import Collatz.Community.Ledger.Row314CompFiveHighPage020
import Collatz.Community.Ledger.Row314CompFiveHighPage021
import Collatz.Community.Ledger.Row314CompFiveHighPage022
import Collatz.Community.Ledger.Row314CompFiveHighPage023
import Collatz.Community.Ledger.Row314CompFiveHighPage024
import Collatz.Community.Ledger.Row314CompFiveHighPage025
import Collatz.Community.Ledger.Row314CompFiveHighPage026
import Collatz.Community.Ledger.Row314CompFiveHighPage027

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node243_86 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (200242+559872*z)) (large : base*unit≤fee (200242+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (200242+559872*z)) : Q P (200242+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 200242+559872*z=200242+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_86 tar inv _ live large below
  · have e : 200242+559872*z=760114+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_329 tar inv _ live large below
  · have e : 200242+559872*z=1319986+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_572 tar inv _ live large below

theorem node2187_1868 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4305970+5038848*z)) (large : base*unit≤fee (4305970+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4305970+5038848*z)) : Q P (4305970+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4305970+5038848*z=4305970+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1868 tar inv _ live large below
  · have e : 4305970+5038848*z=9344818+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4055 tar inv _ live large below
  · have e : 4305970+5038848*z=14383666+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6242 tar inv _ live large below

theorem node729_410 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (946738+1679616*z)) (large : base*unit≤fee (946738+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (946738+1679616*z)) : Q P (946738+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946738+1679616*z=946738+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_410 tar inv _ live large below
  · have e : 946738+1679616*z=2626354+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1139 tar inv _ live large below
  · have e : 946738+1679616*z=4305970+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1868 tar inv _ live large below

theorem node243_167 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (386866+559872*z)) (large : base*unit≤fee (386866+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (386866+559872*z)) : Q P (386866+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 386866+559872*z=386866+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_167 tar inv _ live large below
  · have e : 386866+559872*z=946738+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_410 tar inv _ live large below
  · have e : 386866+559872*z=1506610+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_653 tar inv _ live large below

theorem node81_5 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13618+186624*z)) (large : base*unit≤fee (13618+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13618+186624*z)) : Q P (13618+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13618+186624*z=13618+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_5 tar inv _ live large below
  · have e : 13618+186624*z=200242+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_86 tar inv _ live large below
  · have e : 13618+186624*z=386866+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_167 tar inv _ live large below

theorem node81_32 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (75826+186624*z)) (large : base*unit≤fee (75826+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (75826+186624*z)) : Q P (75826+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 75826+186624*z=75826+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_32 tar inv _ live large below
  · have e : 75826+186624*z=262450+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_113 tar inv _ live large below
  · have e : 75826+186624*z=449074+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_194 tar inv _ live large below

theorem node27_5 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13618+62208*z)) (large : base*unit≤fee (13618+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13618+62208*z)) : Q P (13618+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13618+62208*z=13618+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_5 tar inv _ live large below
  · have e : 13618+62208*z=75826+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_32 tar inv _ live large below
  · have e : 13618+62208*z=138034+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_59 tar inv _ live large below

theorem node2187_986 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2273842+5038848*z)) (large : base*unit≤fee (2273842+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2273842+5038848*z)) : Q P (2273842+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2273842+5038848*z=2273842+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_986 tar inv _ live large below
  · have e : 2273842+5038848*z=7312690+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3173 tar inv _ live large below
  · have e : 2273842+5038848*z=12351538+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5360 tar inv _ live large below

theorem node6561_3902 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8992306+15116544*z)) (large : base*unit≤fee (8992306+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8992306+15116544*z)) : Q P (8992306+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8992306+15116544*z=8992306+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3902 tar inv _ live large below
  · have e : 8992306+15116544*z=24108850+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10463 tar inv _ live large below
  · have e : 8992306+15116544*z=39225394+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_17024 tar inv _ live large below

theorem node2187_1715 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3953458+5038848*z)) (large : base*unit≤fee (3953458+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3953458+5038848*z)) : Q P (3953458+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3953458+5038848*z=3953458+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1715 tar inv _ live large below
  · have e : 3953458+5038848*z=8992306+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3902 tar inv _ live large below
  · have e : 3953458+5038848*z=14031154+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6089 tar inv _ live large below

theorem node729_257 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (594226+1679616*z)) (large : base*unit≤fee (594226+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (594226+1679616*z)) : Q P (594226+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 594226+1679616*z=594226+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_257 tar inv _ live large below
  · have e : 594226+1679616*z=2273842+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_986 tar inv _ live large below
  · have e : 594226+1679616*z=3953458+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1715 tar inv _ live large below

theorem node243_14 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (34354+559872*z)) (large : base*unit≤fee (34354+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (34354+559872*z)) : Q P (34354+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 34354+559872*z=34354+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_14 tar inv _ live large below
  · have e : 34354+559872*z=594226+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_257 tar inv _ live large below
  · have e : 34354+559872*z=1154098+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_500 tar inv _ live large below

theorem node19683_3740 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8619058+45349632*z)) (large : base*unit≤fee (8619058+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8619058+45349632*z)) : Q P (8619058+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8619058+45349632*z=8619058+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_3740 tar inv _ live large below
  · have e : 8619058+45349632*z=53968690+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_23423 tar inv _ live large below
  · have e : 8619058+45349632*z=99318322+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_43106 tar inv _ live large below

theorem node19683_16862 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38852146+45349632*z)) (large : base*unit≤fee (38852146+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (38852146+45349632*z)) : Q P (38852146+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38852146+45349632*z=38852146+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_16862 tar inv _ live large below
  · have e : 38852146+45349632*z=84201778+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_36545 tar inv _ live large below
  · have e : 38852146+45349632*z=129551410+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_56228 tar inv _ live large below

theorem node6561_3740 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8619058+15116544*z)) (large : base*unit≤fee (8619058+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8619058+15116544*z)) : Q P (8619058+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8619058+15116544*z=8619058+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_3740 tar inv _ live large below
  · have e : 8619058+15116544*z=23735602+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_10301 tar inv _ live large below
  · have e : 8619058+15116544*z=38852146+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_16862 tar inv _ live large below

theorem node19683_5927 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13657906+45349632*z)) (large : base*unit≤fee (13657906+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13657906+45349632*z)) : Q P (13657906+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13657906+45349632*z=13657906+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5927 tar inv _ live large below
  · have e : 13657906+45349632*z=59007538+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25610 tar inv _ live large below
  · have e : 13657906+45349632*z=104357170+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45293 tar inv _ live large below

theorem node19683_12488 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28774450+45349632*z)) (large : base*unit≤fee (28774450+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28774450+45349632*z)) : Q P (28774450+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28774450+45349632*z=28774450+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12488 tar inv _ live large below
  · have e : 28774450+45349632*z=74124082+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_32171 tar inv _ live large below
  · have e : 28774450+45349632*z=119473714+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51854 tar inv _ live large below

theorem node19683_19049 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43890994+45349632*z)) (large : base*unit≤fee (43890994+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43890994+45349632*z)) : Q P (43890994+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43890994+45349632*z=43890994+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_19049 tar inv _ live large below
  · have e : 43890994+45349632*z=89240626+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38732 tar inv _ live large below
  · have e : 43890994+45349632*z=134590258+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58415 tar inv _ live large below

theorem node6561_5927 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13657906+15116544*z)) (large : base*unit≤fee (13657906+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13657906+15116544*z)) : Q P (13657906+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13657906+15116544*z=13657906+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5927 tar inv _ live large below
  · have e : 13657906+15116544*z=28774450+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12488 tar inv _ live large below
  · have e : 13657906+15116544*z=43890994+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_19049 tar inv _ live large below

theorem node2187_1553 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3580210+5038848*z)) (large : base*unit≤fee (3580210+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3580210+5038848*z)) : Q P (3580210+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3580210+5038848*z=3580210+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1553 tar inv _ live large below
  · have e : 3580210+5038848*z=8619058+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3740 tar inv _ live large below
  · have e : 3580210+5038848*z=13657906+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5927 tar inv _ live large below

theorem node729_95 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (220978+1679616*z)) (large : base*unit≤fee (220978+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (220978+1679616*z)) : Q P (220978+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 220978+1679616*z=220978+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_95 tar inv _ live large below
  · have e : 220978+1679616*z=1900594+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_824 tar inv _ live large below
  · have e : 220978+1679616*z=3580210+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1553 tar inv _ live large below

theorem node243_95 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (220978+559872*z)) (large : base*unit≤fee (220978+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (220978+559872*z)) : Q P (220978+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 220978+559872*z=220978+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_95 tar inv _ live large below
  · have e : 220978+559872*z=780850+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_338 tar inv _ live large below
  · have e : 220978+559872*z=1340722+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_581 tar inv _ live large below

theorem node81_14 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (34354+186624*z)) (large : base*unit≤fee (34354+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (34354+186624*z)) : Q P (34354+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 34354+186624*z=34354+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_14 tar inv _ live large below
  · have e : 34354+186624*z=220978+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_95 tar inv _ live large below
  · have e : 34354+186624*z=407602+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_176 tar inv _ live large below

theorem node243_41 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (96562+559872*z)) (large : base*unit≤fee (96562+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (96562+559872*z)) : Q P (96562+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 96562+559872*z=96562+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_41 tar inv _ live large below
  · have e : 96562+559872*z=656434+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_284 tar inv _ live large below
  · have e : 96562+559872*z=1216306+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_527 tar inv _ live large below

theorem node81_41 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (96562+186624*z)) (large : base*unit≤fee (96562+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (96562+186624*z)) : Q P (96562+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 96562+186624*z=96562+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_41 tar inv _ live large below
  · have e : 96562+186624*z=283186+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_122 tar inv _ live large below
  · have e : 96562+186624*z=469810+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_203 tar inv _ live large below

theorem node81_68 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (158770+186624*z)) (large : base*unit≤fee (158770+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (158770+186624*z)) : Q P (158770+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 158770+186624*z=158770+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_68 tar inv _ live large below
  · have e : 158770+186624*z=345394+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_149 tar inv _ live large below
  · have e : 158770+186624*z=532018+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_230 tar inv _ live large below

theorem node27_14 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (34354+62208*z)) (large : base*unit≤fee (34354+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (34354+62208*z)) : Q P (34354+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 34354+62208*z=34354+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_14 tar inv _ live large below
  · have e : 34354+62208*z=96562+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_41 tar inv _ live large below
  · have e : 34354+62208*z=158770+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_68 tar inv _ live large below

theorem node729_428 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (988210+1679616*z)) (large : base*unit≤fee (988210+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (988210+1679616*z)) : Q P (988210+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 988210+1679616*z=988210+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_428 tar inv _ live large below
  · have e : 988210+1679616*z=2667826+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1157 tar inv _ live large below
  · have e : 988210+1679616*z=4347442+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1886 tar inv _ live large below

theorem node243_185 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (428338+559872*z)) (large : base*unit≤fee (428338+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (428338+559872*z)) : Q P (428338+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 428338+559872*z=428338+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_185 tar inv _ live large below
  · have e : 428338+559872*z=988210+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_428 tar inv _ live large below
  · have e : 428338+559872*z=1548082+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_671 tar inv _ live large below

theorem node81_23 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (55090+186624*z)) (large : base*unit≤fee (55090+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (55090+186624*z)) : Q P (55090+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 55090+186624*z=55090+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_23 tar inv _ live large below
  · have e : 55090+186624*z=241714+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_104 tar inv _ live large below
  · have e : 55090+186624*z=428338+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_185 tar inv _ live large below

theorem node243_158 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (366130+559872*z)) (large : base*unit≤fee (366130+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (366130+559872*z)) : Q P (366130+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 366130+559872*z=366130+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_158 tar inv _ live large below
  · have e : 366130+559872*z=926002+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_401 tar inv _ live large below
  · have e : 366130+559872*z=1485874+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_644 tar inv _ live large below

theorem node6561_239 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (552754+15116544*z)) (large : base*unit≤fee (552754+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (552754+15116544*z)) : Q P (552754+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 552754+15116544*z=552754+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_239 tar inv _ live large below
  · have e : 552754+15116544*z=15669298+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6800 tar inv _ live large below
  · have e : 552754+15116544*z=30785842+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13361 tar inv _ live large below

theorem node6561_2426 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5591602+15116544*z)) (large : base*unit≤fee (5591602+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5591602+15116544*z)) : Q P (5591602+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5591602+15116544*z=5591602+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2426 tar inv _ live large below
  · have e : 5591602+15116544*z=20708146+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8987 tar inv _ live large below
  · have e : 5591602+15116544*z=35824690+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15548 tar inv _ live large below

theorem node2187_239 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (552754+5038848*z)) (large : base*unit≤fee (552754+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (552754+5038848*z)) : Q P (552754+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 552754+5038848*z=552754+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_239 tar inv _ live large below
  · have e : 552754+5038848*z=5591602+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2426 tar inv _ live large below
  · have e : 552754+5038848*z=10630450+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4613 tar inv _ live large below

theorem node19683_6071 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13989682+45349632*z)) (large : base*unit≤fee (13989682+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13989682+45349632*z)) : Q P (13989682+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13989682+45349632*z=13989682+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_6071 tar inv _ live large below
  · have e : 13989682+45349632*z=59339314+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25754 tar inv _ live large below
  · have e : 13989682+45349632*z=104688946+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45437 tar inv _ live large below

theorem node19683_12632 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (29106226+45349632*z)) (large : base*unit≤fee (29106226+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29106226+45349632*z)) : Q P (29106226+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29106226+45349632*z=29106226+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12632 tar inv _ live large below
  · have e : 29106226+45349632*z=74455858+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_32315 tar inv _ live large below
  · have e : 29106226+45349632*z=119805490+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51998 tar inv _ live large below

theorem node19683_19193 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (44222770+45349632*z)) (large : base*unit≤fee (44222770+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (44222770+45349632*z)) : Q P (44222770+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 44222770+45349632*z=44222770+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_19193 tar inv _ live large below
  · have e : 44222770+45349632*z=89572402+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38876 tar inv _ live large below
  · have e : 44222770+45349632*z=134922034+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58559 tar inv _ live large below

theorem node6561_6071 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13989682+15116544*z)) (large : base*unit≤fee (13989682+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13989682+15116544*z)) : Q P (13989682+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13989682+15116544*z=13989682+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_6071 tar inv _ live large below
  · have e : 13989682+15116544*z=29106226+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12632 tar inv _ live large below
  · have e : 13989682+15116544*z=44222770+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_19193 tar inv _ live large below

theorem node2187_1697 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3911986+5038848*z)) (large : base*unit≤fee (3911986+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3911986+5038848*z)) : Q P (3911986+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3911986+5038848*z=3911986+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1697 tar inv _ live large below
  · have e : 3911986+5038848*z=8950834+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3884 tar inv _ live large below
  · have e : 3911986+5038848*z=13989682+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6071 tar inv _ live large below

theorem node729_239 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (552754+1679616*z)) (large : base*unit≤fee (552754+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (552754+1679616*z)) : Q P (552754+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 552754+1679616*z=552754+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_239 tar inv _ live large below
  · have e : 552754+1679616*z=2232370+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_968 tar inv _ live large below
  · have e : 552754+1679616*z=3911986+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1697 tar inv _ live large below

theorem node729_482 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1112626+1679616*z)) (large : base*unit≤fee (1112626+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1112626+1679616*z)) : Q P (1112626+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1112626+1679616*z=1112626+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_482 tar inv _ live large below
  · have e : 1112626+1679616*z=2792242+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1211 tar inv _ live large below
  · have e : 1112626+1679616*z=4471858+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1940 tar inv _ live large below

theorem node243_239 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (552754+559872*z)) (large : base*unit≤fee (552754+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (552754+559872*z)) : Q P (552754+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 552754+559872*z=552754+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_239 tar inv _ live large below
  · have e : 552754+559872*z=1112626+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_482 tar inv _ live large below
  · have e : 552754+559872*z=1672498+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_725 tar inv _ live large below

theorem node81_77 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (179506+186624*z)) (large : base*unit≤fee (179506+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (179506+186624*z)) : Q P (179506+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 179506+186624*z=179506+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_77 tar inv _ live large below
  · have e : 179506+186624*z=366130+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_158 tar inv _ live large below
  · have e : 179506+186624*z=552754+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_239 tar inv _ live large below

theorem node27_23 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (55090+62208*z)) (large : base*unit≤fee (55090+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (55090+62208*z)) : Q P (55090+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 55090+62208*z=55090+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_23 tar inv _ live large below
  · have e : 55090+62208*z=117298+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_50 tar inv _ live large below
  · have e : 55090+62208*z=179506+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_77 tar inv _ live large below

theorem node9_5 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13618+20736*z)) (large : base*unit≤fee (13618+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13618+20736*z)) : Q P (13618+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13618+20736*z=13618+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_5 tar inv _ live large below
  · have e : 13618+20736*z=34354+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_14 tar inv _ live large below
  · have e : 13618+20736*z=55090+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_23 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
