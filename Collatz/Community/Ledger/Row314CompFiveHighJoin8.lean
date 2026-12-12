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
import Collatz.Community.Ledger.Row314CompFiveHighPage023
import Collatz.Community.Ledger.Row314CompFiveHighPage024
import Collatz.Community.Ledger.Row314CompFiveHighPage025

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node6561_1250 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2882098+15116544*z)) (large : base*unit≤fee (2882098+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2882098+15116544*z)) : Q P (2882098+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2882098+15116544*z=2882098+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1250 tar inv _ live large below
  · have e : 2882098+15116544*z=17998642+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_7811 tar inv _ live large below
  · have e : 2882098+15116544*z=33115186+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14372 tar inv _ live large below

theorem node6561_3437 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7920946+15116544*z)) (large : base*unit≤fee (7920946+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7920946+15116544*z)) : Q P (7920946+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7920946+15116544*z=7920946+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3437 tar inv _ live large below
  · have e : 7920946+15116544*z=23037490+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9998 tar inv _ live large below
  · have e : 7920946+15116544*z=38154034+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16559 tar inv _ live large below

theorem node2187_1250 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2882098+5038848*z)) (large : base*unit≤fee (2882098+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2882098+5038848*z)) : Q P (2882098+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2882098+5038848*z=2882098+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1250 tar inv _ live large below
  · have e : 2882098+5038848*z=7920946+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3437 tar inv _ live large below
  · have e : 2882098+5038848*z=12959794+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5624 tar inv _ live large below

theorem node729_521 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1202482+1679616*z)) (large : base*unit≤fee (1202482+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1202482+1679616*z)) : Q P (1202482+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1202482+1679616*z=1202482+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_521 tar inv _ live large below
  · have e : 1202482+1679616*z=2882098+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1250 tar inv _ live large below
  · have e : 1202482+1679616*z=4561714+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1979 tar inv _ live large below

theorem node243_35 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (82738+559872*z)) (large : base*unit≤fee (82738+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82738+559872*z)) : Q P (82738+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 82738+559872*z=82738+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_35 tar inv _ live large below
  · have e : 82738+559872*z=642610+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_278 tar inv _ live large below
  · have e : 82738+559872*z=1202482+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_521 tar inv _ live large below

theorem node81_35 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (82738+186624*z)) (large : base*unit≤fee (82738+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82738+186624*z)) : Q P (82738+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 82738+186624*z=82738+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_35 tar inv _ live large below
  · have e : 82738+186624*z=269362+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_116 tar inv _ live large below
  · have e : 82738+186624*z=455986+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_197 tar inv _ live large below

theorem node27_8 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (20530+62208*z)) (large : base*unit≤fee (20530+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (20530+62208*z)) : Q P (20530+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 20530+62208*z=20530+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_8 tar inv _ live large below
  · have e : 20530+62208*z=82738+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_35 tar inv _ live large below
  · have e : 20530+62208*z=144946+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_62 tar inv _ live large below

theorem node729_161 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (373042+1679616*z)) (large : base*unit≤fee (373042+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (373042+1679616*z)) : Q P (373042+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 373042+1679616*z=373042+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_161 tar inv _ live large below
  · have e : 373042+1679616*z=2052658+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_890 tar inv _ live large below
  · have e : 373042+1679616*z=3732274+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1619 tar inv _ live large below

theorem node729_404 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (932914+1679616*z)) (large : base*unit≤fee (932914+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (932914+1679616*z)) : Q P (932914+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 932914+1679616*z=932914+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_404 tar inv _ live large below
  · have e : 932914+1679616*z=2612530+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1133 tar inv _ live large below
  · have e : 932914+1679616*z=4292146+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1862 tar inv _ live large below

theorem node243_161 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (373042+559872*z)) (large : base*unit≤fee (373042+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (373042+559872*z)) : Q P (373042+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 373042+559872*z=373042+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_161 tar inv _ live large below
  · have e : 373042+559872*z=932914+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_404 tar inv _ live large below
  · have e : 373042+559872*z=1492786+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_647 tar inv _ live large below

theorem node2187_1214 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2799154+5038848*z)) (large : base*unit≤fee (2799154+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2799154+5038848*z)) : Q P (2799154+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2799154+5038848*z=2799154+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1214 tar inv _ live large below
  · have e : 2799154+5038848*z=7838002+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3401 tar inv _ live large below
  · have e : 2799154+5038848*z=12876850+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5588 tar inv _ live large below

theorem node729_485 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1119538+1679616*z)) (large : base*unit≤fee (1119538+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1119538+1679616*z)) : Q P (1119538+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1119538+1679616*z=1119538+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_485 tar inv _ live large below
  · have e : 1119538+1679616*z=2799154+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1214 tar inv _ live large below
  · have e : 1119538+1679616*z=4478770+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1943 tar inv _ live large below

theorem node6561_1457 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3359026+15116544*z)) (large : base*unit≤fee (3359026+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3359026+15116544*z)) : Q P (3359026+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3359026+15116544*z=3359026+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1457 tar inv _ live large below
  · have e : 3359026+15116544*z=18475570+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8018 tar inv _ live large below
  · have e : 3359026+15116544*z=33592114+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14579 tar inv _ live large below

theorem node19683_10205 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23514418+45349632*z)) (large : base*unit≤fee (23514418+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (23514418+45349632*z)) : Q P (23514418+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23514418+45349632*z=23514418+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_10205 tar inv _ live large below
  · have e : 23514418+45349632*z=68864050+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_29888 tar inv _ live large below
  · have e : 23514418+45349632*z=114213682+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49571 tar inv _ live large below

theorem node19683_16766 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38630962+45349632*z)) (large : base*unit≤fee (38630962+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (38630962+45349632*z)) : Q P (38630962+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38630962+45349632*z=38630962+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_16766 tar inv _ live large below
  · have e : 38630962+45349632*z=83980594+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_36449 tar inv _ live large below
  · have e : 38630962+45349632*z=129330226+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_56132 tar inv _ live large below

theorem node6561_3644 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8397874+15116544*z)) (large : base*unit≤fee (8397874+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8397874+15116544*z)) : Q P (8397874+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8397874+15116544*z=8397874+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3644 tar inv _ live large below
  · have e : 8397874+15116544*z=23514418+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_10205 tar inv _ live large below
  · have e : 8397874+15116544*z=38630962+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_16766 tar inv _ live large below

theorem node19683_5831 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13436722+45349632*z)) (large : base*unit≤fee (13436722+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13436722+45349632*z)) : Q P (13436722+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13436722+45349632*z=13436722+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5831 tar inv _ live large below
  · have e : 13436722+45349632*z=58786354+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25514 tar inv _ live large below
  · have e : 13436722+45349632*z=104135986+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45197 tar inv _ live large below

theorem node19683_12392 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28553266+45349632*z)) (large : base*unit≤fee (28553266+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28553266+45349632*z)) : Q P (28553266+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28553266+45349632*z=28553266+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12392 tar inv _ live large below
  · have e : 28553266+45349632*z=73902898+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_32075 tar inv _ live large below
  · have e : 28553266+45349632*z=119252530+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51758 tar inv _ live large below

theorem node19683_18953 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43669810+45349632*z)) (large : base*unit≤fee (43669810+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43669810+45349632*z)) : Q P (43669810+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43669810+45349632*z=43669810+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_18953 tar inv _ live large below
  · have e : 43669810+45349632*z=89019442+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38636 tar inv _ live large below
  · have e : 43669810+45349632*z=134369074+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58319 tar inv _ live large below

theorem node6561_5831 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13436722+15116544*z)) (large : base*unit≤fee (13436722+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13436722+15116544*z)) : Q P (13436722+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13436722+15116544*z=13436722+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5831 tar inv _ live large below
  · have e : 13436722+15116544*z=28553266+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12392 tar inv _ live large below
  · have e : 13436722+15116544*z=43669810+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_18953 tar inv _ live large below

theorem node2187_1457 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3359026+5038848*z)) (large : base*unit≤fee (3359026+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3359026+5038848*z)) : Q P (3359026+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3359026+5038848*z=3359026+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1457 tar inv _ live large below
  · have e : 3359026+5038848*z=8397874+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3644 tar inv _ live large below
  · have e : 3359026+5038848*z=13436722+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5831 tar inv _ live large below

theorem node6561_6560 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (15116338+15116544*z)) (large : base*unit≤fee (15116338+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15116338+15116544*z)) : Q P (15116338+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15116338+15116544*z=15116338+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6560 tar inv _ live large below
  · have e : 15116338+15116544*z=30232882+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13121 tar inv _ live large below
  · have e : 15116338+15116544*z=45349426+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_19682 tar inv _ live large below

theorem node2187_2186 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5038642+5038848*z)) (large : base*unit≤fee (5038642+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5038642+5038848*z)) : Q P (5038642+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5038642+5038848*z=5038642+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2186 tar inv _ live large below
  · have e : 5038642+5038848*z=10077490+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4373 tar inv _ live large below
  · have e : 5038642+5038848*z=15116338+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6560 tar inv _ live large below

theorem node729_728 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1679410+1679616*z)) (large : base*unit≤fee (1679410+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1679410+1679616*z)) : Q P (1679410+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1679410+1679616*z=1679410+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_728 tar inv _ live large below
  · have e : 1679410+1679616*z=3359026+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1457 tar inv _ live large below
  · have e : 1679410+1679616*z=5038642+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_2186 tar inv _ live large below

theorem node243_242 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (559666+559872*z)) (large : base*unit≤fee (559666+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (559666+559872*z)) : Q P (559666+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 559666+559872*z=559666+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_242 tar inv _ live large below
  · have e : 559666+559872*z=1119538+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_485 tar inv _ live large below
  · have e : 559666+559872*z=1679410+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_728 tar inv _ live large below

theorem node81_80 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (186418+186624*z)) (large : base*unit≤fee (186418+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (186418+186624*z)) : Q P (186418+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 186418+186624*z=186418+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_80 tar inv _ live large below
  · have e : 186418+186624*z=373042+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_161 tar inv _ live large below
  · have e : 186418+186624*z=559666+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_242 tar inv _ live large below

theorem node27_26 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (62002+62208*z)) (large : base*unit≤fee (62002+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (62002+62208*z)) : Q P (62002+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 62002+62208*z=62002+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_26 tar inv _ live large below
  · have e : 62002+62208*z=124210+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray81_53 tar inv _ live large below
  · have e : 62002+62208*z=186418+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_80 tar inv _ live large below

theorem node9_8 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (20530+20736*z)) (large : base*unit≤fee (20530+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (20530+20736*z)) : Q P (20530+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 20530+20736*z=20530+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_8 tar inv _ live large below
  · have e : 20530+20736*z=41266+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_17 tar inv _ live large below
  · have e : 20530+20736*z=62002+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_26 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
