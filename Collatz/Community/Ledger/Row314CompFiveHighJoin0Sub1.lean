import Collatz.Community.Ledger.Row314CompFiveHighPage000
import Collatz.Community.Ledger.Row314CompFiveHighPage001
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

theorem node243_90 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (209458+559872*z)) (large : base*unit≤fee (209458+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (209458+559872*z)) : Q P (209458+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 209458+559872*z=209458+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_90 tar inv _ live large below
  · have e : 209458+559872*z=769330+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_333 tar inv _ live large below
  · have e : 209458+559872*z=1329202+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_576 tar inv _ live large below

theorem node729_171 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (396082+1679616*z)) (large : base*unit≤fee (396082+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (396082+1679616*z)) : Q P (396082+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 396082+1679616*z=396082+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_171 tar inv _ live large below
  · have e : 396082+1679616*z=2075698+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_900 tar inv _ live large below
  · have e : 396082+1679616*z=3755314+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1629 tar inv _ live large below

theorem node6561_3330 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7674418+15116544*z)) (large : base*unit≤fee (7674418+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7674418+15116544*z)) : Q P (7674418+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7674418+15116544*z=7674418+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3330 tar inv _ live large below
  · have e : 7674418+15116544*z=22790962+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9891 tar inv _ live large below
  · have e : 7674418+15116544*z=37907506+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16452 tar inv _ live large below

theorem node6561_5517 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12713266+15116544*z)) (large : base*unit≤fee (12713266+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12713266+15116544*z)) : Q P (12713266+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12713266+15116544*z=12713266+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_5517 tar inv _ live large below
  · have e : 12713266+15116544*z=27829810+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12078 tar inv _ live large below
  · have e : 12713266+15116544*z=42946354+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_18639 tar inv _ live large below

theorem node2187_1143 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2635570+5038848*z)) (large : base*unit≤fee (2635570+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2635570+5038848*z)) : Q P (2635570+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2635570+5038848*z=2635570+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1143 tar inv _ live large below
  · have e : 2635570+5038848*z=7674418+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3330 tar inv _ live large below
  · have e : 2635570+5038848*z=12713266+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5517 tar inv _ live large below

theorem node729_414 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (955954+1679616*z)) (large : base*unit≤fee (955954+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (955954+1679616*z)) : Q P (955954+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 955954+1679616*z=955954+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_414 tar inv _ live large below
  · have e : 955954+1679616*z=2635570+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1143 tar inv _ live large below
  · have e : 955954+1679616*z=4315186+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1872 tar inv _ live large below

theorem node243_171 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (396082+559872*z)) (large : base*unit≤fee (396082+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (396082+559872*z)) : Q P (396082+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 396082+559872*z=396082+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_171 tar inv _ live large below
  · have e : 396082+559872*z=955954+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_414 tar inv _ live large below
  · have e : 396082+559872*z=1515826+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_657 tar inv _ live large below

theorem node81_9 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22834+186624*z)) (large : base*unit≤fee (22834+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22834+186624*z)) : Q P (22834+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22834+186624*z=22834+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_9 tar inv _ live large below
  · have e : 22834+186624*z=209458+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_90 tar inv _ live large below
  · have e : 22834+186624*z=396082+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_171 tar inv _ live large below

theorem node19683_3195 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7363378+45349632*z)) (large : base*unit≤fee (7363378+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7363378+45349632*z)) : Q P (7363378+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7363378+45349632*z=7363378+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_3195 tar inv _ live large below
  · have e : 7363378+45349632*z=52713010+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_22878 tar inv _ live large below
  · have e : 7363378+45349632*z=98062642+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_42561 tar inv _ live large below

theorem node19683_16317 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37596466+45349632*z)) (large : base*unit≤fee (37596466+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (37596466+45349632*z)) : Q P (37596466+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37596466+45349632*z=37596466+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_16317 tar inv _ live large below
  · have e : 37596466+45349632*z=82946098+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_36000 tar inv _ live large below
  · have e : 37596466+45349632*z=128295730+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_55683 tar inv _ live large below

theorem node6561_3195 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7363378+15116544*z)) (large : base*unit≤fee (7363378+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7363378+15116544*z)) : Q P (7363378+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7363378+15116544*z=7363378+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_3195 tar inv _ live large below
  · have e : 7363378+15116544*z=22479922+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9756 tar inv _ live large below
  · have e : 7363378+15116544*z=37596466+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_16317 tar inv _ live large below

theorem node2187_1008 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2324530+5038848*z)) (large : base*unit≤fee (2324530+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2324530+5038848*z)) : Q P (2324530+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2324530+5038848*z=2324530+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1008 tar inv _ live large below
  · have e : 2324530+5038848*z=7363378+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3195 tar inv _ live large below
  · have e : 2324530+5038848*z=12402226+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5382 tar inv _ live large below

theorem node729_279 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (644914+1679616*z)) (large : base*unit≤fee (644914+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (644914+1679616*z)) : Q P (644914+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 644914+1679616*z=644914+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_279 tar inv _ live large below
  · have e : 644914+1679616*z=2324530+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1008 tar inv _ live large below
  · have e : 644914+1679616*z=4004146+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1737 tar inv _ live large below

theorem node729_522 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1204786+1679616*z)) (large : base*unit≤fee (1204786+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1204786+1679616*z)) : Q P (1204786+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1204786+1679616*z=1204786+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_522 tar inv _ live large below
  · have e : 1204786+1679616*z=2884402+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1251 tar inv _ live large below
  · have e : 1204786+1679616*z=4564018+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1980 tar inv _ live large below

theorem node243_36 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (85042+559872*z)) (large : base*unit≤fee (85042+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (85042+559872*z)) : Q P (85042+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 85042+559872*z=85042+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_36 tar inv _ live large below
  · have e : 85042+559872*z=644914+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_279 tar inv _ live large below
  · have e : 85042+559872*z=1204786+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_522 tar inv _ live large below

theorem node6561_117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (271666+15116544*z)) (large : base*unit≤fee (271666+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (271666+15116544*z)) : Q P (271666+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 271666+15116544*z=271666+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_117 tar inv _ live large below
  · have e : 271666+15116544*z=15388210+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6678 tar inv _ live large below
  · have e : 271666+15116544*z=30504754+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_13239 tar inv _ live large below

theorem node2187_117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (271666+5038848*z)) (large : base*unit≤fee (271666+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (271666+5038848*z)) : Q P (271666+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 271666+5038848*z=271666+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_117 tar inv _ live large below
  · have e : 271666+5038848*z=5310514+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_2304 tar inv _ live large below
  · have e : 271666+5038848*z=10349362+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4491 tar inv _ live large below

theorem node6561_1575 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3630898+15116544*z)) (large : base*unit≤fee (3630898+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3630898+15116544*z)) : Q P (3630898+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3630898+15116544*z=3630898+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_1575 tar inv _ live large below
  · have e : 3630898+15116544*z=18747442+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_8136 tar inv _ live large below
  · have e : 3630898+15116544*z=33863986+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_14697 tar inv _ live large below

theorem node19683_10323 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23786290+45349632*z)) (large : base*unit≤fee (23786290+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (23786290+45349632*z)) : Q P (23786290+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23786290+45349632*z=23786290+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_10323 tar inv _ live large below
  · have e : 23786290+45349632*z=69135922+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_30006 tar inv _ live large below
  · have e : 23786290+45349632*z=114485554+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_49689 tar inv _ live large below

theorem node6561_3762 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8669746+15116544*z)) (large : base*unit≤fee (8669746+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (8669746+15116544*z)) : Q P (8669746+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8669746+15116544*z=8669746+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_3762 tar inv _ live large below
  · have e : 8669746+15116544*z=23786290+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_10323 tar inv _ live large below
  · have e : 8669746+15116544*z=38902834+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_16884 tar inv _ live large below

theorem node19683_5949 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13708594+45349632*z)) (large : base*unit≤fee (13708594+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13708594+45349632*z)) : Q P (13708594+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13708594+45349632*z=13708594+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_5949 tar inv _ live large below
  · have e : 13708594+45349632*z=59058226+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_25632 tar inv _ live large below
  · have e : 13708594+45349632*z=104407858+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_45315 tar inv _ live large below

theorem node19683_12510 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28825138+45349632*z)) (large : base*unit≤fee (28825138+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28825138+45349632*z)) : Q P (28825138+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28825138+45349632*z=28825138+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_12510 tar inv _ live large below
  · have e : 28825138+45349632*z=74174770+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_32193 tar inv _ live large below
  · have e : 28825138+45349632*z=119524402+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_51876 tar inv _ live large below

theorem node19683_19071 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43941682+45349632*z)) (large : base*unit≤fee (43941682+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43941682+45349632*z)) : Q P (43941682+45349632*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 43941682+45349632*z=43941682+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_19071 tar inv _ live large below
  · have e : 43941682+45349632*z=89291314+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_38754 tar inv _ live large below
  · have e : 43941682+45349632*z=134640946+136048896*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray59049_58437 tar inv _ live large below

theorem node6561_5949 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (13708594+15116544*z)) (large : base*unit≤fee (13708594+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13708594+15116544*z)) : Q P (13708594+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13708594+15116544*z=13708594+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_5949 tar inv _ live large below
  · have e : 13708594+15116544*z=28825138+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_12510 tar inv _ live large below
  · have e : 13708594+15116544*z=43941682+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node19683_19071 tar inv _ live large below

theorem node2187_1575 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3630898+5038848*z)) (large : base*unit≤fee (3630898+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3630898+5038848*z)) : Q P (3630898+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3630898+5038848*z=3630898+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_1575 tar inv _ live large below
  · have e : 3630898+5038848*z=8669746+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_3762 tar inv _ live large below
  · have e : 3630898+5038848*z=13708594+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_5949 tar inv _ live large below

theorem node729_117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (271666+1679616*z)) (large : base*unit≤fee (271666+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (271666+1679616*z)) : Q P (271666+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 271666+1679616*z=271666+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_117 tar inv _ live large below
  · have e : 271666+1679616*z=1951282+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_846 tar inv _ live large below
  · have e : 271666+1679616*z=3630898+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1575 tar inv _ live large below

theorem node6561_2547 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5870386+15116544*z)) (large : base*unit≤fee (5870386+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5870386+15116544*z)) : Q P (5870386+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5870386+15116544*z=5870386+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2547 tar inv _ live large below
  · have e : 5870386+15116544*z=20986930+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9108 tar inv _ live large below
  · have e : 5870386+15116544*z=36103474+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15669 tar inv _ live large below

theorem node2187_360 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (831538+5038848*z)) (large : base*unit≤fee (831538+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (831538+5038848*z)) : Q P (831538+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 831538+5038848*z=831538+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_360 tar inv _ live large below
  · have e : 831538+5038848*z=5870386+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2547 tar inv _ live large below
  · have e : 831538+5038848*z=10909234+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4734 tar inv _ live large below

theorem node6561_6192 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (14268466+15116544*z)) (large : base*unit≤fee (14268466+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14268466+15116544*z)) : Q P (14268466+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14268466+15116544*z=14268466+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_6192 tar inv _ live large below
  · have e : 14268466+15116544*z=29385010+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_12753 tar inv _ live large below
  · have e : 14268466+15116544*z=44501554+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_19314 tar inv _ live large below

theorem node2187_1818 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4190770+5038848*z)) (large : base*unit≤fee (4190770+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4190770+5038848*z)) : Q P (4190770+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4190770+5038848*z=4190770+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1818 tar inv _ live large below
  · have e : 4190770+5038848*z=9229618+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4005 tar inv _ live large below
  · have e : 4190770+5038848*z=14268466+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_6192 tar inv _ live large below

theorem node729_360 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (831538+1679616*z)) (large : base*unit≤fee (831538+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (831538+1679616*z)) : Q P (831538+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 831538+1679616*z=831538+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_360 tar inv _ live large below
  · have e : 831538+1679616*z=2511154+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1089 tar inv _ live large below
  · have e : 831538+1679616*z=4190770+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1818 tar inv _ live large below

theorem node243_117 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (271666+559872*z)) (large : base*unit≤fee (271666+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (271666+559872*z)) : Q P (271666+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 271666+559872*z=271666+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_117 tar inv _ live large below
  · have e : 271666+559872*z=831538+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_360 tar inv _ live large below
  · have e : 271666+559872*z=1391410+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_603 tar inv _ live large below

theorem node81_36 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (85042+186624*z)) (large : base*unit≤fee (85042+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (85042+186624*z)) : Q P (85042+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 85042+186624*z=85042+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_36 tar inv _ live large below
  · have e : 85042+186624*z=271666+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_117 tar inv _ live large below
  · have e : 85042+186624*z=458290+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_198 tar inv _ live large below

theorem node243_144 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (333874+559872*z)) (large : base*unit≤fee (333874+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (333874+559872*z)) : Q P (333874+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 333874+559872*z=333874+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_144 tar inv _ live large below
  · have e : 333874+559872*z=893746+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_387 tar inv _ live large below
  · have e : 333874+559872*z=1453618+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_630 tar inv _ live large below

theorem node6561_2655 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6119218+15116544*z)) (large : base*unit≤fee (6119218+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6119218+15116544*z)) : Q P (6119218+15116544*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6119218+15116544*z=6119218+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_2655 tar inv _ live large below
  · have e : 6119218+15116544*z=21235762+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_9216 tar inv _ live large below
  · have e : 6119218+15116544*z=36352306+45349632*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray19683_15777 tar inv _ live large below

theorem node2187_468 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1080370+5038848*z)) (large : base*unit≤fee (1080370+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1080370+5038848*z)) : Q P (1080370+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1080370+5038848*z=1080370+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_468 tar inv _ live large below
  · have e : 1080370+5038848*z=6119218+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node6561_2655 tar inv _ live large below
  · have e : 1080370+5038848*z=11158066+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4842 tar inv _ live large below

theorem node2187_1926 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (4439602+5038848*z)) (large : base*unit≤fee (4439602+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4439602+5038848*z)) : Q P (4439602+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4439602+5038848*z=4439602+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1926 tar inv _ live large below
  · have e : 4439602+5038848*z=9478450+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_4113 tar inv _ live large below
  · have e : 4439602+5038848*z=14517298+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_6300 tar inv _ live large below

theorem node729_468 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1080370+1679616*z)) (large : base*unit≤fee (1080370+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1080370+1679616*z)) : Q P (1080370+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1080370+1679616*z=1080370+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_468 tar inv _ live large below
  · have e : 1080370+1679616*z=2759986+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_1197 tar inv _ live large below
  · have e : 1080370+1679616*z=4439602+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1926 tar inv _ live large below

theorem node2187_1440 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3319858+5038848*z)) (large : base*unit≤fee (3319858+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3319858+5038848*z)) : Q P (3319858+5038848*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3319858+5038848*z=3319858+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_1440 tar inv _ live large below
  · have e : 3319858+5038848*z=8358706+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_3627 tar inv _ live large below
  · have e : 3319858+5038848*z=13397554+15116544*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray6561_5814 tar inv _ live large below

theorem node729_711 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1640242+1679616*z)) (large : base*unit≤fee (1640242+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1640242+1679616*z)) : Q P (1640242+1679616*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1640242+1679616*z=1640242+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_711 tar inv _ live large below
  · have e : 1640242+1679616*z=3319858+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node2187_1440 tar inv _ live large below
  · have e : 1640242+1679616*z=4999474+5038848*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray2187_2169 tar inv _ live large below

theorem node243_225 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (520498+559872*z)) (large : base*unit≤fee (520498+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (520498+559872*z)) : Q P (520498+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 520498+559872*z=520498+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray729_225 tar inv _ live large below
  · have e : 520498+559872*z=1080370+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_468 tar inv _ live large below
  · have e : 520498+559872*z=1640242+1679616*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node729_711 tar inv _ live large below

theorem node81_63 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (147250+186624*z)) (large : base*unit≤fee (147250+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (147250+186624*z)) : Q P (147250+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 147250+186624*z=147250+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray243_63 tar inv _ live large below
  · have e : 147250+186624*z=333874+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_144 tar inv _ live large below
  · have e : 147250+186624*z=520498+559872*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node243_225 tar inv _ live large below

theorem node27_9 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22834+62208*z)) (large : base*unit≤fee (22834+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22834+62208*z)) : Q P (22834+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22834+62208*z=22834+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_9 tar inv _ live large below
  · have e : 22834+62208*z=85042+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_36 tar inv _ live large below
  · have e : 22834+62208*z=147250+186624*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node81_63 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
