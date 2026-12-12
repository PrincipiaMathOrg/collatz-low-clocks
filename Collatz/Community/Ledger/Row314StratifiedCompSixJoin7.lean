import Collatz.Community.Ledger.Row314StratifiedCompSixPage000
import Collatz.Community.Ledger.Row314StratifiedCompSixPage001
import Collatz.Community.Ledger.Row314StratifiedCompSixPage002
import Collatz.Community.Ledger.Row314StratifiedCompSixPage003
import Collatz.Community.Ledger.Row314StratifiedCompSixPage004
import Collatz.Community.Ledger.Row314StratifiedCompSixPage005
import Collatz.Community.Ledger.Row314StratifiedCompSixPage006
import Collatz.Community.Ledger.Row314StratifiedCompSixPage007
import Collatz.Community.Ledger.Row314StratifiedCompSixPage008
import Collatz.Community.Ledger.Row314StratifiedCompSixPage009
import Collatz.Community.Ledger.Row314StratifiedCompSixPage010
import Collatz.Community.Ledger.Row314StratifiedCompSixPage011
import Collatz.Community.Ledger.Row314StratifiedCompSixPage013
import Collatz.Community.Ledger.Row314StratifiedCompSixPage014
import Collatz.Community.Ledger.Row314StratifiedCompSixPage015
import Collatz.Community.Ledger.Row314StratifiedCompSixPage016
import Collatz.Community.Ledger.Row314StratifiedCompSixPage017
import Collatz.Community.Ledger.Row314StratifiedCompSixPage018
import Collatz.Community.Ledger.Row314StratifiedCompSixPage019
import Collatz.Community.Ledger.Row314StratifiedCompSixPage023

namespace CollatzConjecture.Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node81_7 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (33202+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (33202+373248*z)) :
    Q P (33202+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33202+373248*z=33202+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_7 inv _ live below
  · have e : 33202+373248*z=406450+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_88 inv _ live below
  · have e : 33202+373248*z=779698+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_169 inv _ live below

theorem node243_34 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (157618+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (157618+1119744*z)) :
    Q P (157618+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 157618+1119744*z=157618+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_34 inv _ live below
  · have e : 157618+1119744*z=1277362+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_277 inv _ live below
  · have e : 157618+1119744*z=2397106+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_520 inv _ live below

theorem node729_115 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (530866+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (530866+3359232*z)) :
    Q P (530866+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 530866+3359232*z=530866+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_115 inv _ live below
  · have e : 530866+3359232*z=3890098+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_844 inv _ live below
  · have e : 530866+3359232*z=7249330+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1573 inv _ live below

theorem node729_601 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2770354+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (2770354+3359232*z)) :
    Q P (2770354+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2770354+3359232*z=2770354+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_601 inv _ live below
  · have e : 2770354+3359232*z=6129586+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1330 inv _ live below
  · have e : 2770354+3359232*z=9488818+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2059 inv _ live below

theorem node243_115 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (530866+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (530866+1119744*z)) :
    Q P (530866+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 530866+1119744*z=530866+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_115 inv _ live below
  · have e : 530866+1119744*z=1650610+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_358 inv _ live below
  · have e : 530866+1119744*z=2770354+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_601 inv _ live below

theorem node243_196 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (904114+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (904114+1119744*z)) :
    Q P (904114+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 904114+1119744*z=904114+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_196 inv _ live below
  · have e : 904114+1119744*z=2023858+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_439 inv _ live below
  · have e : 904114+1119744*z=3143602+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_682 inv _ live below

theorem node81_34 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (157618+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (157618+373248*z)) :
    Q P (157618+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 157618+373248*z=157618+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_34 inv _ live below
  · have e : 157618+373248*z=530866+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_115 inv _ live below
  · have e : 157618+373248*z=904114+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_196 inv _ live below

theorem node243_61 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (282034+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (282034+1119744*z)) :
    Q P (282034+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 282034+1119744*z=282034+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_61 inv _ live below
  · have e : 282034+1119744*z=1401778+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_304 inv _ live below
  · have e : 282034+1119744*z=2521522+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_547 inv _ live below

theorem node81_61 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (282034+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (282034+373248*z)) :
    Q P (282034+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 282034+373248*z=282034+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_61 inv _ live below
  · have e : 282034+373248*z=655282+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_142 inv _ live below
  · have e : 282034+373248*z=1028530+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_223 inv _ live below

theorem node27_7 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (33202+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (33202+124416*z)) :
    Q P (33202+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33202+124416*z=33202+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_7 inv _ live below
  · have e : 33202+124416*z=157618+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_34 inv _ live below
  · have e : 33202+124416*z=282034+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_61 inv _ live below

theorem node81_16 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (74674+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (74674+373248*z)) :
    Q P (74674+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 74674+373248*z=74674+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_16 inv _ live below
  · have e : 74674+373248*z=447922+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_97 inv _ live below
  · have e : 74674+373248*z=821170+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_178 inv _ live below

theorem node243_124 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (572338+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (572338+1119744*z)) :
    Q P (572338+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 572338+1119744*z=572338+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_124 inv _ live below
  · have e : 572338+1119744*z=1692082+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_367 inv _ live below
  · have e : 572338+1119744*z=2811826+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_610 inv _ live below

theorem node81_43 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (199090+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (199090+373248*z)) :
    Q P (199090+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 199090+373248*z=199090+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_43 inv _ live below
  · have e : 199090+373248*z=572338+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_124 inv _ live below
  · have e : 199090+373248*z=945586+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_205 inv _ live below

theorem node6561_799 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3682738+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (3682738+30233088*z)) :
    Q P (3682738+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3682738+30233088*z=3682738+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_799 inv _ live below
  · have e : 3682738+30233088*z=33915826+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7360 inv _ live below
  · have e : 3682738+30233088*z=64148914+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13921 inv _ live below

theorem node2187_799 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3682738+10077696*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (3682738+10077696*z)) :
    Q P (3682738+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3682738+10077696*z=3682738+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_799 inv _ live below
  · have e : 3682738+10077696*z=13760434+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2986 inv _ live below
  · have e : 3682738+10077696*z=23838130+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5173 inv _ live below

theorem node729_70 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (323506+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (323506+3359232*z)) :
    Q P (323506+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 323506+3359232*z=323506+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_70 inv _ live below
  · have e : 323506+3359232*z=3682738+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_799 inv _ live below
  · have e : 323506+3359232*z=7041970+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1528 inv _ live below

theorem node243_70 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (323506+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (323506+1119744*z)) :
    Q P (323506+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 323506+1119744*z=323506+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_70 inv _ live below
  · have e : 323506+1119744*z=1443250+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_313 inv _ live below
  · have e : 323506+1119744*z=2562994+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_556 inv _ live below

theorem node243_151 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (696754+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (696754+1119744*z)) :
    Q P (696754+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 696754+1119744*z=696754+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_151 inv _ live below
  · have e : 696754+1119744*z=1816498+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_394 inv _ live below
  · have e : 696754+1119744*z=2936242+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_637 inv _ live below

theorem node243_232 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1070002+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1070002+1119744*z)) :
    Q P (1070002+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1070002+1119744*z=1070002+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_232 inv _ live below
  · have e : 1070002+1119744*z=2189746+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_475 inv _ live below
  · have e : 1070002+1119744*z=3309490+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_718 inv _ live below

theorem node81_70 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (323506+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (323506+373248*z)) :
    Q P (323506+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 323506+373248*z=323506+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_70 inv _ live below
  · have e : 323506+373248*z=696754+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_151 inv _ live below
  · have e : 323506+373248*z=1070002+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_232 inv _ live below

theorem node27_16 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (74674+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (74674+124416*z)) :
    Q P (74674+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 74674+124416*z=74674+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_16 inv _ live below
  · have e : 74674+124416*z=199090+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_43 inv _ live below
  · have e : 74674+124416*z=323506+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_70 inv _ live below

theorem node243_79 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (364978+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (364978+1119744*z)) :
    Q P (364978+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 364978+1119744*z=364978+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_79 inv _ live below
  · have e : 364978+1119744*z=1484722+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_322 inv _ live below
  · have e : 364978+1119744*z=2604466+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_565 inv _ live below

theorem node6561_2347 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (10815922+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (10815922+30233088*z)) :
    Q P (10815922+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10815922+30233088*z=10815922+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_2347 inv _ live below
  · have e : 10815922+30233088*z=41049010+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_8908 inv _ live below
  · have e : 10815922+30233088*z=71282098+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15469 inv _ live below

theorem node2187_160 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (738226+10077696*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (738226+10077696*z)) :
    Q P (738226+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 738226+10077696*z=738226+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_160 inv _ live below
  · have e : 738226+10077696*z=10815922+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2347 inv _ live below
  · have e : 738226+10077696*z=20893618+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4534 inv _ live below

theorem node729_160 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (738226+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (738226+3359232*z)) :
    Q P (738226+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 738226+3359232*z=738226+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_160 inv _ live below
  · have e : 738226+3359232*z=4097458+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_889 inv _ live below
  · have e : 738226+3359232*z=7456690+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1618 inv _ live below

theorem node729_646 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2977714+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (2977714+3359232*z)) :
    Q P (2977714+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2977714+3359232*z=2977714+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_646 inv _ live below
  · have e : 2977714+3359232*z=6336946+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1375 inv _ live below
  · have e : 2977714+3359232*z=9696178+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2104 inv _ live below

theorem node243_160 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (738226+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (738226+1119744*z)) :
    Q P (738226+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 738226+1119744*z=738226+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_160 inv _ live below
  · have e : 738226+1119744*z=1857970+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_403 inv _ live below
  · have e : 738226+1119744*z=2977714+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_646 inv _ live below

theorem node243_241 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1111474+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1111474+1119744*z)) :
    Q P (1111474+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1111474+1119744*z=1111474+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_241 inv _ live below
  · have e : 1111474+1119744*z=2231218+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_484 inv _ live below
  · have e : 1111474+1119744*z=3350962+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_727 inv _ live below

theorem node81_79 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (364978+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (364978+373248*z)) :
    Q P (364978+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 364978+373248*z=364978+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_79 inv _ live below
  · have e : 364978+373248*z=738226+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_160 inv _ live below
  · have e : 364978+373248*z=1111474+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_241 inv _ live below

theorem node27_25 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (116146+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (116146+124416*z)) :
    Q P (116146+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 116146+124416*z=116146+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_25 inv _ live below
  · have e : 116146+124416*z=240562+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_52 inv _ live below
  · have e : 116146+124416*z=364978+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_79 inv _ live below

theorem node9_7 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (33202+41472*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (33202+41472*z)) :
    Q P (33202+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33202+41472*z=33202+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_7 inv _ live below
  · have e : 33202+41472*z=74674+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_16 inv _ live below
  · have e : 33202+41472*z=116146+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_25 inv _ live below

end CollatzConjecture.Row314StratifiedPrice
