import Collatz.Community.Ledger.Row314StratifiedCompSixPage000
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
import Collatz.Community.Ledger.Row314StratifiedCompSixPage012
import Collatz.Community.Ledger.Row314StratifiedCompSixPage013
import Collatz.Community.Ledger.Row314StratifiedCompSixPage014
import Collatz.Community.Ledger.Row314StratifiedCompSixPage016
import Collatz.Community.Ledger.Row314StratifiedCompSixPage017
import Collatz.Community.Ledger.Row314StratifiedCompSixPage018
import Collatz.Community.Ledger.Row314StratifiedCompSixPage019
import Collatz.Community.Ledger.Row314StratifiedCompSixPage023
import Collatz.Community.Ledger.Row314StratifiedCompSixPage024
import Collatz.Community.Ledger.Row314StratifiedCompSixPage025

namespace CollatzConjecture.Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node243_8 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37810+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (37810+1119744*z)) :
    Q P (37810+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37810+1119744*z=37810+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_8 inv _ live below
  · have e : 37810+1119744*z=1157554+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_251 inv _ live below
  · have e : 37810+1119744*z=2277298+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_494 inv _ live below

theorem node19683_6974 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (32137138+90699264*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (32137138+90699264*z)) :
    Q P (32137138+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32137138+90699264*z=32137138+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_6974 inv _ live below
  · have e : 32137138+90699264*z=122836402+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_26657 inv _ live below
  · have e : 32137138+90699264*z=213535666+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_46340 inv _ live below

theorem node19683_13535 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (62370226+90699264*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (62370226+90699264*z)) :
    Q P (62370226+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 62370226+90699264*z=62370226+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_13535 inv _ live below
  · have e : 62370226+90699264*z=153069490+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_33218 inv _ live below
  · have e : 62370226+90699264*z=243768754+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_52901 inv _ live below

theorem node6561_413 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1904050+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1904050+30233088*z)) :
    Q P (1904050+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1904050+30233088*z=1904050+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_413 inv _ live below
  · have e : 1904050+30233088*z=32137138+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_6974 inv _ live below
  · have e : 1904050+30233088*z=62370226+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_13535 inv _ live below

theorem node2187_413 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1904050+10077696*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1904050+10077696*z)) :
    Q P (1904050+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1904050+10077696*z=1904050+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_413 inv _ live below
  · have e : 1904050+10077696*z=11981746+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2600 inv _ live below
  · have e : 1904050+10077696*z=22059442+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4787 inv _ live below

theorem node19683_1871 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8622514+90699264*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (8622514+90699264*z)) :
    Q P (8622514+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8622514+90699264*z=8622514+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_1871 inv _ live below
  · have e : 8622514+90699264*z=99321778+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_21554 inv _ live below
  · have e : 8622514+90699264*z=190021042+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_41237 inv _ live below

theorem node19683_8432 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38855602+90699264*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (38855602+90699264*z)) :
    Q P (38855602+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38855602+90699264*z=38855602+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_8432 inv _ live below
  · have e : 38855602+90699264*z=129554866+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_28115 inv _ live below
  · have e : 38855602+90699264*z=220254130+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_47798 inv _ live below

theorem node6561_1871 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8622514+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (8622514+30233088*z)) :
    Q P (8622514+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8622514+30233088*z=8622514+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_1871 inv _ live below
  · have e : 8622514+30233088*z=38855602+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_8432 inv _ live below
  · have e : 8622514+30233088*z=69088690+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14993 inv _ live below

theorem node2187_1871 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (8622514+10077696*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (8622514+10077696*z)) :
    Q P (8622514+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8622514+10077696*z=8622514+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1871 inv _ live below
  · have e : 8622514+10077696*z=18700210+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4058 inv _ live below
  · have e : 8622514+10077696*z=28777906+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6245 inv _ live below

theorem node729_413 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1904050+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1904050+3359232*z)) :
    Q P (1904050+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1904050+3359232*z=1904050+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_413 inv _ live below
  · have e : 1904050+3359232*z=5263282+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1142 inv _ live below
  · have e : 1904050+3359232*z=8622514+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1871 inv _ live below

theorem node243_170 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (784306+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (784306+1119744*z)) :
    Q P (784306+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 784306+1119744*z=784306+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_170 inv _ live below
  · have e : 784306+1119744*z=1904050+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_413 inv _ live below
  · have e : 784306+1119744*z=3023794+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_656 inv _ live below

theorem node81_8 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37810+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (37810+373248*z)) :
    Q P (37810+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37810+373248*z=37810+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_8 inv _ live below
  · have e : 37810+373248*z=411058+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_89 inv _ live below
  · have e : 37810+373248*z=784306+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_170 inv _ live below

theorem node243_35 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (162226+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (162226+1119744*z)) :
    Q P (162226+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 162226+1119744*z=162226+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_35 inv _ live below
  · have e : 162226+1119744*z=1281970+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_278 inv _ live below
  · have e : 162226+1119744*z=2401714+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_521 inv _ live below

theorem node81_35 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (162226+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (162226+373248*z)) :
    Q P (162226+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 162226+373248*z=162226+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_35 inv _ live below
  · have e : 162226+373248*z=535474+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_116 inv _ live below
  · have e : 162226+373248*z=908722+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_197 inv _ live below

theorem node243_143 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (659890+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (659890+1119744*z)) :
    Q P (659890+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 659890+1119744*z=659890+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_143 inv _ live below
  · have e : 659890+1119744*z=1779634+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_386 inv _ live below
  · have e : 659890+1119744*z=2899378+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_629 inv _ live below

theorem node81_62 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (286642+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (286642+373248*z)) :
    Q P (286642+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 286642+373248*z=286642+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_62 inv _ live below
  · have e : 286642+373248*z=659890+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_143 inv _ live below
  · have e : 286642+373248*z=1033138+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_224 inv _ live below

theorem node27_8 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37810+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (37810+124416*z)) :
    Q P (37810+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37810+124416*z=37810+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_8 inv _ live below
  · have e : 37810+124416*z=162226+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_35 inv _ live below
  · have e : 37810+124416*z=286642+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_62 inv _ live below

theorem node729_503 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2318770+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (2318770+3359232*z)) :
    Q P (2318770+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2318770+3359232*z=2318770+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_503 inv _ live below
  · have e : 2318770+3359232*z=5678002+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1232 inv _ live below
  · have e : 2318770+3359232*z=9037234+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1961 inv _ live below

theorem node243_17 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (79282+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (79282+1119744*z)) :
    Q P (79282+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 79282+1119744*z=79282+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_17 inv _ live below
  · have e : 79282+1119744*z=1199026+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_260 inv _ live below
  · have e : 79282+1119744*z=2318770+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_503 inv _ live below

theorem node243_98 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (452530+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (452530+1119744*z)) :
    Q P (452530+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 452530+1119744*z=452530+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_98 inv _ live below
  · have e : 452530+1119744*z=1572274+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_341 inv _ live below
  · have e : 452530+1119744*z=2692018+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_584 inv _ live below

theorem node243_179 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (825778+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (825778+1119744*z)) :
    Q P (825778+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 825778+1119744*z=825778+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_179 inv _ live below
  · have e : 825778+1119744*z=1945522+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_422 inv _ live below
  · have e : 825778+1119744*z=3065266+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_665 inv _ live below

theorem node81_17 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (79282+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (79282+373248*z)) :
    Q P (79282+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 79282+373248*z=79282+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_17 inv _ live below
  · have e : 79282+373248*z=452530+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_98 inv _ live below
  · have e : 79282+373248*z=825778+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_179 inv _ live below

theorem node81_44 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (203698+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (203698+373248*z)) :
    Q P (203698+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 203698+373248*z=203698+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_44 inv _ live below
  · have e : 203698+373248*z=576946+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_125 inv _ live below
  · have e : 203698+373248*z=950194+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_206 inv _ live below

theorem node243_71 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (328114+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (328114+1119744*z)) :
    Q P (328114+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 328114+1119744*z=328114+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_71 inv _ live below
  · have e : 328114+1119744*z=1447858+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_314 inv _ live below
  · have e : 328114+1119744*z=2567602+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_557 inv _ live below

theorem node243_152 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (701362+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (701362+1119744*z)) :
    Q P (701362+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 701362+1119744*z=701362+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_152 inv _ live below
  · have e : 701362+1119744*z=1821106+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_395 inv _ live below
  · have e : 701362+1119744*z=2940850+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_638 inv _ live below

theorem node243_233 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1074610+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1074610+1119744*z)) :
    Q P (1074610+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1074610+1119744*z=1074610+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_233 inv _ live below
  · have e : 1074610+1119744*z=2194354+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_476 inv _ live below
  · have e : 1074610+1119744*z=3314098+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_719 inv _ live below

theorem node81_71 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (328114+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (328114+373248*z)) :
    Q P (328114+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 328114+373248*z=328114+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_71 inv _ live below
  · have e : 328114+373248*z=701362+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_152 inv _ live below
  · have e : 328114+373248*z=1074610+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_233 inv _ live below

theorem node27_17 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (79282+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (79282+124416*z)) :
    Q P (79282+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 79282+124416*z=79282+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_17 inv _ live below
  · have e : 79282+124416*z=203698+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_44 inv _ live below
  · have e : 79282+124416*z=328114+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_71 inv _ live below

theorem node243_26 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (120754+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (120754+1119744*z)) :
    Q P (120754+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 120754+1119744*z=120754+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_26 inv _ live below
  · have e : 120754+1119744*z=1240498+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_269 inv _ live below
  · have e : 120754+1119744*z=2360242+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_512 inv _ live below

theorem node6561_431 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1986994+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1986994+30233088*z)) :
    Q P (1986994+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1986994+30233088*z=1986994+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_431 inv _ live below
  · have e : 1986994+30233088*z=32220082+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6992 inv _ live below
  · have e : 1986994+30233088*z=62453170+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13553 inv _ live below

theorem node6561_2618 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (12064690+30233088*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (12064690+30233088*z)) :
    Q P (12064690+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12064690+30233088*z=12064690+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_2618 inv _ live below
  · have e : 12064690+30233088*z=42297778+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9179 inv _ live below
  · have e : 12064690+30233088*z=72530866+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15740 inv _ live below

theorem node2187_431 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1986994+10077696*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1986994+10077696*z)) :
    Q P (1986994+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1986994+10077696*z=1986994+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_431 inv _ live below
  · have e : 1986994+10077696*z=12064690+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2618 inv _ live below
  · have e : 1986994+10077696*z=22142386+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4805 inv _ live below

theorem node729_431 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1986994+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (1986994+3359232*z)) :
    Q P (1986994+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1986994+3359232*z=1986994+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_431 inv _ live below
  · have e : 1986994+3359232*z=5346226+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1160 inv _ live below
  · have e : 1986994+3359232*z=8705458+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1889 inv _ live below

theorem node729_674 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3106738+3359232*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (3106738+3359232*z)) :
    Q P (3106738+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3106738+3359232*z=3106738+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_674 inv _ live below
  · have e : 3106738+3359232*z=6465970+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1403 inv _ live below
  · have e : 3106738+3359232*z=9825202+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2132 inv _ live below

theorem node243_188 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (867250+1119744*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (867250+1119744*z)) :
    Q P (867250+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 867250+1119744*z=867250+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_188 inv _ live below
  · have e : 867250+1119744*z=1986994+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_431 inv _ live below
  · have e : 867250+1119744*z=3106738+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_674 inv _ live below

theorem node81_26 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (120754+373248*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (120754+373248*z)) :
    Q P (120754+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 120754+373248*z=120754+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_26 inv _ live below
  · have e : 120754+373248*z=494002+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_107 inv _ live below
  · have e : 120754+373248*z=867250+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_188 inv _ live below

theorem node27_26 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (120754+124416*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (120754+124416*z)) :
    Q P (120754+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 120754+124416*z=120754+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_26 inv _ live below
  · have e : 120754+124416*z=245170+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_53 inv _ live below
  · have e : 120754+124416*z=369586+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_80 inv _ live below

theorem node9_8 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (37810+41472*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (37810+41472*z)) :
    Q P (37810+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37810+41472*z=37810+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_8 inv _ live below
  · have e : 37810+41472*z=79282+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_17 inv _ live below
  · have e : 37810+41472*z=120754+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_26 inv _ live below

end CollatzConjecture.Row314StratifiedPrice
