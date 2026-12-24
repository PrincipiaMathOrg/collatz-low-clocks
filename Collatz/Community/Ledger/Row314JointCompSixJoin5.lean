import Collatz.Community.Ledger.Row314JointCompSixPage000
import Collatz.Community.Ledger.Row314JointCompSixPage001
import Collatz.Community.Ledger.Row314JointCompSixPage002
import Collatz.Community.Ledger.Row314JointCompSixPage003
import Collatz.Community.Ledger.Row314JointCompSixPage004
import Collatz.Community.Ledger.Row314JointCompSixPage005
import Collatz.Community.Ledger.Row314JointCompSixPage006
import Collatz.Community.Ledger.Row314JointCompSixPage007
import Collatz.Community.Ledger.Row314JointCompSixPage008
import Collatz.Community.Ledger.Row314JointCompSixPage009
import Collatz.Community.Ledger.Row314JointCompSixPage010
import Collatz.Community.Ledger.Row314JointCompSixPage011
import Collatz.Community.Ledger.Row314JointCompSixPage012
import Collatz.Community.Ledger.Row314JointCompSixPage013
import Collatz.Community.Ledger.Row314JointCompSixPage014
import Collatz.Community.Ledger.Row314JointCompSixPage019
import Collatz.Community.Ledger.Row314JointCompSixPage023
import Collatz.Community.Ledger.Row314JointCompSixPage024

namespace CollatzConjecture.Row314JointPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node243_5 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23986+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (23986+1119744*z)) :
    Q P (23986+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23986+1119744*z=23986+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_5 inv _ live below
  · have e : 23986+1119744*z=1143730+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_248 inv _ live below
  · have e : 23986+1119744*z=2263474+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_491 inv _ live below

theorem node243_86 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (397234+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (397234+1119744*z)) :
    Q P (397234+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 397234+1119744*z=397234+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_86 inv _ live below
  · have e : 397234+1119744*z=1516978+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_329 inv _ live below
  · have e : 397234+1119744*z=2636722+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_572 inv _ live below

theorem node81_5 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23986+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (23986+373248*z)) :
    Q P (23986+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23986+373248*z=23986+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_5 inv _ live below
  · have e : 23986+373248*z=397234+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_86 inv _ live below
  · have e : 23986+373248*z=770482+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_167 inv _ live below

theorem node243_194 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (894898+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (894898+1119744*z)) :
    Q P (894898+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 894898+1119744*z=894898+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_194 inv _ live below
  · have e : 894898+1119744*z=2014642+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_437 inv _ live below
  · have e : 894898+1119744*z=3134386+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_680 inv _ live below

theorem node81_32 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (148402+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (148402+373248*z)) :
    Q P (148402+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 148402+373248*z=148402+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_32 inv _ live below
  · have e : 148402+373248*z=521650+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_113 inv _ live below
  · have e : 148402+373248*z=894898+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_194 inv _ live below

theorem node19683_4190 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (19308466+90699264*z)) (below : TriplingAgreementBelowWith (weight E G L) P (19308466+90699264*z)) :
    Q P (19308466+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19308466+90699264*z=19308466+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_4190 inv _ live below
  · have e : 19308466+90699264*z=110007730+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_23873 inv _ live below
  · have e : 19308466+90699264*z=200706994+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_43556 inv _ live below

theorem node19683_17312 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (79774642+90699264*z)) (below : TriplingAgreementBelowWith (weight E G L) P (79774642+90699264*z)) :
    Q P (79774642+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 79774642+90699264*z=79774642+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_17312 inv _ live below
  · have e : 79774642+90699264*z=170473906+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_36995 inv _ live below
  · have e : 79774642+90699264*z=261173170+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_56678 inv _ live below

theorem node6561_4190 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (19308466+30233088*z)) (below : TriplingAgreementBelowWith (weight E G L) P (19308466+30233088*z)) :
    Q P (19308466+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19308466+30233088*z=19308466+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_4190 inv _ live below
  · have e : 19308466+30233088*z=49541554+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10751 inv _ live below
  · have e : 19308466+30233088*z=79774642+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_17312 inv _ live below

theorem node2187_2003 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9230770+10077696*z)) (below : TriplingAgreementBelowWith (weight E G L) P (9230770+10077696*z)) :
    Q P (9230770+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9230770+10077696*z=9230770+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2003 inv _ live below
  · have e : 9230770+10077696*z=19308466+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4190 inv _ live below
  · have e : 9230770+10077696*z=29386162+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6377 inv _ live below

theorem node729_545 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2512306+3359232*z)) (below : TriplingAgreementBelowWith (weight E G L) P (2512306+3359232*z)) :
    Q P (2512306+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2512306+3359232*z=2512306+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_545 inv _ live below
  · have e : 2512306+3359232*z=5871538+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1274 inv _ live below
  · have e : 2512306+3359232*z=9230770+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_2003 inv _ live below

theorem node243_59 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (272818+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (272818+1119744*z)) :
    Q P (272818+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 272818+1119744*z=272818+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_59 inv _ live below
  · have e : 272818+1119744*z=1392562+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_302 inv _ live below
  · have e : 272818+1119744*z=2512306+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_545 inv _ live below

theorem node243_140 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (646066+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (646066+1119744*z)) :
    Q P (646066+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 646066+1119744*z=646066+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_140 inv _ live below
  · have e : 646066+1119744*z=1765810+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_383 inv _ live below
  · have e : 646066+1119744*z=2885554+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_626 inv _ live below

theorem node729_464 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2139058+3359232*z)) (below : TriplingAgreementBelowWith (weight E G L) P (2139058+3359232*z)) :
    Q P (2139058+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2139058+3359232*z=2139058+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_464 inv _ live below
  · have e : 2139058+3359232*z=5498290+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1193 inv _ live below
  · have e : 2139058+3359232*z=8857522+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1922 inv _ live below

theorem node729_707 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3258802+3359232*z)) (below : TriplingAgreementBelowWith (weight E G L) P (3258802+3359232*z)) :
    Q P (3258802+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3258802+3359232*z=3258802+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_707 inv _ live below
  · have e : 3258802+3359232*z=6618034+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1436 inv _ live below
  · have e : 3258802+3359232*z=9977266+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2165 inv _ live below

theorem node243_221 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1019314+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (1019314+1119744*z)) :
    Q P (1019314+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1019314+1119744*z=1019314+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_221 inv _ live below
  · have e : 1019314+1119744*z=2139058+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_464 inv _ live below
  · have e : 1019314+1119744*z=3258802+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_707 inv _ live below

theorem node81_59 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (272818+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (272818+373248*z)) :
    Q P (272818+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 272818+373248*z=272818+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_59 inv _ live below
  · have e : 272818+373248*z=646066+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_140 inv _ live below
  · have e : 272818+373248*z=1019314+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_221 inv _ live below

theorem node27_5 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23986+124416*z)) (below : TriplingAgreementBelowWith (weight E G L) P (23986+124416*z)) :
    Q P (23986+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23986+124416*z=23986+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_5 inv _ live below
  · have e : 23986+124416*z=148402+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_32 inv _ live below
  · have e : 23986+124416*z=272818+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_59 inv _ live below

theorem node243_14 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (65458+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (65458+1119744*z)) :
    Q P (65458+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 65458+1119744*z=65458+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_14 inv _ live below
  · have e : 65458+1119744*z=1185202+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_257 inv _ live below
  · have e : 65458+1119744*z=2304946+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_500 inv _ live below

theorem node243_176 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (811954+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (811954+1119744*z)) :
    Q P (811954+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 811954+1119744*z=811954+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_176 inv _ live below
  · have e : 811954+1119744*z=1931698+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_419 inv _ live below
  · have e : 811954+1119744*z=3051442+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_662 inv _ live below

theorem node81_14 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (65458+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (65458+373248*z)) :
    Q P (65458+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 65458+373248*z=65458+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_14 inv _ live below
  · have e : 65458+373248*z=438706+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_95 inv _ live below
  · have e : 65458+373248*z=811954+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_176 inv _ live below

theorem node81_41 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (189874+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (189874+373248*z)) :
    Q P (189874+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 189874+373248*z=189874+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_41 inv _ live below
  · have e : 189874+373248*z=563122+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_122 inv _ live below
  · have e : 189874+373248*z=936370+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_203 inv _ live below

theorem node27_14 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (65458+124416*z)) (below : TriplingAgreementBelowWith (weight E G L) P (65458+124416*z)) :
    Q P (65458+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 65458+124416*z=65458+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_14 inv _ live below
  · have e : 65458+124416*z=189874+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_41 inv _ live below
  · have e : 65458+124416*z=314290+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_68 inv _ live below

theorem node81_23 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (106930+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (106930+373248*z)) :
    Q P (106930+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 106930+373248*z=106930+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_23 inv _ live below
  · have e : 106930+373248*z=480178+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_104 inv _ live below
  · have e : 106930+373248*z=853426+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_185 inv _ live below

theorem node243_50 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (231346+1119744*z)) (below : TriplingAgreementBelowWith (weight E G L) P (231346+1119744*z)) :
    Q P (231346+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 231346+1119744*z=231346+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_50 inv _ live below
  · have e : 231346+1119744*z=1351090+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_293 inv _ live below
  · have e : 231346+1119744*z=2470834+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_536 inv _ live below

theorem node81_50 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (231346+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (231346+373248*z)) :
    Q P (231346+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 231346+373248*z=231346+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_50 inv _ live below
  · have e : 231346+373248*z=604594+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_131 inv _ live below
  · have e : 231346+373248*z=977842+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_212 inv _ live below

theorem node81_77 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (355762+373248*z)) (below : TriplingAgreementBelowWith (weight E G L) P (355762+373248*z)) :
    Q P (355762+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 355762+373248*z=355762+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_77 inv _ live below
  · have e : 355762+373248*z=729010+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_158 inv _ live below
  · have e : 355762+373248*z=1102258+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_239 inv _ live below

theorem node27_23 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (106930+124416*z)) (below : TriplingAgreementBelowWith (weight E G L) P (106930+124416*z)) :
    Q P (106930+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 106930+124416*z=106930+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_23 inv _ live below
  · have e : 106930+124416*z=231346+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_50 inv _ live below
  · have e : 106930+124416*z=355762+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_77 inv _ live below

theorem node9_5 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (23986+41472*z)) (below : TriplingAgreementBelowWith (weight E G L) P (23986+41472*z)) :
    Q P (23986+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23986+41472*z=23986+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_5 inv _ live below
  · have e : 23986+41472*z=65458+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_14 inv _ live below
  · have e : 23986+41472*z=106930+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_23 inv _ live below

end CollatzConjecture.Row314JointPrice
