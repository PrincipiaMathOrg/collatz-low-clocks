import Collatz.Community.Ledger.Row314CheapOneCore

namespace CollatzConjecture.Row314FloorWindow
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

/-- Whole-class even-h purchases found by searching only Floor helpers
    (constant 2098 mod 2304) with slope ratio in (1, 2^30], depth one.
    Each ray is h = hres (mod 4374); union density 15/4374 = 5/1458 in h. -/

theorem ray4374_336 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (96850+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (96850+1259712*z)) :
    Q P (96850+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨96850,1259712⟩) (clock:=6)
    (gs:=[⟨⟨725554,9437184⟩,20,false⟩]) (by decide +kernel) z live below

theorem ray4374_18 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5266+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (5266+1259712*z)) :
    Q P (5266+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨5266,1259712⟩) (clock:=6)
    (gs:=[⟨⟨1262386,301989888⟩,25,false⟩]) (by decide +kernel) z live below

theorem ray4374_1476 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (425170+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (425170+1259712*z)) :
    Q P (425170+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨425170,1259712⟩) (clock:=6)
    (gs:=[⟨⟨6370354,18874368⟩,21,false⟩]) (by decide +kernel) z live below

theorem ray4374_136 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (39250+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (39250+1259712*z)) :
    Q P (39250+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨39250,1259712⟩) (clock:=6)
    (gs:=[⟨⟨9409330,301989888⟩,25,false⟩]) (by decide +kernel) z live below

theorem ray4374_4174 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1202194+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (1202194+1259712*z)) :
    Q P (1202194+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨1202194,1259712⟩) (clock:=6)
    (gs:=[⟨⟨36025138,37748736⟩,22,false⟩]) (by decide +kernel) z live below

theorem ray4374_550 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (158482+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (158482+1259712*z)) :
    Q P (158482+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨158482,1259712⟩) (clock:=6)
    (gs:=[⟨⟨37992754,301989888⟩,25,false⟩]) (by decide +kernel) z live below

theorem ray4374_668 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (192466+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (192466+1259712*z)) :
    Q P (192466+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨192466,1259712⟩) (clock:=6)
    (gs:=[⟨⟨46139698,301989888⟩,25,false⟩]) (by decide +kernel) z live below

theorem ray4374_3454 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (994834+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (994834+1259712*z)) :
    Q P (994834+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨994834,1259712⟩) (clock:=6)
    (gs:=[⟨⟨59622706,75497472⟩,23,false⟩]) (by decide +kernel) z live below

theorem ray4374_2976 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (857170+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (857170+1259712*z)) :
    Q P (857170+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨857170,1259712⟩) (clock:=6)
    (gs:=[⟨⟨102744370,150994944⟩,24,false⟩]) (by decide +kernel) z live below

theorem ray4374_3094 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (891154+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (891154+1259712*z)) :
    Q P (891154+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨891154,1259712⟩) (clock:=6)
    (gs:=[⟨⟨106817842,150994944⟩,24,false⟩]) (by decide +kernel) z live below

theorem ray4374_1376 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (396370+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (396370+1259712*z)) :
    Q P (396370+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨396370,1259712⟩) (clock:=6)
    (gs:=[⟨⟨190042930,603979776⟩,26,false⟩]) (by decide +kernel) z live below

theorem ray4374_1524 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (438994+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (438994+1259712*z)) :
    Q P (438994+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨438994,1259712⟩) (clock:=6)
    (gs:=[⟨⟨210479410,603979776⟩,26,false⟩]) (by decide +kernel) z live below

theorem ray4374_2322 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (668818+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (668818+1259712*z)) :
    Q P (668818+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨668818,1259712⟩) (clock:=6)
    (gs:=[⟨⟨320670514,603979776⟩,26,false⟩]) (by decide +kernel) z live below

theorem ray4374_1878 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (540946+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (540946+1259712*z)) :
    Q P (540946+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨540946,1259712⟩) (clock:=6)
    (gs:=[⟨⟨518722354,1207959552⟩,27,false⟩]) (by decide +kernel) z live below

theorem ray4374_4094 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1179154+1259712*z)) (below : TriplingAgreementBelowWith (weight G L) P (1179154+1259712*z)) :
    Q P (1179154+1259712*z) :=
  Row314CheapOne.cheap_leaf inv (f:=⟨1179154,1259712⟩) (clock:=6)
    (gs:=[⟨⟨2261421874,2415919104⟩,28,false⟩]) (by decide +kernel) z live below

#print axioms ray4374_336
end CollatzConjecture.Row314FloorWindow
