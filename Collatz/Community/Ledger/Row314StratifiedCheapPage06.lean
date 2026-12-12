import Collatz.Community.Ledger.Row314StratifiedCheapCore

namespace CollatzConjecture.Row314StratifiedCheap
open Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray1594323_125617 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (72355474+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (72355474+918330048*z)) : Q P (72355474+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=123) (j:=104) (by decide +kernel)
  have eqn : 72355474+918330048*z=990685522+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨990685522,918330048⟩) (clock:=6) (gs:=book1594323_125617) (Known.of1594323_125617) (by decide +kernel) (z-1) live below

theorem ray1594323_136727 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (78754834+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (78754834+918330048*z)) : Q P (78754834+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=131) (j:=115) (by decide +kernel)
  have eqn : 78754834+918330048*z=997084882+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨997084882,918330048⟩) (clock:=6) (gs:=book1594323_136727) (Known.of1594323_136727) (by decide +kernel) (z-1) live below

theorem ray1594323_180467 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (103949074+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (103949074+918330048*z)) : Q P (103949074+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=252) (j:=179) (by decide +kernel)
  have eqn : 103949074+918330048*z=1022279122+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1022279122,918330048⟩) (clock:=6) (gs:=book1594323_180467) (Known.of1594323_180467) (by decide +kernel) (z-1) live below

theorem ray1594323_190718 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (109853650+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (109853650+918330048*z)) : Q P (109853650+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=168) (j:=130) (by decide +kernel)
  have eqn : 109853650+918330048*z=1028183698+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1028183698,918330048⟩) (clock:=6) (gs:=book1594323_190718) (Known.of1594323_190718) (by decide +kernel) (z-1) live below

theorem ray1594323_216465 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (124683922+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (124683922+918330048*z)) : Q P (124683922+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=138) (j:=111) (by decide +kernel)
  have eqn : 124683922+918330048*z=1043013970+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1043013970,918330048⟩) (clock:=6) (gs:=book1594323_216465) (Known.of1594323_216465) (by decide +kernel) (z-1) live below

theorem ray1594323_229703 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (132309010+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (132309010+918330048*z)) : Q P (132309010+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=116) (j:=219) (by decide +kernel)
  have eqn : 132309010+918330048*z=1050639058+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1050639058,918330048⟩) (clock:=6) (gs:=book1594323_229703) (Known.of1594323_229703) (by decide +kernel) (z-1) live below

theorem ray1594323_240337 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (138434194+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (138434194+918330048*z)) : Q P (138434194+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=162) (j:=189) (by decide +kernel)
  have eqn : 138434194+918330048*z=1056764242+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1056764242,918330048⟩) (clock:=6) (gs:=book1594323_240337) (Known.of1594323_240337) (by decide +kernel) (z-1) live below

theorem ray1594323_251573 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (144906130+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (144906130+918330048*z)) : Q P (144906130+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=116) (j:=170) (by decide +kernel)
  have eqn : 144906130+918330048*z=1063236178+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1063236178,918330048⟩) (clock:=6) (gs:=book1594323_251573) (Known.of1594323_251573) (by decide +kernel) (z-1) live below

theorem ray1594323_253554 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (146047186+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (146047186+918330048*z)) : Q P (146047186+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=189) (j:=178) (by decide +kernel)
  have eqn : 146047186+918330048*z=1064377234+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1064377234,918330048⟩) (clock:=6) (gs:=book1594323_253554) (Known.of1594323_253554) (by decide +kernel) (z-1) live below

theorem ray1594323_306827 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (176732434+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (176732434+918330048*z)) : Q P (176732434+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=156) (j:=99) (by decide +kernel)
  have eqn : 176732434+918330048*z=1095062482+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1095062482,918330048⟩) (clock:=6) (gs:=book1594323_306827) (Known.of1594323_306827) (by decide +kernel) (z-1) live below

theorem ray1594323_314753 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (181297810+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (181297810+918330048*z)) : Q P (181297810+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=164) (j:=164) (by decide +kernel)
  have eqn : 181297810+918330048*z=1099627858+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1099627858,918330048⟩) (clock:=6) (gs:=book1594323_314753) (Known.of1594323_314753) (by decide +kernel) (z-1) live below

theorem ray1594323_405728 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (233699410+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (233699410+918330048*z)) : Q P (233699410+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=166) (by decide +kernel)
  have eqn : 233699410+918330048*z=1152029458+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1152029458,918330048⟩) (clock:=6) (gs:=book1594323_405728) (Known.of1594323_405728) (by decide +kernel) (z-1) live below

theorem ray1594323_541942 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (312158674+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (312158674+918330048*z)) : Q P (312158674+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=122) (by decide +kernel)
  have eqn : 312158674+918330048*z=1230488722+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1230488722,918330048⟩) (clock:=6) (gs:=book1594323_541942) (Known.of1594323_541942) (by decide +kernel) (z-1) live below

theorem ray1594323_617193 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (355503250+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (355503250+918330048*z)) : Q P (355503250+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=203) (j:=203) (by decide +kernel)
  have eqn : 355503250+918330048*z=1273833298+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1273833298,918330048⟩) (clock:=6) (gs:=book1594323_617193) (Known.of1594323_617193) (by decide +kernel) (z-1) live below

theorem ray1594323_629924 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (362836306+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (362836306+918330048*z)) : Q P (362836306+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=160) (j:=111) (by decide +kernel)
  have eqn : 362836306+918330048*z=1281166354+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1281166354,918330048⟩) (clock:=6) (gs:=book1594323_629924) (Known.of1594323_629924) (by decide +kernel) (z-1) live below

theorem ray1594323_937169 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (539809426+918330048*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (539809426+918330048*z)) : Q P (539809426+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=183) (j:=183) (by decide +kernel)
  have eqn : 539809426+918330048*z=1458139474+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨1458139474,918330048⟩) (clock:=6) (gs:=book1594323_937169) (Known.of1594323_937169) (by decide +kernel) (z-1) live below
end CollatzConjecture.Row314StratifiedCheap
