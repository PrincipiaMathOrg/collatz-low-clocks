import Collatz.Community.Ledger.Row314StratifiedCheapCore

namespace CollatzConjecture.Row314StratifiedCheap
open Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray243_123 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (70930+139968*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (70930+139968*z)) : Q P (70930+139968*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=83) (by decide +kernel)
  have eqn : 70930+139968*z=210898+139968*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨210898,139968⟩) (clock:=6) (gs:=book243_123) (Known.of243_123) (by decide +kernel) (z-1) live below

theorem ray729_13 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (7570+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (7570+419904*z)) : Q P (7570+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=86) (j:=56) (by decide +kernel)
  have eqn : 7570+419904*z=427474+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨427474,419904⟩) (clock:=6) (gs:=book729_13) (Known.of729_13) (by decide +kernel) (z-1) live below

theorem ray729_48 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (27730+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (27730+419904*z)) : Q P (27730+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=145) (by decide +kernel)
  have eqn : 27730+419904*z=447634+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨447634,419904⟩) (clock:=6) (gs:=book729_48) (Known.of729_48) (by decide +kernel) (z-1) live below

theorem ray729_67 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (38674+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (38674+419904*z)) : Q P (38674+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=109) (j:=55) (by decide +kernel)
  have eqn : 38674+419904*z=458578+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨458578,419904⟩) (clock:=6) (gs:=book729_67) (Known.of729_67) (by decide +kernel) (z-1) live below

theorem ray729_76 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (43858+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (43858+419904*z)) : Q P (43858+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=106) (by decide +kernel)
  have eqn : 43858+419904*z=463762+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨463762,419904⟩) (clock:=6) (gs:=book729_76) (Known.of729_76) (by decide +kernel) (z-1) live below

theorem ray729_87 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (50194+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (50194+419904*z)) : Q P (50194+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=130) (by decide +kernel)
  have eqn : 50194+419904*z=470098+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨470098,419904⟩) (clock:=6) (gs:=book729_87) (Known.of729_87) (by decide +kernel) (z-1) live below

theorem ray729_90 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (51922+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (51922+419904*z)) : Q P (51922+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=149) (by decide +kernel)
  have eqn : 51922+419904*z=471826+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨471826,419904⟩) (clock:=6) (gs:=book729_90) (Known.of729_90) (by decide +kernel) (z-1) live below

theorem ray729_114 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (65746+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (65746+419904*z)) : Q P (65746+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=105) (by decide +kernel)
  have eqn : 65746+419904*z=485650+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨485650,419904⟩) (clock:=6) (gs:=book729_114) (Known.of729_114) (by decide +kernel) (z-1) live below

theorem ray729_131 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (75538+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (75538+419904*z)) : Q P (75538+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=72) (j:=91) (by decide +kernel)
  have eqn : 75538+419904*z=495442+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨495442,419904⟩) (clock:=6) (gs:=book729_131) (Known.of729_131) (by decide +kernel) (z-1) live below

theorem ray729_170 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (98002+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (98002+419904*z)) : Q P (98002+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=96) (by decide +kernel)
  have eqn : 98002+419904*z=517906+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨517906,419904⟩) (clock:=6) (gs:=book729_170) (Known.of729_170) (by decide +kernel) (z-1) live below

theorem ray729_185 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (106642+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (106642+419904*z)) : Q P (106642+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=50) (by decide +kernel)
  have eqn : 106642+419904*z=526546+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨526546,419904⟩) (clock:=6) (gs:=book729_185) (Known.of729_185) (by decide +kernel) (z-1) live below

theorem ray729_212 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (122194+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (122194+419904*z)) : Q P (122194+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=117) (j:=125) (by decide +kernel)
  have eqn : 122194+419904*z=542098+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨542098,419904⟩) (clock:=6) (gs:=book729_212) (Known.of729_212) (by decide +kernel) (z-1) live below

theorem ray729_218 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (125650+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (125650+419904*z)) : Q P (125650+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=90) (by decide +kernel)
  have eqn : 125650+419904*z=545554+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨545554,419904⟩) (clock:=6) (gs:=book729_218) (Known.of729_218) (by decide +kernel) (z-1) live below

theorem ray729_220 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (126802+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (126802+419904*z)) : Q P (126802+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=87) (by decide +kernel)
  have eqn : 126802+419904*z=546706+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨546706,419904⟩) (clock:=6) (gs:=book729_220) (Known.of729_220) (by decide +kernel) (z-1) live below

theorem ray729_222 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (127954+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (127954+419904*z)) : Q P (127954+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=144) (j:=144) (by decide +kernel)
  have eqn : 127954+419904*z=547858+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨547858,419904⟩) (clock:=6) (gs:=book729_222) (Known.of729_222) (by decide +kernel) (z-1) live below

theorem ray729_256 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (147538+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (147538+419904*z)) : Q P (147538+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=141) (j:=141) (by decide +kernel)
  have eqn : 147538+419904*z=567442+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨567442,419904⟩) (clock:=6) (gs:=book729_256) (Known.of729_256) (by decide +kernel) (z-1) live below
end CollatzConjecture.Row314StratifiedCheap
