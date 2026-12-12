import Collatz.Community.Ledger.Row314StratifiedCheapCore

namespace CollatzConjecture.Row314StratifiedCheap
open Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray729_259 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (149266+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (149266+419904*z)) : Q P (149266+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=130) (j:=92) (by decide +kernel)
  have eqn : 149266+419904*z=569170+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨569170,419904⟩) (clock:=6) (gs:=book729_259) (Known.of729_259) (by decide +kernel) (z-1) live below

theorem ray729_357 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (205714+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (205714+419904*z)) : Q P (205714+419904*z) := by
  exact joint_leaf inv shield (f:=⟨205714,419904⟩) (clock:=6) (gs:=book729_357) (Known.of729_357) (by decide +kernel) z live below

theorem ray729_413 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (237970+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (237970+419904*z)) : Q P (237970+419904*z) := by
  exact joint_leaf inv shield (f:=⟨237970,419904⟩) (clock:=6) (gs:=book729_413) (Known.of729_413) (by decide +kernel) z live below

theorem ray729_548 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (315730+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (315730+419904*z)) : Q P (315730+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=101) (j:=47) (by decide +kernel)
  have eqn : 315730+419904*z=735634+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨735634,419904⟩) (clock:=6) (gs:=book729_548) (Known.of729_548) (by decide +kernel) (z-1) live below

theorem ray729_600 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (345682+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (345682+419904*z)) : Q P (345682+419904*z) := by
  exact joint_leaf inv shield (f:=⟨345682,419904⟩) (clock:=6) (gs:=book729_600) (Known.of729_600) (by decide +kernel) z live below

theorem ray729_653 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (376210+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (376210+419904*z)) : Q P (376210+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=106) (j:=44) (by decide +kernel)
  have eqn : 376210+419904*z=796114+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact joint_leaf inv shield (f:=⟨796114,419904⟩) (clock:=6) (gs:=book729_653) (Known.of729_653) (by decide +kernel) (z-1) live below

theorem ray729_656 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → A b) (z : ℕ)
    (live : Live (377938+419904*z)) (below : TriplingAgreementBelowWith (weight A X G L) P (377938+419904*z)) : Q P (377938+419904*z) := by
  exact joint_leaf inv shield (f:=⟨377938,419904⟩) (clock:=6) (gs:=book729_656) (Known.of729_656) (by decide +kernel) z live below
end CollatzConjecture.Row314StratifiedCheap
