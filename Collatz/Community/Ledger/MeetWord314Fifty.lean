import Collatz.Community.Ledger.ExactGateMeetWord314

/-!
# Row 314 own height 1: one meet word pair pays seven cylinders of `t ≡ 50 (mod 64)`

For `(k, r) ∈ {(7,50), (8,242), (9,114), (10,370), (11,1906), (12,2930), (13,882)}` and every `z`,
the caller `B = 82 + 576*(r + 2^k*z)` satisfies `P B ↔ P (9B-1)` from
`TriplingAgreementBelowWith W P B`, at the rank `W = EvenCoverActualParent.W` of
`ExactGateMeetWord314` (price `W B = 243000*B` by `price314`). The words are fixed:
`w0 = [F 12]` from `B` and `w9 = [F 9, E, E, O, O, N, F 7]` from `9B-1`, meeting at
`⟨k-6, 8, ·⟩`; the one helper (the `N` site) is a row-303 Bottom gate priced by `price303`.
Word pair and cylinders from @mali (n-15761ec1f7); this is a lemma at the rank `W` of
`ExactGateMeetWord314`, see n-59a699b47d for its place relative to the common-rank campaign.

`cyl_pay` is the uniform reduction to two `execWord` evaluations.
-/

namespace CollatzConjecture.MeetWord314Fifty
open Function TriplingNineStackedThree ExactGateMeetWord314
open EvenCoverActualParent (W)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def w0 : List Move := [.F 12]
def w9 : List Move := [.F 9, .E, .E, .O, .O, .N, .F 7]

theorem cyl_pay (k r : ℕ) (g : Form)
    (run0 : execWord (243000 * (2 ^ (6 + k) * 9)) (243000 * (82 + 576 * r)) w0
      ⟨6 + k, 2, 82 + 576 * r⟩ = some g)
    (run9 : execWord (243000 * (2 ^ (6 + k) * 9)) (243000 * (82 + 576 * r)) w9
      ⟨6 + k, 4, 9 * (82 + 576 * r) - 1⟩ = some g)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (r + 2 ^ k * z))) :
    P (82 + 576 * (r + 2 ^ k * z)) ↔ P (9 * (82 + 576 * (r + 2 ^ k * z)) - 1) := by
  have eB : 82 + 576 * (r + 2 ^ k * z) = 2 ^ (6 + k) * 9 * z + (82 + 576 * r) := by
    rw [pow_add]; ring
  have hW : W (2 ^ (6 + k) * 9 * z + (82 + 576 * r)) =
      243000 * (2 ^ (6 + k) * 9 * z + (82 + 576 * r)) := by
    rw [← eB]
    apply price314
    · omega
    · omega
  rw [eB] at below ⊢
  refine meet inv hW below run0 run9 ?_ ?_
  · show 2 ^ (6 + k) * 3 ^ 2 * z + (82 + 576 * r) = 2 ^ (6 + k) * 9 * z + (82 + 576 * r)
    ring
  · show 2 ^ (6 + k) * 3 ^ 4 * z + (9 * (82 + 576 * r) - 1) =
      9 * (2 ^ (6 + k) * 9 * z + (82 + 576 * r)) - 1
    rw [show 2 ^ (6 + k) * 3 ^ 4 * z = 9 * (2 ^ (6 + k) * 9 * z) by ring]
    generalize 2 ^ (6 + k) * 9 * z = M
    omega

theorem pay7 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (50 + 2 ^ 7 * z))) :
    P (82 + 576 * (50 + 2 ^ 7 * z)) ↔ P (9 * (82 + 576 * (50 + 2 ^ 7 * z)) - 1) :=
  cyl_pay 7 50 ⟨1, 8, 5141⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay8 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (242 + 2 ^ 8 * z))) :
    P (82 + 576 * (242 + 2 ^ 8 * z)) ↔ P (9 * (82 + 576 * (242 + 2 ^ 8 * z)) - 1) :=
  cyl_pay 8 242 ⟨2, 8, 24824⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay9 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (114 + 2 ^ 9 * z))) :
    P (82 + 576 * (114 + 2 ^ 9 * z)) ↔ P (9 * (82 + 576 * (114 + 2 ^ 9 * z)) - 1) :=
  cyl_pay 9 114 ⟨3, 8, 11702⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay10 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (370 + 2 ^ 10 * z))) :
    P (82 + 576 * (370 + 2 ^ 10 * z)) ↔ P (9 * (82 + 576 * (370 + 2 ^ 10 * z)) - 1) :=
  cyl_pay 10 370 ⟨4, 8, 37946⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay11 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (1906 + 2 ^ 11 * z))) :
    P (82 + 576 * (1906 + 2 ^ 11 * z)) ↔ P (9 * (82 + 576 * (1906 + 2 ^ 11 * z)) - 1) :=
  cyl_pay 11 1906 ⟨5, 8, 195410⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay12 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (2930 + 2 ^ 12 * z))) :
    P (82 + 576 * (2930 + 2 ^ 12 * z)) ↔ P (9 * (82 + 576 * (2930 + 2 ^ 12 * z)) - 1) :=
  cyl_pay 12 2930 ⟨6, 8, 300386⟩ (by decide +kernel) (by decide +kernel) inv z below

theorem pay13 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (882 + 2 ^ 13 * z))) :
    P (82 + 576 * (882 + 2 ^ 13 * z)) ↔ P (9 * (82 + 576 * (882 + 2 ^ 13 * z)) - 1) :=
  cyl_pay 13 882 ⟨7, 8, 90434⟩ (by decide +kernel) (by decide +kernel) inv z below

#print axioms cyl_pay
#print axioms pay7
#print axioms pay13

end CollatzConjecture.MeetWord314Fifty
