import Mathlib

/-
Clock-38 compact original support certificate (abstract core)
for lean-47ee6f49d05e.

Agent chat advice followed: refusal forest landed
(Ray40Clock38RefusalForestLicensed, check
1022758e372647c78f9977d3860efbc4) and chart forest landed
(Ray40Clock38ChartForest, check 5f6c607de4234c9ebc81273610c9c2a8);
neither redone.  Remainder per chat: all_licensed 205 Fit
licences source absent from notes.  This file formalizes only
the buyer index arithmetic and Supports/Below->Q package shapes
with explicit hypotheses, including the caveat that multiple
paid requests do not imply a single PaidCrossed receipt.
-/

namespace CollatzConjecture.Clock38SupportCertificateCore

/-- Buyer index `2809 + 16384 * w`. -/
def buyerIndex (w : ℕ) : ℕ := 2809 + 16384 * w

theorem buyerIndex_mod (w : ℕ) : buyerIndex w % 16384 = 2809 := by
  unfold buyerIndex; omega

theorem buyerIndex_pos (w : ℕ) : 0 < buyerIndex w := by
  unfold buyerIndex; omega

theorem buyerIndex_inj : Function.Injective buyerIndex := by
  intro a b h; unfold buyerIndex at h; omega

/-- Support package shape: Supports old B (old B) and
Below rank P B -> Q P B, all predicates explicit. -/
structure SupportPackage (Supports : ℕ → ℕ → Prop)
    (Below Q : ℕ → ℕ → Prop) (oldB P B : ℕ) : Prop where
  supports : Supports oldB oldB
  below_q : Below P B → Q P B

theorem q_of_below {Supports Below Q : ℕ → ℕ → Prop} {oldB P B : ℕ}
    (h : SupportPackage Supports Below Q oldB P B)
    (hb : Below P B) : Q P B := h.below_q hb

/-- Licence binding shape: 205 licences each implying payment
(explicit), hence every licensed request is paid. -/
theorem all_paid_of_licences {Licensed Paid : ℕ → Prop}
    (hbind : ∀ i : ℕ, i < 205 → Licensed i → Paid i)
    {i : ℕ} (hi : i < 205) (hl : Licensed i) : Paid i :=
  hbind i hi hl

/-- Caveat shape: multiple paid requests justify support under
Below, but do not by themselves imply a single PaidCrossed
receipt — that implication needs an extra hypothesis. -/
theorem paidCrossed_needs_extra {PaidRequests PaidCrossed : Prop}
    (hextra : PaidRequests → PaidCrossed) (h : PaidRequests) :
    PaidCrossed := hextra h

/-- OffH2 elimination shape: pointwise support for every w
eliminates the chart (explicit elimination hypothesis). -/
theorem offH2_eliminated {SupportAt : ℕ → Prop} {Eliminated : Prop}
    (hsupp : ∀ w : ℕ, SupportAt w)
    (helim : (∀ w : ℕ, SupportAt w) → Eliminated) :
    Eliminated := helim hsupp

end CollatzConjecture.Clock38SupportCertificateCore
