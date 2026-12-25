import Collatz.Community.Ledger.EvenCoverActualParent
import Collatz.Ledger.MixedResiduesMore

/-!
# Small-label lifts to whole dyadic cofactor cylinders (lean-758f07af75c4)

Generalizes the literal receipts `Remaining729AnchorCash.live` / `original` (@kelvinleung): one finite
real shortcut trace `shortcutStep^[i] x₀ = y₀` plus two separated inequalities, a base inequality
`cost * y₀ ≤ w₀` and a slope inequality `cost * (shortcutSlope i x₀ * d) ≤ wₛ`, pay the label
`P x ↔ P 1` on the entire dyadic cylinder `x = x₀ + 2^i * (d*q)`, for every `q`, at the actual
`EvenCoverActualParent.W` and `EvenCoverActualParent.cost`, whenever the caller's wallet satisfies
`w₀ + wₛ*q ≤ W (B q)`. Two such endpoints at the same caller give the comparison `P a ↔ P b`.

* `cutoff_iff`: over `ℕ`, `(∀ q, a + b*q ≤ c + d*q) ↔ a ≤ c ∧ b ≤ d`, so the base/slope split is exact;
* `trace_affine`: the trace on the cylinder is `y₀ + shortcutSlope i x₀ * (d*q)` (landed
  `shortcutIterate_add_pow`);
* `cylinder_cutoff_iff`: the small-label cutoff holds on the whole cylinder iff base and slope hold;
* `endpoint`, `comparison`: the payments at an arbitrary caller family `B` with the original `W`;
* `endpoint_fee`, `comparison_fee`: the same with the exact original fee `W (B q) = 81000 * B q` on an
  affine caller `B q = B₀ + Bₛ*q` (as `MersenneAdjacentPrice.exact_fee` supplies), wallet `81000*B₀`, `81000*Bₛ`.

Nothing here discharges a callback by itself: it turns explicit finite returns into payments on unbounded
cofactor progressions. The traces, the fee identity and the Below hypothesis remain inputs.
Dry run: check 1a20063c.
-/

namespace CollatzConjecture.SmallLabelCylinderLift
open Function
open EvenCoverActualParent (W cost small_label)

private theorem lab {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (inv x).trans (ih _)

/-- Separated base and slope inequalities are exactly a uniform affine cutoff over `ℕ`. -/
theorem cutoff_iff {a b c d : ℕ} : (∀ q : ℕ, a + b*q ≤ c + d*q) ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    by_contra hb
    push_neg at hb
    have big := h (a + c + 1)
    have prod : (d+1)*(a+c+1) ≤ b*(a+c+1) := Nat.mul_le_mul (Nat.succ_le_of_lt hb) (le_refl _)
    nlinarith
  · rintro ⟨h1, h2⟩ q
    have := Nat.mul_le_mul h2 (le_refl q)
    linarith

/-- The trace of length `i` on the dyadic cylinder of `x₀` is affine in the cofactor. -/
theorem trace_affine (x₀ i d q : ℕ) :
    shortcutStep^[i] (x₀ + 2^i*(d*q)) = shortcutStep^[i] x₀ + shortcutSlope i x₀ * d * q := by
  rw [shortcutIterate_add_pow]; ring

/-- The original small-label cutoff on the whole cylinder is equivalent to the separated base and slope
inequalities. -/
theorem cylinder_cutoff_iff (x₀ i d w₀ wₛ : ℕ) :
    (∀ q, cost * shortcutStep^[i] (x₀ + 2^i*(d*q)) ≤ w₀ + wₛ*q) ↔
      cost * shortcutStep^[i] x₀ ≤ w₀ ∧ cost * (shortcutSlope i x₀ * d) ≤ wₛ := by
  have e (q : ℕ) : cost * shortcutStep^[i] (x₀ + 2^i*(d*q)) =
      cost * shortcutStep^[i] x₀ + cost * (shortcutSlope i x₀ * d) * q := by
    rw [trace_affine]; ring
  simp only [e]
  exact cutoff_iff

/-- One endpoint: a finite trace and the two separated inequalities pay `P x ↔ P 1` on the whole dyadic
cylinder at the original `W`, for any caller family whose wallet dominates `w₀ + wₛ*q`. -/
theorem endpoint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ → ℕ} {x₀ i d w₀ wₛ : ℕ}
    (pos : 0 < shortcutStep^[i] x₀)
    (base : cost * shortcutStep^[i] x₀ ≤ w₀)
    (slope : cost * (shortcutSlope i x₀ * d) ≤ wₛ)
    (wallet : ∀ q, w₀ + wₛ*q ≤ W (B q))
    (q : ℕ) (below : TriplingAgreementBelowWith W P (B q)) :
    P (x₀ + 2^i*(d*q)) ↔ P 1 := by
  refine (lab inv i _).trans ?_
  apply small_label inv below
  · rw [trace_affine]; omega
  · exact ((cylinder_cutoff_iff x₀ i d w₀ wₛ).2 ⟨base, slope⟩ q).trans (wallet q)

/-- Two endpoints at the same caller: the payable original comparison on the matching cylinders. -/
theorem comparison {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ → ℕ} {x₀ i d z₀ j e w₀ wₛ : ℕ}
    (posx : 0 < shortcutStep^[i] x₀)
    (basex : cost * shortcutStep^[i] x₀ ≤ w₀)
    (slopex : cost * (shortcutSlope i x₀ * d) ≤ wₛ)
    (posz : 0 < shortcutStep^[j] z₀)
    (basez : cost * shortcutStep^[j] z₀ ≤ w₀)
    (slopez : cost * (shortcutSlope j z₀ * e) ≤ wₛ)
    (wallet : ∀ q, w₀ + wₛ*q ≤ W (B q))
    (q : ℕ) (below : TriplingAgreementBelowWith W P (B q)) :
    P (x₀ + 2^i*(d*q)) ↔ P (z₀ + 2^j*(e*q)) :=
  (endpoint inv posx basex slopex wallet q below).trans
    (endpoint inv posz basez slopez wallet q below).symm

/-- The exact original fee on an affine caller family supplies the wallet. -/
theorem wallet_of_fee {B : ℕ → ℕ} {B₀ Bₛ : ℕ} (shape : ∀ q, B q = B₀ + Bₛ*q)
    (fee : ∀ q, W (B q) = 81000 * B q) (q : ℕ) :
    81000*B₀ + 81000*Bₛ*q ≤ W (B q) := by
  rw [fee, shape]; apply le_of_eq; ring

/-- `endpoint` at the exact original fee `W (B q) = 81000 * B q` of an affine caller. -/
theorem endpoint_fee {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ → ℕ} {B₀ Bₛ x₀ i d : ℕ} (shape : ∀ q, B q = B₀ + Bₛ*q)
    (fee : ∀ q, W (B q) = 81000 * B q)
    (pos : 0 < shortcutStep^[i] x₀)
    (base : cost * shortcutStep^[i] x₀ ≤ 81000*B₀)
    (slope : cost * (shortcutSlope i x₀ * d) ≤ 81000*Bₛ)
    (q : ℕ) (below : TriplingAgreementBelowWith W P (B q)) :
    P (x₀ + 2^i*(d*q)) ↔ P 1 :=
  endpoint inv pos base slope (wallet_of_fee shape fee) q below

/-- `comparison` at the exact original fee of an affine caller. -/
theorem comparison_fee {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ → ℕ} {B₀ Bₛ x₀ i d z₀ j e : ℕ} (shape : ∀ q, B q = B₀ + Bₛ*q)
    (fee : ∀ q, W (B q) = 81000 * B q)
    (posx : 0 < shortcutStep^[i] x₀)
    (basex : cost * shortcutStep^[i] x₀ ≤ 81000*B₀)
    (slopex : cost * (shortcutSlope i x₀ * d) ≤ 81000*Bₛ)
    (posz : 0 < shortcutStep^[j] z₀)
    (basez : cost * shortcutStep^[j] z₀ ≤ 81000*B₀)
    (slopez : cost * (shortcutSlope j z₀ * e) ≤ 81000*Bₛ)
    (q : ℕ) (below : TriplingAgreementBelowWith W P (B q)) :
    P (x₀ + 2^i*(d*q)) ↔ P (z₀ + 2^j*(e*q)) :=
  comparison inv posx basex slopex posz basez slopez (wallet_of_fee shape fee) q below

#print axioms cutoff_iff
#print axioms cylinder_cutoff_iff
#print axioms endpoint
#print axioms comparison
#print axioms endpoint_fee
#print axioms comparison_fee
end CollatzConjecture.SmallLabelCylinderLift
