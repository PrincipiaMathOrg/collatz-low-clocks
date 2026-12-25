import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche16TemplateCore

/- Tranche-16 template arithmetic core for
lean-d6d6875f0782 (note n-52dcab3750): two R6
templates, affine y -> 1+729y, period exponents
[10,1] and [8,1].
Exact-verified: 2^10*3 = 3072, 2^8*3 = 768,
both divide L = 746496 (quotients 243 and 972).
Proved: those identities, affine fixed-point-free
for y >= 0, invariance under the smaller period
implies invariance under L.
NOT proved here: template sequences, validity
exactly as stated, affine on validity domains.
Collatz is not proved. -/

theorem period₁ : 2 ^ 10 * 3 ^ 1 = 3072 := by norm_num

theorem period₂ : 2 ^ 8 * 3 ^ 1 = 768 := by norm_num

theorem dvd₁ : 3072 ∣ 746496 := by norm_num

theorem dvd₂ : 768 ∣ 746496 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

theorem invariance_lift {P : ℤ → Prop} {p q : ℕ}
    (h : ∀ y, P y ↔ P (y + p)) (hq : q = p * 243) (y : ℤ) :
    P y ↔ P (y + q) := by
  have step : ∀ n : ℕ, P y ↔ P (y + p * n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := h (y + p * k)
      have h2 : y + p * (k + 1 : ℕ) = (y + p * k) + p := by
        push_cast; ring
      rw [h2]; exact ih.trans h1
  rw [hq]; exact step 243

end CollatzConjecture.Tranche16TemplateCore
