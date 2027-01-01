import Collatz.Community.Ledger.Row314Ray29Ordinary

namespace CollatzConjecture.Row314Ray29FiniteCut
open Function Row314Ray29Ordinary

def small (t : ℕ) := 36609460927 + 21743271936*t

/-- One positive representative for every lower arm, using ordinary iterates only. -/
theorem contact (t : ℕ) : shortcutStep^[21] (small t) = shortcutStep^[17] (ray29 t) := by
  have a : small t = 36609460927 + 2^21*(10368*t) := by unfold small; norm_num; omega
  have b : ray29 t = 5004055690642 + 2^17*(22674816*t) := by unfold ray29; norm_num; omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow]
  have a0 : shortcutStep^[21] 36609460927 = 751455903314 := by decide +kernel
  have b0 : shortcutStep^[17] 5004055690642 = 751455903314 := by decide +kernel
  have sa : shortcutSlope 21 36609460927 * 10368 = 446308403328 := by decide +kernel
  have sb : shortcutSlope 17 5004055690642 * 22674816 = 446308403328 := by decide +kernel
  rw [a0,b0,← Nat.mul_assoc,← Nat.mul_assoc,sa,sb]

private theorem travel {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (n h : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

/-- The published numerical verification can be supplied as an explicit separate premise. -/
theorem initial_segment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (verified : ∀ n, 0<n → n<2^71 → P n)
    {t : ℕ} (ht : t<108593741014) : P (ray29 t) := by
  apply (travel inv _ 17).mpr
  rw [← contact t]
  apply (travel inv _ 21).mp
  apply verified
  · unfold small; omega
  · unfold small; omega

/-- A bound on the first failing index suffices even without a bound on any clock. -/
theorem sufficient {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (verified : ∀ n, 0<n → n<2^71 → P n)
    (cut : ∀ t, (∀ i<t, P (ray29 i)) → ¬ P (ray29 t) → t<108593741014) :
    ∀ n, 0<n → P n := by
  apply (ray29_iff P inv).mp
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra missing
    exact missing (initial_segment inv verified (cut t ih missing))

#print axioms contact
#print axioms initial_segment
#print axioms sufficient
end CollatzConjecture.Row314Ray29FiniteCut
