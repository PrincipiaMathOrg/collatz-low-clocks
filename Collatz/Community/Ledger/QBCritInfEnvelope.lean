import Mathlib

/-!
[lean-b] Critical-value infimum envelope, companion to
QBAffineFamilyEnvelope / QBBaMonotonicityEnvelope (lean-d2d3e9424f76).
For a finite affine family with positive slopes, the single
critical initial value is the infimum of the per-profile critical
values: `x ≤ inf' crit` iff every profile ends at most `T`.
Abstract only; no Ba quantisation.
-/

namespace CollatzConjecture.QBCritInfEnvelope

theorem le_inf_crit_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℚ} {x T : ℚ} :
    x ≤ s.inf' hs (fun i => (T - b i) / a i)
      ↔ ∀ i ∈ s, x ≤ (T - b i) / a i := by
  constructor
  · intro h i hi
    exact le_trans h (Finset.inf'_le (fun i => (T - b i) / a i) hi)
  · intro h
    exact Finset.le_inf' hs _ h

theorem sup_le_of_le_inf_crit {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i)
    {x T : ℚ} (h : x ≤ s.inf' hs (fun i => (T - b i) / a i)) :
    s.sup' hs (fun i => a i * x + b i) ≤ T := by
  apply Finset.sup'_le
  intro i hi
  have hi' : x ≤ (T - b i) / a i :=
    le_trans h (Finset.inf'_le (fun i => (T - b i) / a i) hi)
  rw [le_div_iff₀ (ha i hi)] at hi'
  have hcomm : a i * x = x * a i := mul_comm _ _
  linarith

theorem le_inf_crit_of_sup_le {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i)
    {x T : ℚ} (h : s.sup' hs (fun i => a i * x + b i) ≤ T) :
    x ≤ s.inf' hs (fun i => (T - b i) / a i) := by
  apply Finset.le_inf'
  intro i hi
  have hle : a i * x + b i ≤ T :=
    le_trans (Finset.le_sup' (fun i => a i * x + b i) hi) h
  rw [le_div_iff₀ (ha i hi)]
  have hcomm : a i * x = x * a i := mul_comm _ _
  linarith

end CollatzConjecture.QBCritInfEnvelope
