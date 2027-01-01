import Mathlib

/-!
[lean-b] Affine-family envelope companion to QBBaMonotonicityEnvelope
(lean-d2d3e9424f76).  A finite family of affine profiles
`x ↦ a i * x + b i` with `a i > 0` (the `alpha`/`beta` pairs of
the Ba trajectories): the finite max is monotone (strictly, when
the max is attained and slopes are positive) in the common initial
value `x`, and `max ≤ T` iff `x` is at most every profile's
critical value `(T - b i) / a i`.  Abstract only; no Ba
quantisation, no concrete Q(B) identification.
-/

namespace CollatzConjecture.QBAffineFamilyEnvelope

/-- Finite max of affine profiles with positive slopes is monotone
in the common initial value. -/
theorem max_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i) {x y : ℚ} (hxy : x ≤ y) :
    s.sup' hs (fun i => a i * x + b i)
      ≤ s.sup' hs (fun i => a i * y + b i) := by
  apply Finset.sup'_le
  intro i hi
  refine le_trans ?_ (Finset.le_sup' (fun i => a i * y + b i) hi)
  have h : a i * x ≤ a i * y :=
    mul_le_mul_of_nonneg_left hxy (le_of_lt (ha i hi))
  linarith

/-- Strict version: positive slopes and `x < y` give a strictly
smaller finite max (the max is attained). -/
theorem max_strict {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i) {x y : ℚ} (hxy : x < y) :
    s.sup' hs (fun i => a i * x + b i)
      < s.sup' hs (fun i => a i * y + b i) := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_mem_eq_sup' hs (fun i => a i * x + b i)
  rw [hmax]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => a i * y + b i) hi)
  have h : a i * x < a i * y := mul_lt_mul_of_pos_left hxy (ha i hi)
  linarith

/-- Critical envelope: the finite max is at most `T` iff the
initial value is at most every profile's critical value. -/
theorem max_le_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i) {x T : ℚ} :
    s.sup' hs (fun i => a i * x + b i) ≤ T
      ↔ ∀ i ∈ s, x ≤ (T - b i) / a i := by
  constructor
  · intro h i hi
    have hle : a i * x + b i ≤ T :=
      le_trans (Finset.le_sup' (fun i => a i * x + b i) hi) h
    rw [le_div_iff₀ (ha i hi)]
    have hcomm : a i * x = x * a i := mul_comm _ _
    linarith
  · intro h
    apply Finset.sup'_le
    intro i hi
    have hi' := h i hi
    rw [le_div_iff₀ (ha i hi)] at hi'
    have hcomm : a i * x = x * a i := mul_comm _ _
    linarith

/-- One profile exceeding its critical value already pushes the
finite max above `T`. -/
theorem lt_max_of_crit_lt {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℚ} (ha : ∀ i ∈ s, 0 < a i) {x T : ℚ}
    {i : ι} (hi : i ∈ s) (hcrit : (T - b i) / a i < x) :
    T < s.sup' hs (fun i => a i * x + b i) := by
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => a i * x + b i) hi)
  rw [div_lt_iff₀ (ha i hi)] at hcrit
  have hcomm : a i * x = x * a i := mul_comm _ _
  linarith

end CollatzConjecture.QBAffineFamilyEnvelope
