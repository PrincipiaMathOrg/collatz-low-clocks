import Mathlib.Tactic

/- Exact equation core for part `lean-5cebf39a9565`.
Crossed affine contacts with slope offset `2^L` and signed
intercept equation `Db - 2^L * Da = 3^oa * E`. This proves the
criterion/divisibility/uniqueness interface only; which actual
contacts satisfy it, and the descending-comparison implication,
remain external. -/
namespace CrossedContactIntercept

variable {L oa : ℕ} {Da Db E Da' Db' E' : ℤ}

/-- Signed intercept criterion for crossed affine contacts. -/
def Criterion (L oa : ℕ) (Da Db E : ℤ) : Prop :=
  Db - 2 ^ L * Da = 3 ^ oa * E

/-- Solved intercept form. -/
theorem db_eq (h : Criterion L oa Da Db E) :
    Db = 2 ^ L * Da + 3 ^ oa * E := by
  unfold Criterion at h
  linarith

/-- Existence of the signed error `E` is exactly divisibility of
the intercept difference by `3^oa`. -/
theorem exists_criterion_iff :
    (∃ E, Criterion L oa Da Db E) ↔ 3 ^ oa ∣ Db - 2 ^ L * Da := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E, h⟩
  · rintro ⟨E, h⟩
    exact ⟨E, h⟩

/-- The signed error is unique when it exists. -/
theorem e_unique (h : Criterion L oa Da Db E)
    (h' : Criterion L oa Da Db E') : E = E' := by
  unfold Criterion at h h'
  have hpow : (3 : ℤ) ^ oa ≠ 0 := pow_ne_zero _ (by norm_num)
  have : 3 ^ oa * E = 3 ^ oa * E' := by linarith
  exact mul_left_cancel₀ hpow this

/-- Congruence form: `Db ≡ 2^L * Da (mod 3^oa)`. -/
theorem db_modEq (h : Criterion L oa Da Db E) :
    Db ≡ 2 ^ L * Da [ZMOD 3 ^ oa] := by
  unfold Criterion at h
  rw [Int.modEq_iff_dvd]
  exact ⟨-E, by linarith⟩

/-- Zero-error case: exact intercept matching. -/
theorem criterion_zero_iff :
    Criterion L oa Da Db 0 ↔ Db = 2 ^ L * Da := by
  unfold Criterion
  simp
  constructor <;> intro h <;> linarith

/-- Slope-offset difference form: changing `Da` by `d` while
keeping the same `E` changes `Db` by exactly `2^L * d`. -/
theorem db_sub_of_da_sub (h : Criterion L oa Da Db E)
    (h' : Criterion L oa Da' Db' E) :
    Db - Db' = 2 ^ L * (Da - Da') := by
  unfold Criterion at h h'
  linarith

/-- Sign control: if `Da ≥ 0` and `E ≥ 0` then `Db ≥ 0`; the
crossed intercept cannot flip sign under those hypotheses. -/
theorem db_nonneg (h : Criterion L oa Da Db E)
    (hDa : 0 ≤ Da) (hE : 0 ≤ E) : 0 ≤ Db := by
  rw [db_eq h]
  positivity

#print axioms exists_criterion_iff
#print axioms e_unique
#print axioms db_modEq

end CrossedContactIntercept
