import Mathlib

/-!
[lean-h] Prep draft for lean-d614cc3577f7 (abstract top-merge).
NOT submitted: stage82 land check in flight, queue discipline.
Lemma A in divisibility form (equivalent content of v2-forcing once the
caller supplies: 2^v ∣ a*c+b, ¬ 2^(v+1) ∣ a*c+b, and
2^(v+1) ∣ a*(bd-c), the last from bd ≡ c [ZMOD 2^T] with v < v2(a)+T).
Lemma B: deterministic peel propagation from a merged level, and word
equality when the word is a function of the terminal peel value.
Caller obligations remain: LTE/tower identities, oddpart merge at the
merged level (denominator ratio a power of 2), and the 42 mod-1024
class instantiations (772 and 464 excluded). mu/Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeAbstract

/-- Lemma A (v2-forcing, divisibility form): perturbing `c` to `bd` by a
multiple whose `a`-multiple is divisible by `2^(v+1)` does not change the
exact power of 2 dividing `a*c+b`. -/
theorem v2_forcing {a b bd c : ℤ} {v : ℕ}
    (hdvd : (2 : ℤ) ^ v ∣ a * c + b)
    (hnot : ¬ (2 : ℤ) ^ (v + 1) ∣ a * c + b)
    (hpert : (2 : ℤ) ^ (v + 1) ∣ a * (bd - c)) :
    (2 : ℤ) ^ v ∣ a * bd + b ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ a * bd + b := by
  have hsum : a * bd + b = (a * c + b) + a * (bd - c) := by ring
  have hv1 : (2 : ℤ) ^ v ∣ (2 : ℤ) ^ (v + 1) := ⟨2, pow_succ 2 v⟩
  constructor
  · rw [hsum]
    exact dvd_add hdvd (dvd_trans hv1 hpert)
  · intro h
    apply hnot
    have : (2 : ℤ) ^ (v + 1) ∣ (a * bd + b) - a * (bd - c) :=
      dvd_sub h hpert
    have heq : (a * bd + b) - a * (bd - c) = a * c + b := by ring
    rwa [heq] at this

/-- Corollary form: the perturbation hypothesis follows from a congruence
`bd ≡ c [ZMOD 2^T]` together with `2^(v+1) ∣ a * 2^T` (i.e. the caller-side
inequality `v < v2(a) + T` in divisibility form). -/
theorem v2_forcing_of_congr {a b bd c : ℤ} {v T : ℕ}
    (hdvd : (2 : ℤ) ^ v ∣ a * c + b)
    (hnot : ¬ (2 : ℤ) ^ (v + 1) ∣ a * c + b)
    (hcong : bd ≡ c [ZMOD (2 : ℤ) ^ T])
    (hscale : (2 : ℤ) ^ (v + 1) ∣ a * (2 : ℤ) ^ T) :
    (2 : ℤ) ^ v ∣ a * bd + b ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ a * bd + b := by
  apply v2_forcing hdvd hnot
  -- Int.modEq_iff_dvd : bd ≡ c [ZMOD 2^T] ↔ (2^T) ∣ c - bd
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hcong
  have hdiff : bd - c = -((2 : ℤ) ^ T * u) := by linarith [hu]
  rw [hdiff]
  have : a * -((2 : ℤ) ^ T * u) = -((a * (2 : ℤ) ^ T) * u) := by ring
  rw [this]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hscale u)

/-- Lemma B (peel propagation): a deterministic peel step iterated from
equal merged values stays equal at every lower level. -/
theorem peel_propagates {α : Type*} (peel : α → α) {x y : α} (h : x = y)
    (n : ℕ) : peel^[n] x = peel^[n] y := by
  rw [h]

/-- Lemma B corollary: if the word is determined by the terminal peel
value, merged towers give equal words. -/
theorem word_eq_of_merged {α β : Type*} (peel : α → α) (word : α → β)
    {x y : α} (h : x = y) (n : ℕ) :
    word (peel^[n] x) = word (peel^[n] y) := by
  rw [peel_propagates peel h n]

/-- Two-sided merge: both towers equal a common merged value implies all
lower peel values and words agree. -/
theorem merge_two_sided {α β : Type*} (peel : α → α) (word : α → β)
    {x y z : α} (hx : x = z) (hy : y = z) (n : ℕ) :
    peel^[n] x = peel^[n] y ∧ word (peel^[n] x) = word (peel^[n] y) :=
  ⟨peel_propagates peel (hx.trans hy.symm) n,
   word_eq_of_merged peel word (hx.trans hy.symm) n⟩

end CollatzConjecture.TopMergeAbstract
