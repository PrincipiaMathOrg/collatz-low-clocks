import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! The original q12217 source survives its whole bit horizon.

A source `N` with `2187*N + 17803 = 2^(H+9)*M` is the signed centre `-17803/2187` plus the
correction `2^(H+9)*M/2187`. The file follows the pair (numerator of the centre, coefficient
of the correction) as a plain function `next` on `ℕ × ℕ`. As long as a factor two is left
in the correction, the parity of the true iterate is the parity of the numerator. The pair
is periodic with period 11 from clock 12, and each lap multiplies the coefficient by 2187
while the clock contributes 2048. The comparison `N ≤ shortcutStep^[i] N` then holds at
every clock `i ≤ H+9`, which includes clock zero and the last clock of `drops`.

This is the source guard only. The buyer, its price and its two contacts are not here.
-/

namespace CollatzConjecture.OneFamilySparse12217SourceHorizon
open TriplingOneFamilySparseRequests

/-- One step of the signed centre `-p/2187` together with the coefficient of the correction. -/
def next (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 % 2 = 0 then (s.1 / 2, s.2) else ((3 * s.1 - 2187) / 2, 3 * s.2)

/-- The centre `-17803/2187` with coefficient one. -/
def start : ℕ × ℕ := (17803, 1)

theorem next_mul (c p a : ℕ) : next (p, c * a) = ((next (p, a)).1, c * (next (p, a)).2) := by
  unfold next
  split_ifs
  · rfl
  · exact Prod.ext rfl (Nat.mul_left_comm 3 c a)

theorem iterate_mul (c : ℕ) : ∀ k p a,
    next^[k] (p, c * a) = ((next^[k] (p, a)).1, c * (next^[k] (p, a)).2)
  | 0, _, _ => rfl
  | k+1, p, a => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, next_mul]
      exact iterate_mul c k _ _

/-- One true step: the parity of `x` is the parity of `p`. -/
theorem step (x p a B : ℕ) (h : 2187 * x + p = 2 * (a * B)) (big : 729 ≤ p) :
    2187 * shortcutStep x + (next (p, a)).1 = (next (p, a)).2 * B := by
  unfold shortcutStep next
  by_cases hp : p % 2 = 0
  · have hx : Even x := Nat.even_iff.mpr (by omega)
    rw [ite_eq_left hp, ite_eq_left hx]
    show 2187 * (x / 2) + p / 2 = a * B
    generalize a * B = C at h ⊢
    omega
  · have hx : ¬ Even x := fun e => by have := Nat.even_iff.mp e; omega
    rw [ite_eq_right hp, ite_eq_right hx]
    show 2187 * ((3 * x + 1) / 2) + (3 * p - 2187) / 2 = 3 * a * B
    rw [Nat.mul_assoc 3 a B]
    generalize a * B = C at h ⊢
    omega

/-- The true iterate is the centre plus the correction while a factor two remains. -/
theorem track (M : ℕ) : ∀ i e x s, 2187 * x + s.1 = s.2 * (2 ^ (i + e) * M) →
    (∀ j < i, 729 ≤ (next^[j] s).1) →
    2187 * shortcutStep^[i] x + (next^[i] s).1 = (next^[i] s).2 * (2 ^ e * M)
  | 0, e, x, s, h, _ => by simpa using h
  | i+1, e, x, (p, a), h, good => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      refine track M i e _ _ ?_ fun j hj => ?_
      · have pw : a * (2 ^ (i + 1 + e) * M) = 2 * (a * (2 ^ (i + e) * M)) := by
          rw [show i + 1 + e = (i + e) + 1 by omega, pow_succ]; ring
        exact step x p a _ (h.trans pw) (good 0 (Nat.succ_pos i))
      · have := good (j + 1) (Nat.succ_lt_succ hj)
        rwa [Function.iterate_succ_apply] at this

/-- Bounds on the centre and, from clock one, on the coefficient. -/
def Fine (i : ℕ) : Prop :=
  729 ≤ (next^[i] start).1 ∧ (next^[i] start).1 ≤ 402408 ∧
    (1 ≤ i → 3 * 2 ^ i ≤ 2 * (next^[i] start).2)

instance (i : ℕ) : Decidable (Fine i) := by unfold Fine; infer_instance

theorem early : ∀ i < 23, Fine i := by decide

theorem enter : next^[12] start = (74358, 19683) := by decide

theorem lap : next^[11] (74358, 1) = (74358, 2187) := by decide

/-- From clock twelve on, eleven more steps return the centre and multiply the coefficient. -/
theorem period (m : ℕ) :
    next^[m + 12 + 11] start = ((next^[m + 12] start).1, 2187 * (next^[m + 12] start).2) := by
  have one : next^[m + 12] start = next^[m] (74358, 19683 * 1) := by
    rw [Function.iterate_add_apply, enter]
  have two : next^[m + 12 + 11] start = next^[m] (74358, (2187 * 19683) * 1) := by
    rw [show m + 12 + 11 = m + (11 + 12) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, enter, show (74358, 19683) = (74358, 19683 * 1) by rfl,
      iterate_mul, lap]
    norm_num
  rw [one, two, iterate_mul, iterate_mul]
  exact Prod.ext rfl (Nat.mul_assoc 2187 19683 _)

theorem fine : ∀ i, Fine i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases small : i < 23
    · exact early i small
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 12 + 11 := ⟨i - 23, by omega⟩
      obtain ⟨lo, hi, ratio⟩ := ih (m + 12) (by omega)
      have ratio := ratio (by omega)
      rw [Fine, period]
      refine ⟨lo, hi, fun _ => ?_⟩
      have pw : 2 ^ (m + 12 + 11) = 2 ^ (m + 12) * 2048 := by rw [pow_add]; norm_num
      show 3 * 2 ^ (m + 12 + 11) ≤ 2 * (2187 * (next^[m + 12] start).2)
      omega

theorem drops_false (n : ℕ) : ∀ f x, (∀ i ≤ f, n ≤ shortcutStep^[i] x) → drops n f x = false
  | 0, x, h => by
      have := h 0 (Nat.le_refl 0)
      simp only [Function.iterate_zero, id_eq] at this
      simp only [drops, decide_eq_false_iff_not]
      omega
  | f+1, x, h => by
      have zero := h 0 (Nat.zero_le _)
      simp only [Function.iterate_zero, id_eq] at zero
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨by omega, drops_false n f _ fun i hi => ?_⟩
      have := h (i + 1) (Nat.succ_le_succ hi)
      rwa [Function.iterate_succ_apply] at this

/-- The comparison at one clock inside the horizon. -/
theorem above (H M N : ℕ) (hH : 128 ≤ H) (hM : 1 ≤ M)
    (eqn : 2187 * N + 17803 = 2 ^ (H + 9) * M) (i : ℕ) (hi : i ≤ H + 9) :
    N ≤ shortcutStep^[i] N := by
  obtain ⟨e, he⟩ : ∃ e, H + 9 = i + e := ⟨H + 9 - i, by omega⟩
  rw [he] at eqn
  have main := track M i e N start (by simpa [start] using eqn) fun j _ => (fine j).1
  obtain ⟨_, hi', ratio⟩ := fine i
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · exact Nat.le_refl _
  have ratio := Nat.mul_le_mul_right (2 ^ e * M) (ratio pos)
  have split : 2 ^ (i + e) * M = 2 ^ i * (2 ^ e * M) := by rw [pow_add]; ring
  have large : 2 ^ 20 ≤ 2 ^ (i + e) * M :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ hM)
  have r3 : 3 * 2 ^ i * (2 ^ e * M) = 3 * (2 ^ i * (2 ^ e * M)) := Nat.mul_assoc _ _ _
  have r2 : 2 * (next^[i] start).2 * (2 ^ e * M) = 2 * ((next^[i] start).2 * (2 ^ e * M)) :=
    Nat.mul_assoc _ _ _
  rw [r3, r2, ← split] at ratio
  rw [split] at eqn large
  rw [split] at ratio
  generalize (next^[i] start).2 * (2 ^ e * M) = Y at main ratio
  generalize 2 ^ i * (2 ^ e * M) = K at eqn large ratio
  generalize (next^[i] start).1 = p at main hi'
  norm_num at large
  omega

/-- The original executable source guard is false through the whole horizon. -/
theorem survives (H M N : ℕ) (hH : 128 ≤ H)
    (hM : 1 ≤ M) (cap : M ≤ 2187)
    (eqn : 2187*N + 17803 = 2^(H+9)*M) :
    drops N (Nat.size N) N = false := by
  have size : Nat.size N ≤ H + 9 := by
    rw [Nat.size_le]
    have bound := Nat.mul_le_mul_left (2 ^ (H + 9)) cap
    generalize 2 ^ (H + 9) * M = K at eqn bound
    omega
  exact drops_false N _ N fun i hi => above H M N hH hM eqn i (le_trans hi size)

end CollatzConjecture.OneFamilySparse12217SourceHorizon

#print axioms CollatzConjecture.OneFamilySparse12217SourceHorizon.survives
#print axioms CollatzConjecture.OneFamilySparse12217SourceHorizon.fine
#print axioms CollatzConjecture.OneFamilySparse12217SourceHorizon.track
#print axioms CollatzConjecture.OneFamilySparse12217SourceHorizon.drops_false
