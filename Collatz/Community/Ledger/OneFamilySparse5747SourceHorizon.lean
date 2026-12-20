import Mathlib.Data.Nat.Size
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! Original request 5747. The signed source numerator, finite prefix and cycle here use
the proof pattern of OneFamilySparse12217SourceHorizon on this distinct true source. -/

namespace CollatzConjecture.OneFamilySparse5747SourceHorizon
open TriplingOneFamilySparseRequests

/-- One step of the signed centre `-p/14348907` together with the coefficient of the correction. -/
def next (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 % 2 = 0 then (s.1 / 2, s.2) else ((3 * s.1 - 14348907) / 2, 3 * s.2)

/-- The centre `-126481675/14348907` with coefficient one. -/
def start : ℕ × ℕ := (126481675, 1)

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
theorem step (x p a B : ℕ) (h : 14348907 * x + p = 2 * (a * B)) (big : 4782969 ≤ p) :
    14348907 * shortcutStep x + (next (p, a)).1 = (next (p, a)).2 * B := by
  have parity : (x % 2 + p % 2) % 2 = 0 := by
    have e := congrArg (fun z : ℕ => z % 2) h
    change (14348907*x+p)%2 = (2*(a*B))%2 at e
    rw [Nat.add_mod, Nat.mul_mod 14348907 x, Nat.mul_mod 2 (a*B)] at e
    simpa using e
  unfold shortcutStep next
  by_cases hp : p % 2 = 0
  · have hx0 : x%2=0 := by clear h; omega
    have hx := Nat.even_iff.mpr hx0
    rw [ite_eq_left hp, ite_eq_left hx]
    show 14348907 * (x / 2) + p / 2 = a * B
    generalize a * B = C at h ⊢
    have e1 : x=2*(x/2) := by clear h; omega
    have e2 : p=2*(p/2) := by clear h; omega
    rw [e1,e2] at h
    omega
  · have hx1 : x%2=1 := by clear h; omega
    have hx : ¬ Even x := fun e => by have g := Nat.even_iff.mp e; omega
    rw [ite_eq_right hp, ite_eq_right hx]
    show 14348907 * ((3 * x + 1) / 2) + (3 * p - 14348907) / 2 = 3 * a * B
    rw [Nat.mul_assoc 3 a B]
    generalize a * B = C at h ⊢
    have e1 : x=2*(x/2)+1 := by clear h; omega
    have a1 : (3*x+1)/2=3*(x/2)+2 := by clear h; omega
    have a2 : 2*((3*p-14348907)/2)+14348907=3*p := by clear h; omega
    rw [e1] at h
    rw [a1]
    omega

theorem track (M : ℕ) : ∀ i e x s, 14348907 * x + s.1 = s.2 * (2 ^ (i + e) * M) →
    (∀ j < i, 4782969 ≤ (next^[j] s).1) →
    14348907 * shortcutStep^[i] x + (next^[i] s).1 = (next^[i] s).2 * (2 ^ e * M)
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
  4782969 ≤ (next^[i] start).1 ∧ (next^[i] start).1 ≤ 3501133308 ∧
    (1 ≤ i → 3 * 2 ^ i ≤ 2 * (next^[i] start).2)

instance (i : ℕ) : Decidable (Fine i) := by unfold Fine; infer_instance

theorem early : ∀ i < 38, Fine i := by decide

theorem enter : next^[27] start = (875283327, 1162261467) := by decide

theorem lap : next^[11] (875283327, 1) = (875283327, 2187) := by decide

/-- From clock twenty-seven on, eleven more steps return the centre and multiply the coefficient. -/
theorem period (m : ℕ) :
    next^[m + 27 + 11] start = ((next^[m + 27] start).1, 2187 * (next^[m + 27] start).2) := by
  have one : next^[m + 27] start = next^[m] (875283327, 1162261467 * 1) := by
    rw [Function.iterate_add_apply, enter]
  have two : next^[m + 27 + 11] start = next^[m] (875283327, (2187 * 1162261467) * 1) := by
    rw [show m + 27 + 11 = m + (11 + 27) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, enter, show (875283327, 1162261467) = (875283327, 1162261467 * 1) by rfl,
      iterate_mul, lap]
    norm_num
  rw [one, two, iterate_mul, iterate_mul]
  exact Prod.ext rfl (Nat.mul_assoc 2187 1162261467 _)

theorem fine : ∀ i, Fine i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases small : i < 38
    · exact early i small
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 27 + 11 := ⟨i - 38, by omega⟩
      obtain ⟨lo, hi, ratio⟩ := ih (m + 27) (by omega)
      have ratio := ratio (by omega)
      rw [Fine, period]
      refine ⟨lo, hi, fun _ => ?_⟩
      have pw : 2 ^ (m + 27 + 11) = 2 ^ (m + 27) * 2048 := by rw [pow_add]; norm_num
      show 3 * 2 ^ (m + 27 + 11) ≤ 2 * (2187 * (next^[m + 27] start).2)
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
    (eqn : 14348907 * N + 126481675 = 2 ^ (H + 18) * M) (i : ℕ) (hi : i ≤ H + 18) :
    N ≤ shortcutStep^[i] N := by
  obtain ⟨e, he⟩ : ∃ e, H + 18 = i + e := ⟨H + 18 - i, by omega⟩
  rw [he] at eqn
  have main := track M i e N start (by simpa [start] using eqn) fun j _ => (fine j).1
  obtain ⟨_, hi', ratio⟩ := fine i
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · exact Nat.le_refl _
  have ratio := Nat.mul_le_mul_right (2 ^ e * M) (ratio pos)
  have split : 2 ^ (i + e) * M = 2 ^ i * (2 ^ e * M) := by rw [pow_add]; ring
  have large : 2 ^ 36 ≤ 2 ^ (i + e) * M :=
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
    (hM : 1 ≤ M) (cap : M ≤ 14348907)
    (eqn : 14348907*N + 126481675 = 2^(H+18)*M) :
    drops N (Nat.size N) N = false := by
  have size : Nat.size N ≤ H + 18 := by
    rw [Nat.size_le]
    have bound := Nat.mul_le_mul_left (2 ^ (H + 18)) cap
    generalize 2 ^ (H + 18) * M = K at eqn bound
    omega
  exact drops_false N _ N fun i hi => above H M N hH hM eqn i (le_trans hi size)

end CollatzConjecture.OneFamilySparse5747SourceHorizon

#print axioms CollatzConjecture.OneFamilySparse5747SourceHorizon.survives
#print axioms CollatzConjecture.OneFamilySparse5747SourceHorizon.fine
#print axioms CollatzConjecture.OneFamilySparse5747SourceHorizon.track
#print axioms CollatzConjecture.OneFamilySparse5747SourceHorizon.drops_false
