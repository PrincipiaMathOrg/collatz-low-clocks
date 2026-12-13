import Collatz.Community.Ledger.PhysicalPeriodicSize

namespace CollatzConjecture.PhysicalClockBoundaryCertificate

open Function

private def apart (A B C D : ℕ) : Bool :=
  decide ((A = C ∧ B ≠ D) ∨
    (A < C ∧ (B < D ∨ ¬ (C-A) ∣ (B-D))) ∨
    (C < A ∧ (D < B ∨ ¬ (A-C) ∣ (D-B))))

private def nextSlope (A B : ℕ) : ℕ := (if Even B then 1 else 3) * (A/2)

/-- Check the affine orbit at every clock strictly below the given cutoff. -/
private def safe : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, A, B, C, D => apart A B C D && ((A % 2 == 0) &&
      safe k (nextSlope A B) (shortcutStep B) C D)

/-- Check both arms for an earlier occurrence of their common terminal. -/
def check (K A B C D : ℕ) : Bool :=
  safe K A B C D && safe K (9*A) (9*B-1) C D

private theorem apart_sound {A B C D : ℕ} (h : apart A B C D = true) (n : ℕ) :
    A*n+B ≠ C*n+D := by
  have crossing {a b c d : ℕ} (le : a ≤ c) (eq : a*n+b = c*n+d) :
      d ≤ b ∧ (c-a) ∣ (b-d) := by
    have hMul : (c-a)*n + a*n = c*n := by rw [← Nat.add_mul, Nat.sub_add_cancel le]
    exact ⟨by omega, ⟨n, by omega⟩⟩
  have ha := of_decide_eq_true h
  intro eq
  rcases ha with ⟨same, ne⟩ | ⟨lt, excl⟩ | ⟨gt, excl⟩
  · exact ne (by rw [same] at eq; omega)
  · obtain ⟨le, div⟩ := crossing lt.le eq
    exact excl.elim (not_lt_of_ge le) (fun nd => nd div)
  · obtain ⟨le, div⟩ := crossing gt.le eq.symm
    exact excl.elim (not_lt_of_ge le) (fun nd => nd div)

private theorem advance_sound {A B : ℕ} (h : A % 2 = 0) (n : ℕ) :
    shortcutStep (A*n+B) = nextSlope A B*n+shortcutStep B := by
  have form : A*n+B = B+2*((A/2)*n) := by
    calc
      _ = (2*(A/2))*n+B := by rw [show 2*(A/2) = A by omega]
      _ = _ := by ring
  rw [form]
  simpa only [pow_one, iterate_one, nextSlope, shortcutSlope, Nat.mul_one, Nat.mul_assoc,
    Nat.add_comm (shortcutStep B)] using shortcutIterate_add_pow 1 B ((A/2)*n)

private theorem safe_sound {K A B C D : ℕ} (h : safe K A B C D = true) (n k : ℕ)
    (hk : k < K) : (shortcutStep^[k]) (A*n+B) ≠ C*n+D := by
  induction K generalizing A B k with
  | zero => omega
  | succ K ih =>
    simp only [safe, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => exact apart_sound h.1 n
    | succ k =>
      rw [iterate_succ_apply, advance_sound h.2.1]
      exact ih h.2.2 k (by omega)

/-- A successful check excludes the terminal from each arm below the cutoff. -/
theorem check_early {K A B C D : ℕ} (h : check K A B C D = true) (n k : ℕ) (hk : k < K) :
    (shortcutStep^[k]) (A*n+B) ≠ C*n+D ∧
    (shortcutStep^[k]) ((9*A)*n+(9*B-1)) ≠ C*n+D := by
  have hs : _ ∧ _ := Bool.and_eq_true_iff.mp h
  exact ⟨safe_sound hs.1 n k hk, safe_sound hs.2 n k hk⟩

private theorem no_earlier_terminal {x F K z : ℕ} (last : (shortcutStep^[F]) x = z)
    (cutoff : 8^(F-K) < z^2) (early : ∀ k < K, (shortcutStep^[k]) x ≠ z)
    {k : ℕ} (hk : k < F) : (shortcutStep^[k]) x ≠ z := by
  by_cases hK : k < K
  · exact early k hK
  · intro repeatVisit
    have hz : 0 < z := by
      by_contra! hn
      have hz0 : z = 0 := by omega
      simp [hz0] at cutoff
    have period : (shortcutStep^[F-k]) z = z := by
      rw [← repeatVisit, ← iterate_add_apply, Nat.sub_add_cancel hk.le, last]
      exact repeatVisit.symm
    have bound := PhysicalPeriodicSize.square_le_eight_pow hz (by omega) period
    exact (not_lt_of_ge (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))) cutoff

private theorem earlier_terminal {x y F i j z : ℕ} (hij : i < j) (hj : j ≤ F)
    (meet : (shortcutStep^[i]) x = (shortcutStep^[j]) y)
    (last : (shortcutStep^[F]) y = z) :
    ∃ k < F, (shortcutStep^[k]) x = z := by
  refine ⟨F-j+i, by omega, ?_⟩
  rw [iterate_add_apply, meet, ← iterate_add_apply, Nat.sub_add_cancel hj, last]

/-- An off-diagonal meeting would produce an earlier terminal on one arm. The
finite check excludes the early clocks and periodic size excludes the rest. -/
theorem first_of_boundary {B F K z : ℕ}
    (left : (shortcutStep^[F+1]) B = z)
    (right : (shortcutStep^[F+1]) (9*B-1) = z)
    (prior : (shortcutStep^[F]) B ≠ (shortcutStep^[F]) (9*B-1))
    (cutoff : 8^(F+1-K) < z^2)
    (early : ∀ k < K, (shortcutStep^[k]) B ≠ z ∧ (shortcutStep^[k]) (9*B-1) ≠ z) :
    (shortcutStep^[F+1]) B = (shortcutStep^[F+1]) (9*B-1) ∧
      ∀ i j : ℕ, i ≤ F+1 → j ≤ F+1 →
        (shortcutStep^[i]) B = (shortcutStep^[j]) (9*B-1) → i = F+1 ∧ j = F+1 := by
  refine ⟨left.trans right.symm, ?_⟩
  intro i j hi hj meet
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨k, hk, visit⟩ := earlier_terminal h hj meet right
    exact (no_earlier_terminal left cutoff (fun k hk => (early k hk).1) hk visit).elim
  · subst j
    have endClock : i = F+1 := by
      by_contra ne
      have hle : i ≤ F := by omega
      apply prior
      calc
        _ = (shortcutStep^[F-i]) ((shortcutStep^[i]) B) := by
          rw [← iterate_add_apply, Nat.sub_add_cancel hle]
        _ = _ := by rw [meet, ← iterate_add_apply, Nat.sub_add_cancel hle]
    exact ⟨endClock, endClock⟩
  · obtain ⟨k, hk, visit⟩ := earlier_terminal h hi meet.symm left
    exact (no_earlier_terminal right cutoff (fun k hk => (early k hk).2) hk visit).elim

#print axioms check_early
#print axioms first_of_boundary

end CollatzConjecture.PhysicalClockBoundaryCertificate
