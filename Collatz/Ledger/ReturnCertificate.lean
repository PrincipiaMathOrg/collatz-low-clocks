import Collatz.Ledger.LastExit

/-! A certificate for boundedness at a cutoff can use a return below the cutoff or a repeat
of an orbit state. Both events are witnessed by finite Collatz computations. -/

namespace CollatzConjecture

/-- By time `C`, the orbit either returns to `[0,X]` at a positive time or repeats a state. -/
def ReturnOrRepeat (X C x : ℕ) : Prop :=
  (∃ j, 0 < j ∧ j ≤ C ∧ collatzStep^[j] x ≤ X) ∨
    (∃ i j, i < j ∧ j ≤ C ∧ collatzStep^[i] x = collatzStep^[j] x)

theorem returnOrRepeat_mono {X C D x : ℕ} (hCD : C ≤ D) (h : ReturnOrRepeat X C x) :
    ReturnOrRepeat X D x := by
  rcases h with ⟨j, hj, hjC, hreturn⟩ | ⟨i, j, hij, hjC, hrepeat⟩
  · exact Or.inl ⟨j, hj, le_trans hjC hCD, hreturn⟩
  · exact Or.inr ⟨i, j, hij, le_trans hjC hCD, hrepeat⟩

/-- A state that fails the finite exit test has a short return. Therefore only the exit
candidates require separately supplied witnesses. -/
theorem returnOrRepeat_of_exit_checks {X H C : ℕ} (hX : 0 < X)
    (h : ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x) :
    ∀ x ≤ X, ReturnOrRepeat X (max (max 3 H) C) x := by
  intro x hx
  by_cases hr : ∃ j, 0 < j ∧ j ≤ max (max 3 H) C ∧ collatzStep^[j] x ≤ X
  · exact Or.inl hr
  · have habove (k : ℕ) (hk : k < max 3 H) : X < collatzStep^[k + 1] x := by
      by_contra! hentry
      exact hr ⟨k + 1, by omega, le_trans (by omega) (le_max_left _ _), hentry⟩
    exact returnOrRepeat_mono (le_max_right _ _) (h x (exitCandidate_of_finite_escape hX hx habove))

/-- A uniform, elementary upper envelope for any finite segment. -/
theorem collatz_iterate_add_one_le (n m : ℕ) : collatzStep^[m] n + 1 ≤ 3 ^ m * (n + 1) := by
  have hstep (x : ℕ) : collatzStep x + 1 ≤ 3 * (x + 1) := by
    unfold collatzStep
    split <;> omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      collatzStep (collatzStep^[m] n) + 1 ≤ 3 * (collatzStep^[m] n + 1) := hstep _
      _ ≤ 3 * (3 ^ m * (n + 1)) := Nat.mul_le_mul_left _ ih
      _ = (3 ^ m * 3) * (n + 1) := by ring

/-- Uniform return-or-repeat witnesses give a uniform bound on *all* future states. -/
theorem orbit_le_of_uniform_return_or_repeat {X C : ℕ}
    (h : ∀ x ≤ X, ReturnOrRepeat X C x) :
    ∀ m n, n ≤ X → collatzStep^[m] n ≤ 3 ^ C * (X + 1) := by
  have hpeak {n i : ℕ} (hn : n ≤ X) (hi : i ≤ C) :
      collatzStep^[i] n ≤ 3 ^ C * (X + 1) := by
    calc
      collatzStep^[i] n ≤ collatzStep^[i] n + 1 := Nat.le_succ _
      _ ≤ 3 ^ i * (n + 1) := collatz_iterate_add_one_le n i
      _ ≤ 3 ^ C * (X + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hn
    by_cases hm : m ≤ C
    · exact hpeak hn hm
    · rcases h n hn with ⟨j, hj, hjC, hreturn⟩ | ⟨i, j, hij, hjC, hrepeat⟩
      · have hjm : j ≤ m := by omega
        have hbound := ih (m - j) (by omega) (collatzStep^[j] n) hreturn
        simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel hjm] using hbound
      · exact orbit_le_of_repeat hij hrepeat (fun k hk => hpeak hn (by omega)) m

/-- Finite witnesses on the exit candidates bound every orbit starting below the cutoff. -/
theorem orbit_le_of_exit_checks {X H C : ℕ} (hX : 0 < X)
    (h : ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x) :
    ∀ m n, n ≤ X → collatzStep^[m] n ≤ 3 ^ (max (max 3 H) C) * (X + 1) :=
  orbit_le_of_uniform_return_or_repeat (returnOrRepeat_of_exit_checks hX h)

/-- A finite set of bounded orbits admits a common finite repeat horizon. -/
theorem exists_uniform_exit_checks_of_bounded {X H : ℕ}
    (hb : ∀ x ≤ X, 0 < x → ∃ B, ∀ m, collatzStep^[m] x ≤ B) :
    ∃ C, ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x := by
  classical
  have hrepeats (x : Fin X) : ∃ C, ReturnOrRepeat X C (x.val + 1) := by
    obtain ⟨B, hB⟩ := hb (x.val + 1) (Nat.succ_le_of_lt x.isLt) (by omega)
    obtain ⟨i, p, hp, hperiod⟩ := exists_periodic_of_bounded hB
    have heq : collatzStep^[p + i] (x.val + 1) = collatzStep^[i] (x.val + 1) := by
      rw [Function.iterate_add_apply]
      exact hperiod
    exact ⟨p + i, Or.inr ⟨i, p + i, by omega, le_rfl, heq.symm⟩⟩
  choose times htimes using hrepeats
  refine ⟨Finset.univ.sup times, ?_⟩
  intro x hx
  have hxpos : 0 < x := by have := hx.2.1; omega
  let y : Fin X := ⟨x - 1, by have := hx.1; omega⟩
  have hy : y.val + 1 = x := by dsimp [y]; omega
  rw [← hy]
  exact returnOrRepeat_mono (Finset.le_sup (f := times) (Finset.mem_univ y)) (htimes y)

/-- The divergence target is equivalent to finite return-or-repeat witnesses on the exit
candidates at arbitrarily large cutoffs, for any choice of finite test horizons. -/
theorem noDivergentOrbit_iff_unbounded_exit_certificates (H : ℕ → ℕ) :
    NoDivergentOrbit ↔ ∀ R, ∃ X C, R ≤ X ∧ 0 < X ∧
      ∀ x, ExitCandidate X (H X) x → ReturnOrRepeat X C x := by
  constructor
  · intro h R
    obtain ⟨C, hC⟩ := exists_uniform_exit_checks_of_bounded (X := R + 1) (H := H (R + 1))
      (fun x _ hx => h x hx)
    exact ⟨R + 1, C, by omega, by omega, hC⟩
  · intro h n _
    obtain ⟨X, C, hnX, hX, hC⟩ := h n
    exact ⟨3 ^ (max (max 3 (H X)) C) * (X + 1), fun m => orbit_le_of_exit_checks hX hC m n hnX⟩

end CollatzConjecture
