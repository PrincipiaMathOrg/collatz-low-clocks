import Collatz.Community.Ledger.ATGExitBlock

/-!
# The ATG late-mass and exit-block criteria are equivalent to noDivergentOrbit

`stay_of_small_late_mass` and `stay_of_small_exit_blocks` (landed) show that
`SmallLateMass` and `SmallExitBlocks` each imply `NoDivergentOrbit`. Here we
prove the converses. Under `NoDivergentOrbit`, every start up to `3 * 2^k` has a
bounded orbit, so one cap `L` bounds all of them. Then every test bit is true on
the window and the error set is empty. So both criteria are restatements of
the open step; they are not reductions of it. Paper proof: note n-d50059cdcd. Part lean-9974efc7e0cf.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

/-- Under `NoDivergentOrbit`, one cap bounds every shortcut orbit of a start in `(0, N]`. -/
theorem shortcut_bound_prefix (h : NoDivergentOrbit) (N : ℕ) :
    ∃ C, ∀ x, 0 < x → x ≤ N → ∀ i, shortcutStep^[i] x ≤ C := by
  induction N with
  | zero => exact ⟨0, fun x hx hx' => by omega⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := h (N+1) (by omega)
    refine ⟨C + D, fun x hx hxN i => ?_⟩
    by_cases hle : x ≤ N
    · exact (hC x hx hle i).trans (by omega)
    · have hx1 : x = N+1 := by omega
      subst hx1
      obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i (N+1)
      rw [← hj]
      exact (hD j).trans (by omega)

/-- A test bit that is true on every positive input up to `3X` has no errors at scale `X`. -/
theorem relativeAt_of_true {b : ℕ → Bool} {X : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x, 0 < x → x ≤ 3*X → b x = true) : RelativeAt b X ε := by
  unfold RelativeAt
  have hz : errors b X = ∅ := by
    unfold errors
    apply Finset.filter_eq_empty_iff.mpr
    rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have h32 : j < X := lt_of_lt_of_le hj' (Nat.div_le_self _ _)
    show ¬ b (X + i + j) = false
    rw [hb _ (by omega) (by omega)]
    decide
  rw [hz, Finset.card_empty, Nat.cast_zero]
  positivity

theorem small_late_mass_of_noDivergentOrbit (h : NoDivergentOrbit) : SmallLateMass := by
  intro ε hε M
  obtain ⟨C, hC⟩ := shortcut_bound_prefix h (3*2^M)
  refine ⟨M, 3*2^M + C, le_rfl, by omega, relativeAt_of_true hε.le ?_⟩
  intro x hx hxN
  have hs : ∀ i, shortcutStep^[i] x ≤ 3*2^M + C := fun i => (hC x hx hxN i).trans (by omega)
  have h1 : stayBit (3*2^M + C) x = true := (stay_spec _ hx).mpr hs
  have h2 : prefixBit (3*2^M + C) M x = true := (prefix_spec _ _ _).mpr (fun i _ => hs i)
  simp [matchPrefix, h1, h2]

theorem small_exit_blocks_of_noDivergentOrbit (h : NoDivergentOrbit) : SmallExitBlocks := by
  intro ε hε M
  obtain ⟨C, hC⟩ := shortcut_bound_prefix h (3*2^M)
  refine ⟨M, 3*2^M + C, le_rfl, by omega, ?_⟩
  intro y j hy _ _
  apply relativeAt_of_true hε.le
  intro x hx hxN
  have hs : ∀ i, shortcutStep^[i] x ≤ 3*2^M + C := fun i => (hC x hx hxN i).trans (by omega)
  have hn : ¬ ∃ i : Fin (27*M+1), M < j + i.val ∧
      firstExit (3*2^M + C) y (j + i.val) x = true := by
    rintro ⟨i, _, he⟩
    obtain ⟨hl, hy', _⟩ := (exit_spec _ _ _ _).mp he
    have := hs (j + i.val)
    omega
  simp [missBlock, hn]

theorem small_late_mass_iff : SmallLateMass ↔ NoDivergentOrbit :=
  ⟨stay_of_small_late_mass, small_late_mass_of_noDivergentOrbit⟩

theorem small_exit_blocks_iff : SmallExitBlocks ↔ NoDivergentOrbit :=
  ⟨stay_of_small_exit_blocks, small_exit_blocks_of_noDivergentOrbit⟩

end CollatzConjecture.ATG.Hankel
