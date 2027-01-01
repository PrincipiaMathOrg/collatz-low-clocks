import Collatz.Community.Ledger.Row17504Dichotomy

/-! The return branch of the row-17504 dichotomy (`Row17504Dichotomy`).

* `return_drops`: a return of X into [X, Y) at a clock i ≥ 96 with
  i + 21 ≤ size Y makes the ordinary test on Y fire: Y drops at clock
  i + 21 (by `meet_after`).
* `return_iff`: for a component minimum X the return branch is exactly
  `drops (Y r) (size (Y r)) (Y r) = true`.
* `selection_le_K`: if Y survives its own binary-length test, every
  exception at price C in the selections of `exclusive_selection` has
  P ≤ K outright.
* The branch cannot be excluded from the row arithmetic and a finite window
  of the minimality of X: at r = 9, X returns at clock 109 = size Y - 21
  with X ≤ T^j X for every j ≤ 109 (`return9`, `window9`). Only clock 110
  drops below X (`stop9`). Likewise r = 127 returns at clock 106 and stays
  above X through clock 118 (`return127`, `window127`, `stop127`). -/

namespace CollatzConjecture.ReturnBranch17504

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses RedirectedPivotSelection
open BoundaryFirst (X M)
open BoundaryIncidence (C A)
open AlternateSupportRow17504 (qR Y K)

/-- The return branch of `Row17504Dichotomy.sparse_or_return`. -/
def Ret (r : ℕ) : Prop :=
  ∃ i, 96 ≤ i ∧ i + 21 ≤ Nat.size (Y r) ∧
    X (qR r) ≤ shortcutStep^[i] (X (qR r)) ∧ shortcutStep^[i] (X (qR r)) < Y r

/-- A positive value below n at a clock k ≤ f makes the test fire. -/
theorem drops_of_clock {n : ℕ} : ∀ f x k, k ≤ f → 0 < shortcutStep^[k] x →
    shortcutStep^[k] x < n → drops n f x = true
  | 0, x, 0, _, h1, h2 => by simp only [drops, Function.iterate_zero, id] at *; simp [h1, h2]
  | f+1, x, 0, _, h1, h2 => by
    simp only [drops, Function.iterate_zero, id] at *; simp [h1, h2]
  | 0, _, k+1, hk, _, _ => absurd hk (by omega)
  | f+1, x, k+1, hk, h1, h2 => by
    simp only [drops, Bool.or_eq_true]
    right
    rw [Function.iterate_succ_apply] at h1 h2
    exact drops_of_clock f _ k (by omega) h1 h2

theorem X_pos (r : ℕ) : 1 < X (qR r) := by
  rw [AlternateSupportRow17504.X_val]; simp only [AlternateSupportRow17504.aval]; omega

/-- A return makes Y drop at clock i + 21 ≤ size Y. -/
theorem return_drops (r : ℕ) (h : Ret r) :
    drops (Y r) (Nat.size (Y r)) (Y r) = true := by
  obtain ⟨i, hi, hs, lo, up⟩ := h
  have e := AlternateSupportRow17504.meet_after r (j := i + 21) (by omega)
  rw [show i + 21 - 21 = i by omega] at e
  have := X_pos r
  exact drops_of_clock _ _ (i + 21) hs (by rw [e]; omega) (by rw [e]; exact up)

/-- For a component minimum X the return branch is exactly the failure of
the binary-length test of Y. -/
theorem return_iff (r : ℕ) (hX : ComponentMin (X (qR r))) :
    Ret r ↔ drops (Y r) (Nat.size (Y r)) (Y r) = true := by
  refine ⟨return_drops r, fun hd => ?_⟩
  obtain ⟨k, hk, pos, lt⟩ := Row17504Dichotomy.drops_clock _ _ hd
  have k117 : 117 ≤ k := by
    by_contra h
    have := AlternateSupportRow17504.Y_le r (j := k) (by omega)
    omega
  have e := AlternateSupportRow17504.meet_after r k117
  rw [e] at pos lt
  exact ⟨k - 21, by omega, by omega, hX _ pos ⟨k - 21, 0, rfl⟩, lt⟩

/-- **No return when Y survives.** If Y passes its own binary-length test,
every exception at price C(qR r) in the selections of `exclusive_selection`
has assigned pivot price at most K r. -/
theorem selection_le_K (r : ℕ)
    (surv : drops (Y r) (Nat.size (Y r)) (Y r) = false)
    {n : ℕ} (p : Fin n → ℕ) (ord : StrictMono p) (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, 4 * TriplingRankedPivotCore.B (p (σ j)) ≤ m j → c j = C (qR r) →
        TriplingRankedPivotCore.B (p (σ j)) ≤ K r := by
  obtain ⟨m, c, σ, w, h⟩ := Row17504Dichotomy.selection_dichotomy r p ord hp
  refine ⟨m, c, σ, w, fun j bad hc => ?_⟩
  rcases h j bad hc with le | ret
  · exact le
  · rw [return_drops r ret] at surv
    exact absurd surv (by decide)

/-! ### The branch occurs: explicit returns -/

/-- `above n f x`: n ≤ T^j x for every j ≤ f. -/
def above (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (n ≤ x)
  | f+1, x => decide (n ≤ x) && above n f (shortcutStep x)

theorem above_sound {n : ℕ} : ∀ f x, above n f x = true →
    ∀ j ≤ f, n ≤ shortcutStep^[j] x
  | 0, x, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simpa [above] using h
  | f+1, x, h, j, hj => by
    simp only [above, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact above_sound f _ h.2 j (by omega)

theorem X9 : X (qR 9) = 863005941244993754811347539380160312411 := by
  rw [AlternateSupportRow17504.X_val]; simp only [AlternateSupportRow17504.aval]
theorem Y9 : Y 9 = 1135186932443313646538453697843023000667 := by
  rw [AlternateSupportRow17504.Y_val]; simp only [AlternateSupportRow17504.aval]
theorem size_Y9 : Nat.size (Y 9) = 130 := by
  rw [Y9]
  exact le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))

theorem window9 : ∀ j ≤ 109, X (qR 9) ≤ shortcutStep^[j] (X (qR 9)) := by
  rw [X9]
  exact above_sound 109 _ (by decide +kernel)

theorem T109 : shortcutStep^[109] (X (qR 9)) = 1109457917642436333230171925909146634062 := by
  rw [X9]; decide +kernel

/-- At r = 9 the return branch occurs at the last admissible clock 109. -/
theorem return9 : Ret 9 :=
  ⟨109, by omega, by rw [size_Y9], by rw [T109, X9]; omega, by rw [T109, Y9]; omega⟩

/-- At r = 9 the first drop of X below X is at clock 110, one step past the window. -/
theorem stop9 : shortcutStep^[110] (X (qR 9)) < X (qR 9) := by
  rw [X9]; decide +kernel

theorem X127 : X (qR 127) = 11728899107447100492407513230066511656027 := by
  rw [AlternateSupportRow17504.X_val]; simp only [AlternateSupportRow17504.aval]
theorem Y127 : Y 127 = 15428043264119567798904865065272498140251 := by
  rw [AlternateSupportRow17504.Y_val]; simp only [AlternateSupportRow17504.aval]
theorem size_Y127 : Nat.size (Y 127) = 134 := by
  rw [Y127]
  exact le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))

theorem window127 : ∀ j ≤ 118, X (qR 127) ≤ shortcutStep^[j] (X (qR 127)) := by
  rw [X127]
  exact above_sound 118 _ (by decide +kernel)

theorem T106 : shortcutStep^[106] (X (qR 127)) = 13402992553847072871233350433204130367007 := by
  rw [X127]; decide +kernel

/-- At r = 127 the return branch occurs at clock 106. -/
theorem return127 : Ret 127 :=
  ⟨106, by omega, by rw [size_Y127]; omega, by rw [T106, X127]; omega, by rw [T106, Y127]; omega⟩

theorem stop127 : shortcutStep^[119] (X (qR 127)) < X (qR 127) := by
  rw [X127]; decide +kernel

#print axioms return_iff
#print axioms selection_le_K
#print axioms return9
#print axioms window9
#print axioms return127
#print axioms window127

end CollatzConjecture.ReturnBranch17504
