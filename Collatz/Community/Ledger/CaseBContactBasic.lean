import Collatz.Community.Ledger.ForwardContactContraction
import Collatz.Community.Ledger.SparseBlockKraftCount
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/-!
# Case B forward contacts: basic definitions and first-contact facts

Draft module (design-assembly-w6.md, sections 2-4, basic part only).

For `L = 4 * N + 100`, `17 + 243 * k0 = 2 ^ L * u0`, `u0 ≥ 1`,
`K = 196609`, block members `B_j = 10 + 144 * (k0 + 2 ^ L * j)` and
targets `X_i(j) = shortcutStep^[i] (9 * B_j - 1)`, this file provides:

* `Contact` / `BadForward` definitions;
* predecessor lemmas `pred_even` / `pred_odd` for `shortcutStep`;
* the odd-count budgets `oddCount_X`
  (`0, 1, 1, r + 2` at `i = 0, 1, 2, 3 + r`);
* `contact_m_pos` (a contact witness has `m ≥ 1`, since `X_i(j) > B_j`);
* first-contact predecessor exclusion `first_contact_pred_ne`;
* emptiness of the first-contact class `i = 2`
  (`contact_two_not_first`);
* the head-`false` consequence: at a first contact with `i = 1` or
  `i = 3 + r`, the predecessor `shortcutStep^[m-1] y` is even
  (`contact_one_first_pred_even`, `contact_run_first_pred_even`), hence
  the reversed assigned suffix word has head `false`
  (`head_false_of_even_pred`).

Name-check notes (uncertain / to verify against the landed tree):

* Import paths are as specified for this draft.  The landed
  `ForwardContactContraction.lean` header in the local copy says
  `Collatz/Community/Ledger/ForwardContactContraction.lean`, consistent
  with the import above; it in turn imports `Collatz.Ledger.MixedResiduesMore`.
* `shortcutStep` and `shortcutOddCount` are expected in the root
  `CollatzConjecture` namespace (defined in `MixedResiduesMore.lean` and
  `OddMergerObstruction.lean` respectively, per local copies), hence
  visible unqualified inside `CollatzConjecture.CaseBContactBasic`.
* `forward_X1`, `forward_X2`, `forward_X2_mod3`, `forward_X_run`,
  `forward_X_odd_and_div` are in `CollatzConjecture.ForwardContactContraction`
  (verified in the local copy; note `forward_X_run` is stated with
  index `r + 3`, and `forward_X_odd_and_div` returns a `let`-bound
  conjunction).
* `shortcutOddCount_add` and `blockB` are in
  `CollatzConjecture.SparseBlockKraftCount` (verified in the local copy).
* `shortcutWord` is in `CollatzConjecture.SparseBallot`
  (`SparseParityWords.lean`, imported transitively through
  `SparseBlockKraftCount`); it is *not* directly imported here, so this
  relies on transitive imports exposing the name.  If the checker
  setup disallows that, add
  `import Collatz.Community.Ledger.SparseParityWords`.
-/

namespace CollatzConjecture.CaseBContactBasic

open Function
open ForwardContactContraction
  (forward_X1 forward_X2 forward_X2_mod3 forward_X_run forward_X_odd_and_div)
open SparseBlockKraftCount (blockB shortcutOddCount_add)
open SparseBallot (shortcutWord)

/-! ## Definitions -/

/-- The `B`-value of block member `j`:
`B_j = 10 + 144 * (k0 + 2 ^ (4 * N + 100) * j)`.
This is definitionally `SparseBlockKraftCount.blockB N k0 j`. -/
def B (N k0 j : ℕ) : ℕ := 10 + 144 * (k0 + 2 ^ (4 * N + 100) * j)

/-- The `i`-th forward target `X_i(j) = shortcutStep^[i] (9 * B_j - 1)`. -/
def targetX (N k0 j i : ℕ) : ℕ := shortcutStep^[i] (9 * B N k0 j - 1)

/-- A contact at forward index `i`: some `y` with `196609 * y ≤ B_j`
reaches `X_i(j)` in `m` shortcut steps with odd count at most
`N + 4 + shortcutOddCount i (9 * B_j - 1)`. -/
def Contact (N k0 j i : ℕ) : Prop :=
  ∃ m y, 0 < y ∧ 196609 * y ≤ B N k0 j
    ∧ shortcutStep^[m] y = targetX N k0 j i
    ∧ shortcutOddCount m y
        ≤ N + 4 + shortcutOddCount i (9 * B N k0 j - 1)

/-- A bad block member: a contact at some index `i ≤ 4 * N + 103`. -/
def BadForward (N k0 j : ℕ) : Prop :=
  ∃ i ≤ 4 * N + 103, Contact N k0 j i

theorem B_eq_blockB (N k0 j : ℕ) : B N k0 j = blockB N k0 j := rfl

theorem B_pos (N k0 j : ℕ) : 10 ≤ B N k0 j := by
  unfold B; omega

/-- The starting point `9 * B_j - 1 = 89 + 1296 * (k0 + 2 ^ (4N+100) * j)`. -/
theorem start_eq (N k0 j : ℕ) :
    9 * B N k0 j - 1 = 89 + 1296 * (k0 + 2 ^ (4 * N + 100) * j) := by
  unfold B; omega

theorem start_odd (N k0 j : ℕ) : ¬ Even (9 * B N k0 j - 1) := by
  rw [start_eq]
  rintro ⟨t, ht⟩
  omega

/-! ## Predecessor lemmas for `shortcutStep` -/

/-- An even predecessor of `X` is forced to be `2 * X`. -/
theorem pred_even {p X : ℕ} (hp : Even p) (h : shortcutStep p = X) :
    p = 2 * X := by
  have hstep : shortcutStep p = p / 2 := by simp [shortcutStep, hp]
  obtain ⟨t, ht⟩ := hp
  omega

/-- An odd predecessor `p` of `X` satisfies `2 * X = 3 * p + 1`. -/
theorem pred_odd {p X : ℕ} (hp : ¬ Even p) (h : shortcutStep p = X) :
    2 * X = 3 * p + 1 := by
  have hstep : shortcutStep p = (3 * p + 1) / 2 := by
    simp [shortcutStep, hp]
  have hmod : p % 2 = 1 := by
    rw [Nat.even_iff] at hp
    omega
  omega

/-- Odd predecessors are unique. -/
theorem pred_odd_unique {p q X : ℕ} (hp : ¬ Even p) (hq : ¬ Even q)
    (hpX : shortcutStep p = X) (hqX : shortcutStep q = X) : p = q := by
  have h1 := pred_odd hp hpX
  have h2 := pred_odd hq hqX
  omega

/-- There is no odd predecessor of a number `X ≡ 1 [MOD 3]`, since an odd
predecessor would give `2 * X = 3 * p + 1`, i.e. `2 ≡ 1 [MOD 3]`. -/
theorem no_odd_pred_of_mod3_one {p X : ℕ} (hX : X % 3 = 1)
    (hp : ¬ Even p) (h : shortcutStep p = X) : False := by
  have hodd := pred_odd hp h
  omega

/-! ## Iterate commutation helpers -/

/-- One step commutes with any number of steps:
`shortcutStep (shortcutStep^[n] x) = shortcutStep^[n] (shortcutStep x)`.
(`iterate_succ_apply'` peels the last step off the front,
`iterate_succ_apply` peels the first step off the back.) -/
theorem step_iterate_comm (n x : ℕ) :
    shortcutStep (shortcutStep^[n] x) = shortcutStep^[n] (shortcutStep x) :=
  (iterate_succ_apply' shortcutStep n x).symm.trans
    (iterate_succ_apply shortcutStep n x)

/-- For `m ≥ 1`, peeling the last step:
`shortcutStep^[m] y = shortcutStep (shortcutStep^[m-1] y)`. -/
theorem iterate_pred_step {m y : ℕ} (hm : 1 ≤ m) :
    shortcutStep^[m] y = shortcutStep (shortcutStep^[m - 1] y) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, iterate_succ_apply']

/-! ## Odd-count bookkeeping -/

theorem oddCount_one (x : ℕ) :
    shortcutOddCount 1 x = if Even x then 0 else 1 := by
  simp [shortcutOddCount]

/-- Appending one step at the end adds the parity of the last point. -/
theorem oddCount_succ (n x : ℕ) :
    shortcutOddCount (n + 1) x
      = shortcutOddCount n x
        + (if Even (shortcutStep^[n] x) then 0 else 1) := by
  have h := shortcutOddCount_add n 1 x
  rwa [oddCount_one] at h

/-- Removing the last step subtracts the parity of the predecessor. -/
theorem oddCount_pred {n x : ℕ} (hn : 1 ≤ n) :
    shortcutOddCount n x
      = shortcutOddCount (n - 1) x
        + (if Even (shortcutStep^[n - 1] x) then 0 else 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- `n' + 1 - 1` is definitionally `n'`.
  exact oddCount_succ n' x

/-- Along an all-odd run of length `r`, the odd count is exactly `r`. -/
theorem oddCount_of_odd_run {r x : ℕ}
    (h : ∀ s < r, ¬ Even (shortcutStep^[s] x)) :
    shortcutOddCount r x = r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    have hx : ¬ Even x := by
      have h0 := h 0 (by omega)
      simpa using h0
    have hrest : ∀ s < r, ¬ Even (shortcutStep^[s] (shortcutStep x)) := by
      intro s hs
      have h' := h (s + 1) (by omega)
      rw [iterate_succ_apply', step_iterate_comm] at h'
      exact h'
    rw [shortcutOddCount, if_neg hx, ih hrest]

/-! ## The forward targets: formulas, parity, odd-count budgets -/

theorem targetX_one (N k0 j : ℕ) :
    targetX N k0 j 1 = 134 + 1944 * (k0 + 2 ^ (4 * N + 100) * j) := by
  unfold targetX
  rw [iterate_one]
  exact forward_X1 _

theorem targetX_two (N k0 j : ℕ) :
    targetX N k0 j 2 = 67 + 972 * (k0 + 2 ^ (4 * N + 100) * j) := by
  unfold targetX
  exact forward_X2 _

theorem targetX_two_mod3 (N k0 j : ℕ) : targetX N k0 j 2 % 3 = 1 := by
  unfold targetX
  exact forward_X2_mod3 _

theorem targetX_one_even (N k0 j : ℕ) : Even (targetX N k0 j 1) := by
  rw [targetX_one]
  exact ⟨67 + 972 * (k0 + 2 ^ (4 * N + 100) * j), by ring⟩

theorem targetX_two_odd (N k0 j : ℕ) : ¬ Even (targetX N k0 j 2) := by
  rw [targetX_two]
  rintro ⟨t, ht⟩
  omega

/-- `X_{3+r}` is odd for `r ≤ 4 * N + 100` (from `forward_X_odd_and_div`). -/
theorem targetX_run_odd {N k0 u0 j r : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hr : r ≤ 4 * N + 100) : ¬ Even (targetX N k0 j (3 + r)) := by
  have h := (forward_X_odd_and_div (L := 4 * N + 100) (j := j) (r := r) hk hu hr).1
  unfold targetX
  rw [show 3 + r = r + 3 by omega, Nat.even_iff]
  -- `9 * B N k0 j - 1` is definitionally the expression in `h`;
  -- make it syntactic so `omega` sees the same atom.
  show ¬ (shortcutStep^[r + 3]
      (9 * (10 + 144 * (k0 + 2 ^ (4 * N + 100) * j)) - 1) % 2 = 0)
  omega

/-- `X_{r+2}` is odd for `r ≤ 4 * N + 100`: this is `X_2` when `r = 0`
and `X_{3+(r-1)}` otherwise.  This is the predecessor point of
`X_{3+r}`, used for the head-`false` consequence. -/
theorem targetX_add_two_odd {N k0 u0 j r : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hr : r ≤ 4 * N + 100) : ¬ Even (targetX N k0 j (r + 2)) := by
  cases r with
  | zero => simpa using targetX_two_odd N k0 j
  | succ r =>
    have h : ¬ Even (targetX N k0 j (3 + r)) :=
      targetX_run_odd (j := j) hk hu (r := r) (by omega)
    rwa [show r + 1 + 2 = 3 + r by omega]

/-- **Odd-count budgets.**  `shortcutOddCount i (9 * B_j - 1)` equals
`0, 1, 1, r + 2` for `i = 0, 1, 2, 3 + r` (`r ≤ 4 * N + 100`), since
`X_0` is odd, `X_1` is even, `X_2` is odd, and `X_{3+s}` is odd. -/
theorem oddCount_X {N k0 u0 j : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0) :
    shortcutOddCount 0 (9 * B N k0 j - 1) = 0
    ∧ shortcutOddCount 1 (9 * B N k0 j - 1) = 1
    ∧ shortcutOddCount 2 (9 * B N k0 j - 1) = 1
    ∧ ∀ r ≤ 4 * N + 100,
        shortcutOddCount (3 + r) (9 * B N k0 j - 1) = r + 2 := by
  have h1 : shortcutOddCount 1 (9 * B N k0 j - 1) = 1 := by
    rw [oddCount_one, if_neg (start_odd N k0 j)]
  have h2 : shortcutOddCount 2 (9 * B N k0 j - 1) = 1 := by
    have h := oddCount_succ 1 (9 * B N k0 j - 1)
    rw [h1] at h
    have hev : Even (shortcutStep^[1] (9 * B N k0 j - 1)) :=
      targetX_one_even N k0 j
    rw [if_pos hev] at h
    omega
  have h3 : shortcutOddCount 3 (9 * B N k0 j - 1) = 2 := by
    have h := oddCount_succ 2 (9 * B N k0 j - 1)
    rw [h2] at h
    have hodd : ¬ Even (shortcutStep^[2] (9 * B N k0 j - 1)) :=
      targetX_two_odd N k0 j
    rw [if_neg hodd] at h
    omega
  refine ⟨rfl, h1, h2, fun r hr => ?_⟩
  have hadd := shortcutOddCount_add 3 r (9 * B N k0 j - 1)
  rw [h3] at hadd
  have hrun : shortcutOddCount r (shortcutStep^[3] (9 * B N k0 j - 1)) = r := by
    apply oddCount_of_odd_run
    intro s hs
    have hodd : ¬ Even (targetX N k0 j (3 + s)) :=
      targetX_run_odd (j := j) hk hu (r := s) (by omega)
    unfold targetX at hodd
    rwa [show 3 + s = s + 3 by omega, iterate_add_apply] at hodd
  omega

/-- Budget at `i = 0`, simplified: odd count at most `N + 4`. -/
theorem contact_zero_budget {N k0 u0 j : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (h : Contact N k0 j 0) :
    ∃ m y, 0 < y ∧ 196609 * y ≤ B N k0 j
      ∧ shortcutStep^[m] y = targetX N k0 j 0
      ∧ shortcutOddCount m y ≤ N + 4 := by
  obtain ⟨m, y, hy, hpay, hpath, hodd⟩ := h
  rw [(oddCount_X (j := j) hk hu).1] at hodd
  exact ⟨m, y, hy, hpay, hpath, by omega⟩

/-- Budget at `i = 1`, simplified: odd count at most `N + 5`. -/
theorem contact_one_budget {N k0 u0 j : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (h : Contact N k0 j 1) :
    ∃ m y, 0 < y ∧ 196609 * y ≤ B N k0 j
      ∧ shortcutStep^[m] y = targetX N k0 j 1
      ∧ shortcutOddCount m y ≤ N + 5 := by
  obtain ⟨m, y, hy, hpay, hpath, hodd⟩ := h
  rw [(oddCount_X (j := j) hk hu).2.1] at hodd
  exact ⟨m, y, hy, hpay, hpath, by omega⟩

/-- Budget at `i = 3 + r`, simplified: odd count at most `N + r + 6`. -/
theorem contact_run_budget {N k0 u0 j r : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hr : r ≤ 4 * N + 100) (h : Contact N k0 j (3 + r)) :
    ∃ m y, 0 < y ∧ 196609 * y ≤ B N k0 j
      ∧ shortcutStep^[m] y = targetX N k0 j (3 + r)
      ∧ shortcutOddCount m y ≤ N + r + 6 := by
  obtain ⟨m, y, hy, hpay, hpath, hodd⟩ := h
  rw [(oddCount_X (j := j) hk hu).2.2.2 r hr] at hodd
  exact ⟨m, y, hy, hpay, hpath, by omega⟩

/-! ## Targets exceed `B_j`, so contact witnesses have `m ≥ 1` -/

/-- Every target `X_i(j)` with `i ≤ 4 * N + 103` strictly exceeds `B_j`.
For `i = 3 + r` this uses the exact identity
`27 * B_j = 16 * 2 ^ (4N+100) * (u0 + 243 * j) - 2` together with
`X_{3+r} + 1 = 3 ^ (r+1) * 2 ^ (4N+101-r) * (u0 + 243 * j)
  ≥ 6 * 2 ^ (4N+100) * (u0 + 243 * j)`. -/
theorem targetX_gt_B {N k0 u0 j i : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hi : i ≤ 4 * N + 103) : B N k0 j < targetX N k0 j i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2
        ∨ ∃ r, i = 3 + r ∧ r ≤ 4 * N + 100 from by
      by_cases h0 : i = 0
      · exact Or.inl h0
      by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      by_cases h2 : i = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr ⟨i - 3, by omega, by omega⟩)))
    with rfl | rfl | rfl | ⟨r, rfl, hr⟩
  · unfold targetX
    simp only [iterate_zero, id]
    have := B_pos N k0 j
    omega
  · rw [targetX_one]
    unfold B
    omega
  · rw [targetX_two]
    unfold B
    omega
  · -- The run case `i = 3 + r`.
    have hrun : targetX N k0 j (3 + r)
        = 3 ^ (r + 1) * 2 ^ (4 * N + 100 + 1 - r) * (u0 + 243 * j) - 1 := by
      unfold targetX
      rw [show 3 + r = r + 3 by omega]
      exact forward_X_run (j := j) hk hu r hr
    set A := 2 ^ (4 * N + 100) with hA
    set V := u0 + 243 * j with hV
    have hVpos : 1 ≤ V := by omega
    have hApos : 0 < A := by rw [hA]; positivity
    have h27 : 27 * B N k0 j = 16 * (A * V) - 2 := by
      have h1 : 17 + 243 * (k0 + A * j) = A * V := by
        calc 17 + 243 * (k0 + A * j)
            = (17 + 243 * k0) + 243 * (A * j) := by ring
          _ = A * u0 + 243 * (A * j) := by have hkA : 17 + 243 * k0 = A * u0 := hk; rw [hkA]
          _ = A * V := by rw [hV]; ring
      have hB : B N k0 j = 10 + 144 * (k0 + A * j) := rfl
      have h2 : 16 * (A * V) = 272 + 3888 * k0 + 3888 * (A * j) := by
        rw [← h1]; ring
      rw [hB]
      omega
    have hpow : 2 ^ (4 * N + 100 + 1) ≤ 3 ^ r * 2 ^ (4 * N + 100 + 1 - r) := by
      calc 2 ^ (4 * N + 100 + 1)
          = 2 ^ r * 2 ^ (4 * N + 100 + 1 - r) := by
            have hexp : r + (4 * N + 100 + 1 - r) = 4 * N + 100 + 1 := by omega
            nth_rewrite 1 [← hexp]; rw [pow_add]
        _ ≤ 3 ^ r * 2 ^ (4 * N + 100 + 1 - r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) r)
    have hge : 6 * (A * V)
        ≤ 3 ^ (r + 1) * 2 ^ (4 * N + 100 + 1 - r) * V := by
      have hmul : 2 ^ (4 * N + 100 + 1) * V
          ≤ (3 ^ r * 2 ^ (4 * N + 100 + 1 - r)) * V :=
        Nat.mul_le_mul_right V hpow
      have hleft : 2 ^ (4 * N + 100 + 1) * V = 2 * (A * V) := by
        have hA2 : 2 ^ (4 * N + 100) = A := rfl; rw [pow_succ', hA2]; ring
      have hright : 3 ^ (r + 1) * 2 ^ (4 * N + 100 + 1 - r) * V
          = 3 * ((3 ^ r * 2 ^ (4 * N + 100 + 1 - r)) * V) := by
        rw [pow_succ']; ring
      rw [hleft] at hmul
      omega
    have hAV : 1 ≤ A * V := Nat.mul_pos hApos hVpos
    rw [hrun]
    omega

/-- A contact witness at index `i ≤ 4 * N + 103` has `m ≥ 1`:
`m = 0` would give `y = X_i(j) > B_j ≥ 196609 * y ≥ y`. -/
theorem contact_m_pos {N k0 u0 j i m y : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hi : i ≤ 4 * N + 103) (hy : 0 < y) (hpay : 196609 * y ≤ B N k0 j)
    (hpath : shortcutStep^[m] y = targetX N k0 j i) : 1 ≤ m := by
  by_contra hm
  push_neg at hm
  interval_cases m
  simp only [iterate_zero, id] at hpath
  have hgt : B N k0 j < targetX N k0 j i :=
    targetX_gt_B (j := j) (i := i) hk hu hi
  omega

/-! ## First contact: existence and predecessor exclusion -/

/-- A bad member has a first contact index. -/
theorem exists_first_contact {N k0 j : ℕ} (h : BadForward N k0 j) :
    ∃ i, i ≤ 4 * N + 103 ∧ Contact N k0 j i
      ∧ ∀ i' < i, ¬ Contact N k0 j i' := by
  classical
  obtain ⟨i, hi, hc⟩ := h
  have hex : ∃ i, i ≤ 4 * N + 103 ∧ Contact N k0 j i := ⟨i, hi, hc⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i' hi' hc'
  exact Nat.find_min hex hi'
    ⟨by have := (Nat.find_spec hex).1; omega, hc'⟩

/-- Contacts are monotone in the forward index (extend the witness
path by one step; both odd counts grow by the parity of `X_i(j)`).
Not used for the partition — first contact is — but recorded since the
design notes it. -/
theorem contact_succ {N k0 j i : ℕ} (h : Contact N k0 j i) :
    Contact N k0 j (i + 1) := by
  obtain ⟨m, y, hy, hpay, hpath, hodd⟩ := h
  refine ⟨m + 1, y, hy, hpay, ?_, ?_⟩
  · unfold targetX at hpath ⊢
    rw [Function.iterate_succ_apply' shortcutStep m y, hpath, ← Function.iterate_succ_apply' shortcutStep i (9 * B N k0 j - 1)]
  · rw [oddCount_succ, oddCount_succ, hpath]
    unfold targetX
    omega

/-- **First-contact predecessor exclusion.**  At a first contact
`i ≥ 1` with witness `(m, y)`, `m ≥ 1`, the predecessor
`shortcutStep^[m-1] y` is not the previous target
`X_{i-1}(j) = shortcutStep^[i-1] (9 * B_j - 1)`: otherwise the same
witness, shortened by one step, would be a contact at `i - 1`
(the odd count and the budget both drop by the parity of the common
predecessor point). -/
theorem first_contact_pred_ne {N k0 j i m y : ℕ} (hi : 1 ≤ i)
    (hfirst : ∀ i' < i, ¬ Contact N k0 j i')
    (hy : 0 < y) (hpay : 196609 * y ≤ B N k0 j)
    (hpath : shortcutStep^[m] y = targetX N k0 j i)
    (hodd : shortcutOddCount m y
      ≤ N + 4 + shortcutOddCount i (9 * B N k0 j - 1))
    (hm : 1 ≤ m) :
    shortcutStep^[m - 1] y ≠ shortcutStep^[i - 1] (9 * B N k0 j - 1) := by
  intro heq
  apply hfirst (i - 1) (by omega)
  refine ⟨m - 1, y, hy, hpay, ?_, ?_⟩
  · unfold targetX
    exact heq
  · have hm' := oddCount_pred hm (x := y)
    have hi' := oddCount_pred hi (x := 9 * B N k0 j - 1)
    rw [heq] at hm'
    omega

/-! ## The class `i = 2` is empty at first contact -/

/-- **First contact cannot be at `i = 2`.**  The only predecessor of
`X_2(j)` is `X_1(j)`: there is no odd predecessor since
`X_2(j) % 3 = 1`, and the even predecessor is
`2 * X_2(j) = 134 + 1944 * (k0 + 2 ^ (4N+100) * j) = X_1(j)`.
But first contact excludes the predecessor being `X_1(j)`. -/
theorem contact_two_not_first {N k0 u0 j : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hfirst : ∀ i' < 2, ¬ Contact N k0 j i') :
    ¬ Contact N k0 j 2 := by
  rintro ⟨m, y, hy, hpay, hpath, hodd⟩
  have hm : 1 ≤ m := contact_m_pos (j := j) hk hu (by omega) hy hpay hpath
  have hne := first_contact_pred_ne (j := j) (i := 2) (by omega) hfirst hy hpay
    hpath hodd hm
  -- The predecessor `p = shortcutStep^[m-1] y` steps to `X_2(j)`.
  set p := shortcutStep^[m - 1] y with hp
  have hstep : shortcutStep p = targetX N k0 j 2 := by
    have h : shortcutStep^[m] y = shortcutStep p := by
      rw [hp]
      exact iterate_pred_step hm
    rw [h] at hpath
    exact hpath
  by_cases hev : Even p
  · -- Even predecessor: `p = 2 * X_2(j) = X_1(j)`, contradicting `hne`.
    have hp_eq : p = 2 * targetX N k0 j 2 := pred_even hev hstep
    apply hne
    rw [hp_eq, targetX_two]
    show 2 * (67 + 972 * (k0 + 2 ^ (4 * N + 100) * j))
      = shortcutStep^[2 - 1] (9 * B N k0 j - 1)
    have h1 : shortcutStep^[2 - 1] (9 * B N k0 j - 1) = targetX N k0 j 1 := rfl
    rw [h1, targetX_one]
    ring
  · -- Odd predecessor: impossible since `X_2(j) % 3 = 1`.
    exact no_odd_pred_of_mod3_one (targetX_two_mod3 N k0 j) hev hstep

/-- Corollary: the first-contact index of a bad member is never `2`. -/
theorem first_contact_ne_two {N k0 u0 j i : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hc : Contact N k0 j i)
    (hfirst : ∀ i' < i, ¬ Contact N k0 j i') : i ≠ 2 := by
  rintro rfl
  exact contact_two_not_first hk hu hfirst hc

/-! ## Head-`false` consequence

At a first contact whose previous target `X_{i-1}(j)` is odd, the
predecessor `shortcutStep^[m-1] y` must be even: if it were odd, odd
predecessors of `X_i(j)` being unique, it would equal `X_{i-1}(j)`,
contradicting first contact.  This applies at `i = 1` (previous target
`X_0(j)`, odd) and at `i = 3 + r` (previous target `X_{r+2}(j)`, odd).
Hence the last forward letter of the witness path is `false`, i.e. the
reversed assigned word has head `false`. -/

/-- General form: first contact with odd previous target forces an even
predecessor. -/
theorem first_contact_pred_even {N k0 j i m y : ℕ} (hi : 1 ≤ i)
    (hfirst : ∀ i' < i, ¬ Contact N k0 j i')
    (hy : 0 < y) (hpay : 196609 * y ≤ B N k0 j)
    (hpath : shortcutStep^[m] y = targetX N k0 j i)
    (hodd : shortcutOddCount m y
      ≤ N + 4 + shortcutOddCount i (9 * B N k0 j - 1))
    (hm : 1 ≤ m)
    (hprev_odd : ¬ Even (shortcutStep^[i - 1] (9 * B N k0 j - 1))) :
    Even (shortcutStep^[m - 1] y) := by
  by_contra hev
  have hne := first_contact_pred_ne (j := j) hi hfirst hy hpay hpath hodd hm
  apply hne
  -- Both predecessors are odd and step to `X_i(j)`, hence equal.
  apply pred_odd_unique (X := targetX N k0 j i) hev hprev_odd
  · rw [← hpath]
    exact (iterate_pred_step hm).symm
  · show shortcutStep (shortcutStep^[i - 1] (9 * B N k0 j - 1))
        = shortcutStep^[i] (9 * B N k0 j - 1)
    exact (iterate_pred_step hi).symm

/-- Head-`false` input at `i = 1`: the predecessor is even. -/
theorem contact_one_first_pred_even {N k0 u0 j m y : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hfirst : ∀ i' < 1, ¬ Contact N k0 j i')
    (hy : 0 < y) (hpay : 196609 * y ≤ B N k0 j)
    (hpath : shortcutStep^[m] y = targetX N k0 j 1)
    (hodd : shortcutOddCount m y
      ≤ N + 4 + shortcutOddCount 1 (9 * B N k0 j - 1)) :
    Even (shortcutStep^[m - 1] y) := by
  have hm : 1 ≤ m := contact_m_pos (j := j) hk hu (by omega) hy hpay hpath
  apply first_contact_pred_even (i := 1) (by omega) hfirst hy hpay hpath
    hodd hm
  simpa using start_odd N k0 j

/-- Head-`false` input at `i = 3 + r` (`r ≤ 4 * N + 100`): the
predecessor is even. -/
theorem contact_run_first_pred_even {N k0 u0 j r m y : ℕ}
    (hk : 17 + 243 * k0 = 2 ^ (4 * N + 100) * u0) (hu : 1 ≤ u0)
    (hr : r ≤ 4 * N + 100)
    (hfirst : ∀ i' < 3 + r, ¬ Contact N k0 j i')
    (hy : 0 < y) (hpay : 196609 * y ≤ B N k0 j)
    (hpath : shortcutStep^[m] y = targetX N k0 j (3 + r))
    (hodd : shortcutOddCount m y
      ≤ N + 4 + shortcutOddCount (3 + r) (9 * B N k0 j - 1)) :
    Even (shortcutStep^[m - 1] y) := by
  have hm : 1 ≤ m := contact_m_pos (j := j) hk hu (by omega) hy hpay hpath
  apply first_contact_pred_even (i := 3 + r) (by omega) hfirst hy hpay
    hpath hodd hm
  have hodd_prev : ¬ Even (targetX N k0 j (r + 2)) :=
    targetX_add_two_odd (j := j) hk hu hr
  unfold targetX at hodd_prev
  rwa [show 3 + r - 1 = r + 2 by omega]

/-- The last letter of a forward parity word is the parity of the last
point: `shortcutWord (n+1) x = shortcutWord n x ++ [decide (¬ Even
(shortcutStep^[n] x))]`. -/
theorem shortcutWord_succ_append (n x : ℕ) :
    shortcutWord (n + 1) x
      = shortcutWord n x ++ [decide (¬ Even (shortcutStep^[n] x))] := by
  induction n generalizing x with
  | zero => simp [shortcutWord]
  | succ n ih =>
    have h1 : shortcutWord (n + 1 + 1) x
        = decide (¬ Even x) :: shortcutWord (n + 1) (shortcutStep x) := rfl
    have h2 : shortcutWord (n + 1) x
        = decide (¬ Even x) :: shortcutWord n (shortcutStep x) := rfl
    rw [h1, ih (shortcutStep x), h2, ← List.cons_append,
      iterate_succ_apply', step_iterate_comm]

/-- If the last point of a length-`l` forward word is even, the reversed
word has head `false`. -/
theorem head_false_of_even_last {l s : ℕ} (hl : 1 ≤ l)
    (hev : Even (shortcutStep^[l - 1] s)) :
    ((shortcutWord l s).reverse).head? = some false := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  -- `n + 1 - 1` is definitionally `n`.
  have hev' : Even (shortcutStep^[n] s) := hev
  have hdec : decide (¬ Even (shortcutStep^[n] s)) = false := by
    simp [hev']
  rw [shortcutWord_succ_append, hdec]
  simp [List.reverse_append]

/-- Assigned-suffix form: if `s = shortcutStep^[m-l] y` with `1 ≤ l ≤ m`
and the witness predecessor `shortcutStep^[m-1] y` is even (as forced at
first contact `i = 1` or `i = 3 + r` above), then the reversed assigned
word `(shortcutWord l s).reverse` has head `false`. -/
theorem head_false_of_even_pred {l m s y : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (hs : s = shortcutStep^[m - l] y)
    (hev : Even (shortcutStep^[m - 1] y)) :
    ((shortcutWord l s).reverse).head? = some false := by
  apply head_false_of_even_last hl
  rw [hs, ← iterate_add_apply]
  have : l - 1 + (m - l) = m - 1 := by omega
  rw [this]
  exact hev

end CollatzConjecture.CaseBContactBasic
