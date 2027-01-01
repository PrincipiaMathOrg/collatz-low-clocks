import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # The (j,d) coupling transducer: exact step rule, merge corollary, and the small-box merge check

Work in `y = x + 1` coordinates, where the shortcut map is `y ↦ 3y/2` (y even), `y ↦ (y+1)/2` (y odd).
For two orbits related by `v = 3^j u + d`, one step gives `T v = 3^{j'} T u + d'` with `(j',d') =
stepJD j d (u odd)` (every case, `step_rel`), except for `j = 0`, `d` odd, `u` even, where the roles
swap: `T u = 3 T v + d'` (`step_swap`). Iterating (`evolveN`), reaching the state `(0,0)` along the
driven parity word forces an equal-time merge (`merge_of_run_zero`, and `shortcut_merge_of_run_zero`
for the ledger's `shortcutStep`). Finally `small_box_merge_word` (Theorem C4 of the swarm notes):
every state with `j ≤ 3` and `|d| ≤ 60` has a parity word of length `≤ 12` driving it to `(0,0)`,
checked by `decide` against an explicit certificate. -/

namespace CollatzConjecture.CouplingTransducerMerge

/-- The shortcut map in `y = x + 1` coordinates. -/
def Ty (y : ℤ) : ℤ := if y % 2 = 0 then 3 * y / 2 else (y + 1) / 2

/-- Whether the step from state `(j, d)` with driving bit `b` swaps the roles of the orbits. -/
def swaps (j : ℕ) (d : ℤ) (b : Bool) : Bool := j == 0 && d % 2 != 0 && !b

/-- The transducer: new state after one step, driven by `b = parity of the lower orbit`. -/
def stepJD (j : ℕ) (d : ℤ) (b : Bool) : ℕ × ℤ :=
  if d % 2 = 0 then
    (if b then (j, (d + 1 - 3 ^ j) / 2) else (j, 3 * d / 2))
  else if b then (j + 1, (3 * d - 3 ^ (j + 1)) / 2)
  else match j with
    | 0 => (1, -3 * (d + 1) / 2)
    | j + 1 => (j, (d + 1) / 2)

theorem three_pow_odd (j : ℕ) : ∃ t : ℤ, (3 : ℤ) ^ j = 2 * t + 1 := by
  have : Odd ((3 : ℤ) ^ j) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht⟩

theorem Ty_even (m : ℤ) : Ty (2 * m) = 3 * m := by
  simp only [Ty]; rw [if_pos (by omega)]; omega

theorem Ty_odd (m : ℤ) : Ty (2 * m + 1) = m + 1 := by
  simp only [Ty]; rw [if_neg (by omega)]; omega

/-- **The (j,d) step lemma**, non-swap cases: if `v = 3^j u + d` then
`T v = 3^{j'} T u + d'` with `(j', d') = stepJD j d (u odd)`. -/
theorem step_rel (j : ℕ) (d u : ℤ) (hs : swaps j d (u % 2 == 1) = false) :
    Ty (3 ^ j * u + d) = 3 ^ (stepJD j d (u % 2 == 1)).1 * Ty u + (stepJD j d (u % 2 == 1)).2 := by
  obtain ⟨t, ht⟩ := three_pow_odd j
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
  rcases Int.emod_two_eq_zero_or_one d with hd | hd
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m := ⟨u / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    have hb : ((2 * m) % 2 == 1) = false := by simp [hu]
    rw [hb]
    simp only [stepJD, if_pos hd, Bool.false_eq_true, if_false]
    rw [show (3:ℤ) ^ j * (2 * m) + 2 * e = 2 * (3 ^ j * m + e) by ring, Ty_even, Ty_even]
    rw [show 3 * (2 * e) / 2 = 3 * e by omega]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m := ⟨u / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
    have hb : ((2 * m) % 2 == 1) = false := by simp [hu]
    rw [hb] at hs ⊢
    cases j with
    | zero =>
      exfalso; simp [swaps] at hs
    | succ j =>
      simp only [stepJD, if_neg (show ¬ (2 * e + 1) % 2 = 0 by omega), Bool.false_eq_true, if_false]
      rw [show (3:ℤ) ^ (j + 1) * (2 * m) + (2 * e + 1) = 2 * (3 ^ (j+1) * m + e) + 1 by ring,
        Ty_odd, Ty_even, show (2 * e + 1 + 1) / 2 = e + 1 by omega, pow_succ]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    have hb : ((2 * m + 1) % 2 == 1) = true := by simp [hu]
    rw [hb]
    simp only [stepJD, if_pos hd, if_true]
    rw [show (3:ℤ) ^ j * (2 * m + 1) + 2 * e = 2 * (3 ^ j * m + t + e) + 1 by rw [ht]; ring,
      Ty_odd, Ty_odd, ht, show (2 * e + 1 - (2 * t + 1)) / 2 = e - t by omega]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
    have hb : ((2 * m + 1) % 2 == 1) = true := by simp [hu]
    rw [hb]
    simp only [stepJD, if_neg (show ¬ (2 * e + 1) % 2 = 0 by omega), if_true]
    rw [show (3:ℤ) ^ j * (2 * m + 1) + (2 * e + 1) = 2 * (3 ^ j * m + t + e + 1) by rw [ht]; ring,
      Ty_even, Ty_odd, pow_succ, ht,
      show (3 * (2 * e + 1) - (2 * t + 1) * 3) / 2 = 3 * e - 3 * t by omega]; ring

/-- **The role swap** (`j = 0`, `d` odd, `u` even): `T u = 3 T v + d'`. -/
theorem step_swap (d u : ℤ) (hs : swaps 0 d (u % 2 == 1) = true) :
    Ty u = 3 ^ (stepJD 0 d (u % 2 == 1)).1 * Ty (u + d) + (stepJD 0 d (u % 2 == 1)).2 := by
  simp [swaps] at hs
  obtain ⟨hd, hu⟩ := hs
  obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m := ⟨u / 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hb : ((2 * m) % 2 == 1) = false := by simp
  rw [hb]
  simp only [stepJD, if_neg (show ¬ (2 * e + 1) % 2 = 0 by omega), Bool.false_eq_true, if_false]
  rw [show 2 * m + (2 * e + 1) = 2 * (m + e) + 1 by ring, Ty_odd, Ty_even,
    show -3 * (2 * e + 1 + 1) / 2 = -3 * e - 3 by omega]; ring


/-- One step of the coupled pair: the state is driven by the parity of the first (lower) orbit. -/
def evolve (s : ℕ × ℤ) (p : ℤ × ℤ) : (ℕ × ℤ) × (ℤ × ℤ) :=
  (stepJD s.1 s.2 (p.1 % 2 == 1),
    if swaps s.1 s.2 (p.1 % 2 == 1) then (Ty p.2, Ty p.1) else (Ty p.1, Ty p.2))

/-- The coupling invariant `v = 3^j u + d`. -/
def Inv (s : ℕ × ℤ) (p : ℤ × ℤ) : Prop := p.2 = 3 ^ s.1 * p.1 + s.2

theorem evolve_inv (s : ℕ × ℤ) (p : ℤ × ℤ) (h : Inv s p) :
    Inv (evolve s p).1 (evolve s p).2 := by
  obtain ⟨j, d⟩ := s
  obtain ⟨u, v⟩ := p
  simp only [Inv] at h
  subst h
  by_cases hs : swaps j d (u % 2 == 1) = true
  · have hj : j = 0 := by simp [swaps] at hs; exact hs.1.1
    subst hj
    simp only [Inv, evolve, if_pos hs]
    simpa using step_swap d u hs
  · simp only [Bool.not_eq_true] at hs
    simp only [Inv, evolve, hs, Bool.false_eq_true, if_false]
    exact step_rel j d u hs

/-- `k` coupled steps. -/
def evolveN : ℕ → (ℕ × ℤ) → (ℤ × ℤ) → (ℕ × ℤ) × (ℤ × ℤ)
  | 0, s, p => (s, p)
  | k + 1, s, p => evolveN k (evolve s p).1 (evolve s p).2

/-- The parity word that drives the first `k` coupled steps. -/
def drivenWord : ℕ → (ℕ × ℤ) → (ℤ × ℤ) → List Bool
  | 0, _, _ => []
  | k + 1, s, p => (p.1 % 2 == 1) :: drivenWord k (evolve s p).1 (evolve s p).2

/-- Run the transducer along a word. -/
def runWord : (ℕ × ℤ) → List Bool → ℕ × ℤ
  | s, [] => s
  | s, b :: w => runWord (stepJD s.1 s.2 b) w

theorem evolveN_inv (k : ℕ) : ∀ (s : ℕ × ℤ) (p : ℤ × ℤ), Inv s p →
    Inv (evolveN k s p).1 (evolveN k s p).2 := by
  induction k with
  | zero => intro s p h; exact h
  | succ k ih => intro s p h; exact ih _ _ (evolve_inv s p h)

theorem evolveN_state (k : ℕ) : ∀ (s : ℕ × ℤ) (p : ℤ × ℤ),
    (evolveN k s p).1 = runWord s (drivenWord k s p) := by
  induction k with
  | zero => intro s p; rfl
  | succ k ih => intro s p; exact ih _ _

theorem evolveN_pair (k : ℕ) : ∀ (s : ℕ × ℤ) (p : ℤ × ℤ),
    (evolveN k s p).2 = (Ty^[k] p.1, Ty^[k] p.2) ∨ (evolveN k s p).2 = (Ty^[k] p.2, Ty^[k] p.1) := by
  induction k with
  | zero => intro s p; left; rfl
  | succ k ih =>
    intro s p
    have e : evolveN (k + 1) s p = evolveN k (evolve s p).1 (evolve s p).2 := rfl
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hs : swaps s.1 s.2 (p.1 % 2 == 1) = true
    · have h2 : (evolve s p).2 = (Ty p.2, Ty p.1) := by simp only [evolve, if_pos hs]
      rcases ih (evolve s p).1 (evolve s p).2 with h | h <;> rw [h, h2] <;> simp
    · have h2 : (evolve s p).2 = (Ty p.1, Ty p.2) := by simp only [evolve, if_neg hs]
      rcases ih (evolve s p).1 (evolve s p).2 with h | h <;> rw [h, h2] <;> simp

/-- **Merge criterion.** If `v = 3^j u + d` and the transducer, driven by the parities of the coupled
pair, reaches `(0,0)` after `k` steps, then `T^k u = T^k v`. -/
theorem merge_of_run_zero (j : ℕ) (d u v : ℤ) (k : ℕ) (h : v = 3 ^ j * u + d)
    (hrun : runWord (j, d) (drivenWord k (j, d) (u, v)) = (0, 0)) :
    Ty^[k] u = Ty^[k] v := by
  have hi := evolveN_inv k (j, d) (u, v) h
  rw [← evolveN_state] at hrun
  rw [hrun] at hi
  simp only [Inv, pow_zero, one_mul, add_zero] at hi
  rcases evolveN_pair k (j, d) (u, v) with hp | hp <;> rw [hp] at hi
  · exact hi.symm
  · exact hi

theorem shortcutStep_def' (x : ℕ) :
    shortcutStep x = if Even x then x / 2 else (3 * x + 1) / 2 := rfl

/-- `Ty` is the shortcut map conjugated by `x ↦ x + 1`. -/
theorem Ty_shift (x : ℕ) : Ty ((x : ℤ) + 1) = ((shortcutStep x : ℕ) : ℤ) + 1 := by
  rw [shortcutStep_def']
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (by exact ⟨m, rfl⟩)]
    rw [show ((m + m : ℕ) : ℤ) + 1 = 2 * (m : ℤ) + 1 by push_cast; ring, Ty_odd]
    rw [show (m + m) / 2 = m by omega]
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩)]
    rw [show ((2 * m + 1 : ℕ) : ℤ) + 1 = 2 * ((m : ℤ) + 1) by push_cast; ring, Ty_even]
    rw [show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega]
    push_cast; ring

theorem Ty_iter_shift (k x : ℕ) :
    Ty^[k] ((x : ℤ) + 1) = ((shortcutStep^[k] x : ℕ) : ℤ) + 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Ty_shift, ih, Function.iterate_succ_apply]

/-- **Merge criterion for the ledger's shortcut map.** If `x' + 1 = 3^j (x + 1) + d` and the driven
transducer reaches `(0,0)` within `k` steps, then `T^k x = T^k x'`. -/
theorem shortcut_merge_of_run_zero (j : ℕ) (d : ℤ) (x x' k : ℕ)
    (h : (x' : ℤ) + 1 = 3 ^ j * ((x : ℤ) + 1) + d)
    (hrun : runWord (j, d) (drivenWord k (j, d) ((x : ℤ) + 1, (x' : ℤ) + 1)) = (0, 0)) :
    shortcutStep^[k] x = shortcutStep^[k] x' := by
  have := merge_of_run_zero j d _ _ k h hrun
  rw [Ty_iter_shift, Ty_iter_shift] at this
  exact_mod_cast (add_right_cancel this)

/-! ## Theorem C4: the small box `j ≤ 3`, `|d| ≤ 60` -/

def certWords : List (List Bool) :=
  [
    [true, true, false, true, false, true, true, true, true, false], [false, true, true, false, true, true, true, true, true, false], [true, false, true, false, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, true, false], [false, true, true, false, true, true, true, true, true, false], [true, true, false, false, true, true, true, true, true, false], [true, false, false, true, true, true, true, true, true, false], [false, true, true, true, true, false, true, true, true, false],
    [true, true, false, true, true, false, true, true, true, false], [false, true, true, true, false, true, true, true, false, false], [true, false, true, true, false, true, true, true, false, false], [false, true, true, true, true, true, false, true, false], [true, true, true, true, false, false, true, true, true, false], [false, false, true, true, true, true, true, true, false, false], [false, false, true, true, true, true, true, true, false, false], [false, true, true, false, true, true, true, true, true, false],
    [true, true, false, false, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, false], [false, false, true, true, true, false, true, true, true, true, false], [true, true, true, false, true, true, true, false], [false, false, true, true, false, true, true, true, true, true, false], [true, false, true, true, true, false, true, true, false], [false, true, true, true, true, false, true, true, false],
    [true, true, false, true, true, false, true, true, false], [false, true, true, true, true, true, false, false], [true, false, true, true, true, true, false, false], [false, true, true, true, false, true, true, true, false], [true, true, true, true, true, false, true, false], [false, false, true, false, true, true, true, true, true, false, false], [true, false, true, false, true, true, true, true, false], [false, true, false, true, true, true, true, true, false],
    [false, true, false, true, true, true, true, true, false], [false, false, true, true, true, true, true, true, false], [true, false, true, true, false, true, true, true, false], [false, true, true, false, true, true, true, false, false], [true, true, true, false, false, true, true, true, false], [false, false, true, true, true, true, true, false, false], [true, false, false, true, true, true, true, true, false], [false, true, true, true, true, true, false],
    [true, true, false, true, true, true, false], [false, true, true, true, false, true, true, false], [true, false, true, true, false, true, true, false], [false, true, true, true, true, false, false], [true, true, true, true, false, true, false], [false, true, false, true, true, true, true, false], [false, false, true, true, true, true, true, false], [false, true, true, false, true, true, true, false],
    [true, true, false, false, true, true, true, false], [false, false, true, true, true, true, true, false], [true, false, true, true, true, false], [false, true, true, false, true, true, false], [true, true, true, false, true, false], [false, false, true, true, true, true, false], [true, false, false, true, true, true, false], [false, true, true, true, false],
    [true, true, false, true, false], [false, false, true, true, true, false], [true, false, true, false], [false, true, false], [], [true, true, false], [true, true, true, false], [true, false, true, true, true, false],
    [true, true, true, true, false], [true, true, true, true, false], [true, true, false, true, true, true, false], [true, false, true, true, true, true, false], [true, true, true, true, true, false], [true, true, true, false, true, true, false], [true, true, true, true, true, false], [true, false, true, true, true, true, true, false],
    [true, true, true, false, true, true, true, false], [false, false, true, false, true, true, true, false], [false, true, true, true, true, true, true, false], [true, true, false, true, true, true, true, false], [true, true, true, true, true, true, false], [true, true, true, true, true, false, false], [true, true, true, true, false, true, true, false], [true, true, true, true, false, true, true, false],
    [true, true, true, true, true, true, false], [true, true, true, true, true, true, false], [true, true, false, true, true, true, true, true, false], [true, false, true, true, true, true, true, false, false], [true, true, true, true, false, true, true, true, false], [true, true, true, false, true, true, true, false, false], [true, false, false, true, false, true, true, true, false], [true, false, true, true, true, true, true, true, false],
    [false, true, true, true, true, true, true, true, false], [true, true, false, true, true, true, true, true, false], [true, true, true, false, true, true, true, true, false], [false, true, false, true, true, false, false, true, true, true, false], [true, true, true, true, true, true, true, false], [true, true, true, true, false, true, true, true, false], [true, true, true, true, true, true, false, false], [true, true, true, true, true, true, false, false],
    [true, true, true, true, true, false, true, true, false], [true, true, true, true, true, false, true, true, false], [true, true, true, true, true, false, true, true, false], [false, true, false, false, true, false, true, true, true, true, false], [true, true, true, true, true, true, true, false], [true, false, true, true, true, false, true, true, true, true, false], [true, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, true, true, false],
    [true, true, true, false, true, true, true, true, true, false], [false, false, true, false, true, true, true, true, false, false], [false, true, true, true, true, true, true, true, false, false], [true, false, true, true, true, true, true, true, false, false], [true, true, true, true, true, false, true, true, true, false], [true, true, true, true, true, true, false, true, false], [true, true, true, true, false, true, true, true, false, false], [false, true, true, false, true, false, true, true, true, false],
    [true, true, false, false, true, false, true, true, true, false], [false, false, true, true, true, false, true, true, true, false], [true, true, false, true, true, true, true, true, true, false], [false, true, false, false, true, true, true, true, true, false], [false, true, true, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, true, true, false], [true, true, true, false, true, true, true, true, true, false], [true, true, true, false, true, true, true, true, true, false],
    [true, true, true, true, false, true, true, true, true, false], [true, false, false, true, false, true, true, true, true, false], [false, false, true, false, true, true, true, true, true, false], [true, true, true, false, true, true, false, true, false], [false, false, true, false, true, true, true, true, true, false], [false, true, false, false, true, true, true, true, true, false], [false, false, false, true, true, true, true, true, true, false], [false, false, true, true, true, false, true, true, true, false],
    [false, true, false, true, true, false, true, true, true, false], [false, true, true, false, true, false, true, true, true, false], [false, false, true, true, false, true, true, true, false, false], [true, true, true, true, false, true, false, true, false], [false, true, true, true, false, false, true, true, true, false], [true, false, true, true, false, false, true, true, true, false], [false, false, false, true, true, true, true, true, false, false], [false, false, true, false, true, true, true, true, false, false],
    [false, true, false, false, true, true, true, true, true, false], [true, false, false, false, true, true, true, true, true, false], [false, false, true, true, true, true, true, false], [true, false, false, true, true, true, true, false, true, false], [false, true, true, false, true, true, true, false], [true, false, true, false, true, true, true, false], [false, false, true, true, true, false, true, true, false], [true, true, false, false, true, true, true, false],
    [false, true, false, true, true, false, true, true, false], [true, false, false, true, true, false, true, true, false], [false, false, true, true, true, true, false, false], [true, true, true, true, true, false, false, true, false], [false, true, true, true, true, false, true, false], [true, false, true, true, true, false, true, false], [false, false, true, false, true, true, true, true, false], [true, true, false, true, true, false, true, false],
    [false, false, false, true, true, true, true, true, false], [true, false, false, false, true, true, true, true, false], [false, false, true, true, false, true, true, true, false], [true, true, true, false, true, false, true, false], [false, true, true, false, false, true, true, true, false], [true, false, true, false, false, true, true, true, false], [false, false, false, true, true, true, true, true, false], [false, false, true, true, true, true, false, true, false],
    [false, true, false, true, true, true, false], [true, false, false, true, true, true, false], [false, false, true, true, false, true, true, false], [true, true, true, true, false, false, true, false], [false, true, true, true, false, true, false], [true, false, true, true, false, true, false], [false, false, false, true, true, true, true, false], [true, true, false, true, false, true, false],
    [false, true, false, false, true, true, true, false], [true, false, false, false, true, true, true, false], [false, false, true, true, true, false], [true, true, true, false, false, true, false], [false, true, true, false, true, false], [true, false, true, false, true, false], [false, false, false, true, true, true, false], [true, true, false, false, true, false],
    [false, true, false, true, false], [true, false, false, true, false], [false, false, true, false], [false, false, false, true, false], [false], [true, false], [true, false, false], [true, true, false],
    [false, true, true, true, false], [true, true, false, false], [true, false, true, true, false], [true, true, true, false], [true, true, false, true, false], [true, false, true, true, true, false], [false, true, true, true, true, false], [true, true, true, false, false],
    [true, true, true, false, false], [true, true, false, true, true, false], [false, true, false, true, true, true, true, false], [true, true, true, true, false], [false, true, true, true, true, true, false], [true, true, true, false, true, false], [true, false, true, true, true, false, false], [true, true, false, true, true, true, false],
    [false, true, true, true, true, true, false], [false, true, true, true, true, true, false], [true, false, true, true, true, true, false], [true, true, true, true, false, false], [true, true, false, true, true, true, false], [true, true, true, true, false, false], [true, true, true, false, false, true, true, false], [true, true, true, false, true, true, false],
    [true, true, true, false, true, true, false], [false, true, false, true, true, true, true, true, false], [false, true, true, false, true, true, true, true, false], [true, true, true, true, true, false], [true, true, true, true, false, false, false], [true, false, true, true, true, true, true, false], [false, true, true, true, true, true, false, false], [true, true, true, true, false, true, false],
    [true, true, true, true, false, true, false], [true, true, false, true, true, true, false, false], [true, true, false, true, true, true, false, false], [true, true, true, false, true, true, true, false], [false, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, false], [false, true, true, true, true, true, true, false], [true, false, true, true, true, true, true, false],
    [true, true, true, false, true, false, true, true, false], [true, true, false, true, true, true, true, false], [false, true, false, true, true, true, true, true, false, false], [true, true, true, true, true, false, false], [true, true, true, true, false, false, true, false, false], [true, true, true, false, true, true, true, false], [true, true, true, true, false, true, false, false], [true, true, true, true, true, false, false],
    [true, true, true, true, true, false, false], [true, true, true, true, false, false, true, true, false], [false, true, false, true, true, true, true, true, true, false], [true, true, true, true, false, true, true, false], [true, true, true, false, true, true, false, true, false], [true, true, true, true, false, true, true, false], [false, true, true, false, true, true, true, true, true, false], [false, true, true, false, true, true, true, true, true, false],
    [false, true, true, true, false, true, true, true, true, false], [false, true, true, true, false, true, true, true, true, false], [true, true, false, true, true, true, false, false, true, false], [false, false, false, false, true, true, true, true, true, false], [true, false, true, false, true, true, false, true, false], [false, true, false, false, false, true, true, true, true, false], [true, true, true, true, false, false, true, false, true, false], [false, false, false, true, true, false, true, true, true, false],
    [false, false, true, false, true, false, true, true, true, false], [false, true, true, true, false, true, false, true, false], [true, true, false, false, true, true, false, true, false], [false, false, true, true, false, false, true, true, true, false], [true, false, true, true, false, true, false, true, false], [false, true, false, true, false, false, true, true, true, false], [true, true, true, false, true, true, false, false, true, false], [false, false, false, false, true, true, true, true, true, false],
    [true, false, false, true, false, false, true, true, true, false], [false, false, false, true, true, true, true, false, true, false], [true, true, false, true, false, true, false, true, false], [false, false, true, false, true, true, true, false], [true, false, true, false, false, false, true, true, true, false], [false, true, false, false, true, true, true, false], [false, true, true, false, true, true, true, false, false, true, false], [false, false, false, true, true, false, true, true, false],
    [true, false, false, false, true, true, true, false], [false, true, true, true, true, false, false, true, false], [true, false, false, true, false, true, true, false, true, false], [false, false, true, true, true, false, true, false], [true, false, true, true, true, false, false, true, false], [false, true, false, true, true, false, true, false], [true, true, true, false, false, true, false, true, false], [false, false, false, false, true, true, true, true, false],
    [true, false, false, true, true, false, true, false], [false, true, true, false, true, false, true, false], [true, true, false, true, true, false, false, true, false], [false, false, true, false, false, true, true, true, false], [true, false, true, false, true, false, true, false], [false, true, false, false, false, true, true, true, false], [true, true, true, true, false, true, false, false, true, false], [false, false, false, true, true, true, false],
    [false, false, true, false, true, true, false, true, false], [false, true, true, true, false, false, true, false], [true, true, false, false, true, false, true, false], [false, false, true, true, false, true, false], [true, false, true, true, false, false, true, false], [false, true, false, true, false, true, false], [true, true, true, false, true, false, false, true, false], [false, false, false, false, true, true, true, false],
    [true, false, false, true, false, true, false], [false, true, true, false, false, true, false], [true, true, false, true, false, false, true, false], [false, false, true, false, true, false], [true, false, true, false, false, true, false], [false, true, false, false, true, false], [false, true, true, false, true, false, false, true, false], [false, false, false, true, false],
    [true, false, false, false, true, false], [false, false, false, false, true, false], [false, true, false, false, false, true, false], [false, false], [false, false, false], [false, true, false], [true, false, true, false, false, false, true, false], [false, true, false, false],
    [true, false, false], [false, true, true, false], [true, false, false, false], [false, false, true, true, true, false], [true, false, true, false], [false, true, true, false, false], [false, true, true, false, false], [false, true, false, true, true, false],
    [true, false, true, false, false], [false, true, true, true, false], [true, true, false, false], [false, true, true, false, true, false], [true, false, true, true, false], [false, true, false, true, true, true, false], [true, true, false, false, false], [true, true, false, false, false],
    [false, false, true, true, true, true, false], [false, true, true, true, false, false], [true, true, false, true, false], [false, true, true, true, false, false], [true, false, true, true, false, false], [false, true, true, false, true, true, false], [true, false, true, true, false, false], [true, false, true, false, false, true, true, false],
    [true, false, true, false, true, true, false], [false, true, true, true, true, false], [true, true, false, true, false, false], [true, true, false, false, true, false, false], [true, false, true, true, true, false], [false, true, true, true, false, true, false], [true, true, true, false, false], [true, true, false, false, true, true, false],
    [true, false, true, true, false, true, false], [true, false, true, true, false, true, false], [true, true, false, true, true, false], [true, true, false, true, false, false, false], [false, true, true, false, true, true, false, false], [false, false, true, true, true, true, true, false], [true, true, true, false, false, false], [true, true, false, true, false, true, false],
    [true, true, true, false, false, false], [false, true, true, true, true, false, false], [true, false, false, true, true, true, true, false], [false, true, true, false, true, true, true, false], [true, false, true, true, true, false, false], [false, true, true, true, true, false, false], [true, true, true, false, true, false], [true, true, true, false, false, false, false],
    [true, false, true, true, true, false, false], [true, false, true, true, true, false, false], [true, true, false, true, true, false, false], [true, true, true, false, false, true, false], [true, false, true, true, false, true, true, false], [true, true, false, true, false, true, false, false], [true, true, false, true, true, false, false], [true, true, false, true, true, false, false],
    [true, true, false, true, false, false, true, true, false], [false, true, true, true, true, true, false], [true, true, false, true, false, true, true, false], [true, false, false, true, true, true, false, false, true, false], [false, false, true, true, false, true, false, true, false], [false, false, false, false, true, false, true, true, true, false], [false, true, true, false, true, true, false, false, true, false], [true, false, true, true, false, false, true, false, true, false],
    [false, false, false, true, false, false, true, true, true, false], [true, false, true, false, false, true, true, true, false, false, true, false], [false, true, false, true, false, true, false, true, false], [true, false, false, false, true, true, false, true, false], [false, false, true, false, false, false, true, true, true, false], [false, false, false, true, true, true, true, false, false, true, false], [false, true, true, true, true, false, true, false, false, true, false], [true, false, true, false, true, true, false, false, true, false],
    [false, false, false, false, true, true, true, false], [false, false, true, false, true, true, true, false, false, true, false], [false, false, false, true, false, true, true, false, true, false], [true, false, false, true, false, true, false, true, false], [false, false, true, true, true, false, false, true, false], [false, false, false, false, false, false, true, true, true, true, false], [false, true, true, false, false, true, false, true, false], [false, true, false, false, true, true, true, false, false, true, false],
    [false, false, false, true, true, false, true, false], [true, true, false, true, false, false, true, false, true, false], [false, true, false, true, true, false, false, true, false], [true, false, false, false, false, false, true, true, true, false], [false, false, true, false, true, false, true, false], [false, false, false, true, false, false, false, true, true, true, false], [false, true, true, true, false, true, false, false, true, false], [true, false, true, false, false, true, false, true, false],
    [false, false, false, false, false, true, true, true, false], [true, true, false, false, true, true, false, false, true, false], [false, true, false, false, true, false, true, false], [true, false, false, true, true, false, false, true, false], [false, false, true, true, false, false, true, false], [false, false, false, false, true, true, false, true, false], [false, true, true, false, true, false, false, true, false], [true, false, true, true, false, true, false, false, true, false],
    [false, false, false, true, false, true, false], [false, false, true, true, true, false, true, false, false, true, false], [false, true, false, true, false, false, true, false], [true, false, false, false, true, false, true, false], [false, false, true, false, false, true, false], [false, false, false, true, true, false, false, true, false], [false, false, true, true, false, true, false, false, true, false], [true, false, true, false, true, false, false, true, false],
    [false, false, false, false, true, false], [false, false, true, false, true, false, false, true, false], [false, true, false, false, false, true, false], [true, false, false, true, false, false, true, false], [false, false, false, false, false, true, false], [false, false, false, false, false, true, false], [false, false, true, false, false, false, true, false], [false, true, false, false, true, false, false, true, false],
    [false, false, false], [false, false, false, true, false, false, false, true, false], [false, false, false, false], [true, false, false, false, false, true, false], [false, false, true, false], [false, false, false, true, false], [false, true, false, true, false, false, false, true, false], [true, false, true, false, false, false, true, false],
    [false, false, true, false, false], [false, false, true, false, false], [false, true, false, false], [true, false, false, false, false, false, true, false], [false, false, true, true, false], [false, false, false, false, true, true, true, false], [false, true, false, false, false], [false, true, false, false, false],
    [false, false, false, true, true, true, false], [false, false, false, true, true, false, false], [false, true, false, true, false], [true, false, false, false], [false, false, true, true, false, false], [false, false, false, true, true, true, false], [false, false, true, true, false, false], [true, false, false, false, false],
    [true, false, false, false, false], [false, false, true, false, true, true, false], [false, true, false, true, false, false], [true, false, false, true, false], [false, false, true, true, true, false], [true, false, false, false, true, false], [false, true, true, false, false], [false, true, false, false, true, true, false],
    [false, false, true, true, false, true, false], [false, false, true, true, false, true, false], [false, true, false, true, true, false], [true, false, false, true, false, false], [true, false, false, false, true, false, false], [true, false, false, true, false, false], [false, true, true, false, false, false], [true, false, true, false, false],
    [false, true, true, false, false, false], [false, false, true, false, true, false, true, true, false], [false, false, false, true, true, true, true, false], [true, false, false, true, true, false], [false, false, true, true, true, false, false], [false, true, false, false, true, true, false, false], [false, true, true, false, true, false], [true, false, true, false, false, false],
    [false, false, true, true, true, false, false], [true, false, true, false, false, false], [false, true, false, true, true, false, false], [false, true, true, false, false, true, false], [false, false, true, true, false, true, true, false], [false, true, false, true, false, true, false, false], [false, true, false, true, true, false, false], [true, false, true, false, true, false],
    [true, false, true, false, false, false, false], [true, true, false, false, false], [false, true, false, true, false, true, true, false], [true, false, false, true, true, false, false], [false, false, true, true, true, true, false], [true, false, false, false, true, true, true, false], [false, true, true, false, true, false, false], [true, false, false, true, true, false, false],
    [true, false, false, true, true, false, false], [true, true, false, false, false, false], [false, true, false, true, true, true, false], [true, true, false, false, false, false]]


/-- Certificate word for `(j, d)` with `d = i - 60`. -/
def certWord (j i : ℕ) : List Bool := certWords.getD (j * 121 + i) []

theorem cert_ok : ((List.range 4).all fun j => (List.range 121).all fun i =>
    decide ((certWord j i).length ≤ 12) && runWord (j, (i : ℤ) - 60) (certWord j i) == (0, 0)) = true := by
  decide +kernel

/-- **Theorem C4 (finite check).** Every state with `j ≤ 3` and `|d| ≤ 60` has a parity word of
length at most 12 along which the transducer reaches the merge state `(0,0)`. -/
theorem small_box_merge_word (j : ℕ) (d : ℤ) (hj : j ≤ 3) (hd : |d| ≤ 60) :
    ∃ w : List Bool, w.length ≤ 12 ∧ runWord (j, d) w = (0, 0) := by
  have hc := cert_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  rw [abs_le] at hd
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 121 ∧ d = (i : ℤ) - 60 :=
    ⟨(d + 60).toNat, by omega, by omega⟩
  exact ⟨certWord j i, (hc j (by omega) i hi).1, (hc j (by omega) i hi).2⟩

end CollatzConjecture.CouplingTransducerMerge
