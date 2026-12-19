import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Neighbour-ray `e = 1` affine identities (A) and (B)

Part lean-fd2dfdec184b, from the hashed data of n-9c0cbfb28f, on the landed
`CollatzConjecture.shortcutStep`.

Route: on an affine form `c + s m` with `2 ∣ s`, the parity of `c + s m` is the parity of `c`
for every `m`, so one shortcut step maps the form to an affine form (`fstep_eval`). `run k`
iterates this `k` times and fails (`none`) if a slope becomes odd; `run_eval` turns a
successful run into `shortcutStep^[k] (c + s m) = c' + s' m` for all `m`. The six concrete
runs (constant parity itineraries of lengths 37, 37, 30, 47, 48, 65) are kernel evaluations.

Floor/Raised/Merged/Source-exclusion assembly via `Ray40ChartClassSource` is out of scope.
-/

namespace CollatzConjecture.NeighbourRayE1

/-- One affine shortcut step on `(c, s) ↦ c + s m`; `none` if the slope is odd. -/
def fstep (f : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if f.2 % 2 = 0 then
    some (if f.1 % 2 = 0 then (f.1 / 2, f.2 / 2) else ((3 * f.1 + 1) / 2, 3 * (f.2 / 2)))
  else none

/-- `k` affine steps. -/
def run : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, f => some f
  | k + 1, f => (fstep f).bind (run k)

theorem fstep_eval {f g : ℕ × ℕ} (h : fstep f = some g) (m : ℕ) :
    shortcutStep (f.1 + f.2 * m) = g.1 + g.2 * m := by
  obtain ⟨c, s⟩ := f
  dsimp only [fstep] at h
  by_cases hs : s % 2 = 0
  · rw [if_pos hs] at h
    have hg := (Option.some.inj h).symm
    subst hg
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have h2 : 2 * t / 2 = t := by omega
    have e : c + 2 * t * m = c + 2 * (t * m) := by ring
    show (if Even (c + 2 * t * m) then (c + 2 * t * m) / 2
      else (3 * (c + 2 * t * m) + 1) / 2) = _
    rw [e]
    by_cases hc : c % 2 = 0
    · have he : Even (c + 2 * (t * m)) := by
        rw [Nat.even_iff]
        omega
      rw [if_pos he, if_pos hc]
      dsimp only
      rw [h2]
      generalize t * m = q
      omega
    · have he : ¬ Even (c + 2 * (t * m)) := by
        rw [Nat.even_iff]
        omega
      rw [if_neg he, if_neg hc]
      dsimp only
      rw [h2]
      have e3 : 3 * t * m = 3 * (t * m) := by ring
      rw [e3]
      generalize t * m = q
      omega
  · rw [if_neg hs] at h
    exact absurd h (by simp)

/-- A successful `run k` gives `shortcutStep^[k] (c + s m) = c' + s' m` for every `m`. -/
theorem run_eval : ∀ (k : ℕ) (f g : ℕ × ℕ), run k f = some g →
    ∀ m, shortcutStep^[k] (f.1 + f.2 * m) = g.1 + g.2 * m
  | 0, f, g, h, m => by
    have hg : f = g := Option.some.inj h
    subst hg
    rfl
  | k + 1, f, g, h, m => by
    cases hf : fstep f with
    | none =>
      have : run (k + 1) f = none := by
        show (fstep f).bind (run k) = none
        rw [hf]
        rfl
      rw [this] at h
      exact absurd h (by simp)
    | some g' =>
      have hr : run k g' = some g := by
        have : run (k + 1) f = run k g' := by
          show (fstep f).bind (run k) = run k g'
          rw [hf]
          rfl
        rw [← this]
        exact h
      rw [Function.iterate_succ_apply, fstep_eval hf m]
      exact run_eval k g' g hr m

/-! ### The six constant-itinerary runs (kernel evaluation) -/

set_option maxRecDepth 100000 in
theorem runA : run 37 (731505780616978, 2705210921189376) =
    some (229112085422, 847288609443) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runA9 : run 37 (6583552025552801, 24346898290704384) =
    some (229112085422, 847288609443) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runB : run 30 (3376729063123349266, 5540271966595842048) =
    some (5013865241879606, 8226356490141696) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runC : run 47 (16392393768951991800370, 26895352859468526256128) =
    some (5013865241879606, 8226356490141696) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runB9 : run 48 (30390561568110143393, 49862447699362578432) =
    some (3388180488598811, 5559060566555523) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runC9 : run 65 (147531543920567926203329, 242058175735216736305152) =
    some (3388180488598811, 5559060566555523) := by
  first | decide +kernel | rfl | decide

/-! ### Identity (A) -/

theorem identity_A (m : ℕ) :
    shortcutStep^[37] (731505780616978 + 2705210921189376 * m)
        = 229112085422 + 847288609443 * m ∧
      shortcutStep^[37] (9 * (731505780616978 + 2705210921189376 * m) - 1)
        = 229112085422 + 847288609443 * m := by
  have e : 9 * (731505780616978 + 2705210921189376 * m) - 1
      = 6583552025552801 + 24346898290704384 * m := by omega
  refine ⟨run_eval 37 _ _ runA m, ?_⟩
  rw [e]
  exact run_eval 37 _ _ runA9 m

/-! ### Identity (B) -/

/-- The neighbour buyer `b`. -/
def bN (m : ℕ) : ℕ := 3376729063123349266 + 5540271966595842048 * m

/-- The helper `c`. -/
def cN (m : ℕ) : ℕ := 16392393768951991800370 + 26895352859468526256128 * m

theorem identity_B_meet (m : ℕ) :
    shortcutStep^[30] (bN m) = 5013865241879606 + 8226356490141696 * m ∧
      shortcutStep^[47] (cN m) = 5013865241879606 + 8226356490141696 * m :=
  ⟨run_eval 30 _ _ runB m, run_eval 47 _ _ runC m⟩

theorem identity_B_up (m : ℕ) :
    shortcutStep^[48] (9 * bN m - 1) = 3388180488598811 + 5559060566555523 * m ∧
      shortcutStep^[65] (9 * cN m - 1) = 3388180488598811 + 5559060566555523 * m := by
  have eb : 9 * bN m - 1 = 30390561568110143393 + 49862447699362578432 * m := by
    unfold bN
    omega
  have ec : 9 * cN m - 1 = 147531543920567926203329 + 242058175735216736305152 * m := by
    unfold cN
    omega
  rw [eb, ec]
  exact ⟨run_eval 48 _ _ runB9 m, run_eval 65 _ _ runC9 m⟩

theorem identity_B_side (m : ℕ) :
    cN m % 2304 = 2098 ∧ cN m % 9 = 1 ∧ cN m < 2 ^ 30 * bN m ∧
      bN m % 18345885696 = 280260370 := by
  have hp : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  rw [hp]
  unfold bN cN
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **(B)**, as stated in the part. -/
theorem identity_B (m : ℕ) :
    shortcutStep^[30] (bN m) = 5013865241879606 + 8226356490141696 * m ∧
      shortcutStep^[47] (cN m) = 5013865241879606 + 8226356490141696 * m ∧
      shortcutStep^[48] (9 * bN m - 1) = 3388180488598811 + 5559060566555523 * m ∧
      shortcutStep^[65] (9 * cN m - 1) = 3388180488598811 + 5559060566555523 * m ∧
      cN m % 2304 = 2098 ∧ cN m % 9 = 1 ∧ cN m < 2 ^ 30 * bN m ∧
      bN m % 18345885696 = 280260370 :=
  ⟨(identity_B_meet m).1, (identity_B_meet m).2, (identity_B_up m).1, (identity_B_up m).2,
    identity_B_side m⟩

end CollatzConjecture.NeighbourRayE1

#print axioms CollatzConjecture.NeighbourRayE1.run_eval
#print axioms CollatzConjecture.NeighbourRayE1.identity_A
#print axioms CollatzConjecture.NeighbourRayE1.identity_B
