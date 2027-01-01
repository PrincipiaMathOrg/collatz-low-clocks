import Mathlib.Tactic
import Collatz.Community.Ledger.OwnerRestartMerge
import Collatz.Community.Ledger.Row314CostedPointed

/-!
# Selected owner merger at `37 + n`, exact split in the other parity

Part `lean-41ae9ea59946`, from note `n-16a4bfc66d`.

For `D = 55162036107 + 3^24 * j = 2^n * w` with `w` odd,
`Y = 3^n * w`, `k = 50 + 256 * j`, `t = 161466 + 10319560704 * k`,
`h = 8 * t + 7`, `B = 82 + 288 * h = parent h`, the two owner arms
satisfy `(T^[35] B, T^[35] (9B-1)) = (3D-1, D-1)`, hence
`(T^[35+n] B, T^[35+n] (9B-1)) = (3Y-1, Y-1)`.  If `Y % 4 = 3`
the first equal-clock meeting is at `37 + n`, so
`Row314CommonRank.Paid W h` for every `W`.  If `Y % 4 = 1` the
pair at `37 + n` is `(9x+2, x)` with `x = Y / 4`, and
`Row314CostedPointed.Residual` forces this split branch together
with no equal-clock meeting at any later clock.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 50000

namespace CollatzConjecture.SelectedOwnerMerger

open CollatzConjecture.Row314CommonRank (parent Paid)
open CollatzConjecture.OwnerRestartMerge (merge_two_steps restart_two_steps)

attribute [local instance] Classical.propDecidable

/-- The selected owner height. -/
def hOf (j : ℕ) : ℕ :=
  8 * (161466 + 10319560704 * (50 + 256 * j)) + 7

/-- The selected owner parent `B = 82 + 288 * h`. -/
def BOf (j : ℕ) : ℕ := 82 + 288 * hOf j

/-- The clock-35 denominator form. -/
def DOf (j : ℕ) : ℕ := 55162036107 + 3 ^ 24 * j

theorem parent_hOf (j : ℕ) : parent (hOf j) = BOf j := rfl

/-- The two arms at clock 35.  The stride of `B` in `j` is
`6086724572676096 = 2^35 * 177147`, so the 35-step affine replay
is uniform in `j`. -/
theorem pair_at_35 (j : ℕ) :
    shortcutStep^[35] (BOf j) = 3 * DOf j - 1
      ∧ shortcutStep^[35] (9 * BOf j - 1) = DOf j - 1 := by
  constructor
  · have addr : BOf j = 1188813765120562 + 2 ^ 35 * (177147 * j) := by
      unfold BOf hOf
      ring
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[35] 1188813765120562 = 165486108320 by
        decide +kernel,
      show shortcutSlope 35 1188813765120562 = 4782969 by decide +kernel]
    unfold DOf
    omega
  · have addr : 9 * BOf j - 1
        = (9 * 1188813765120562 - 1) + 2 ^ 35 * (9 * 177147 * j) := by
      unfold BOf hOf
      omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[35] (9 * 1188813765120562 - 1) = 55162036106 by
        decide +kernel,
      show shortcutSlope 35 (9 * 1188813765120562 - 1) = 177147 by
        decide +kernel]
    unfold DOf
    omega

/-- Simultaneous odd steps: `(3D-1, D-1)` with `D = 2^n * w`
reaches `(3Y-1, Y-1)`, `Y = 3^n * w`, in `n` steps. -/
theorem pair_pow : ∀ (n w : ℕ), 0 < w →
    shortcutStep^[n] (3 * (2 ^ n * w) - 1) = 3 * (3 ^ n * w) - 1
      ∧ shortcutStep^[n] (2 ^ n * w - 1) = 3 ^ n * w - 1 := by
  intro n
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hpos : 1 ≤ 2 ^ n * w :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : 2 ^ (n + 1) * w = 2 * (2 ^ n * w) := by
      rw [pow_succ]; ring
    have e2 : 2 ^ n * (3 * w) = 3 * (2 ^ n * w) := by ring
    have hstep1 : shortcutStep (3 * (2 ^ (n + 1) * w) - 1)
        = 3 * (2 ^ n * (3 * w)) - 1 := by
      rw [e1, e2, OwnerRestartMerge.step_odd]
      · omega
      · rintro ⟨r, hr⟩
        omega
    have hstep2 : shortcutStep (2 ^ (n + 1) * w - 1)
        = 2 ^ n * (3 * w) - 1 := by
      rw [e1, e2, OwnerRestartMerge.step_odd]
      · omega
      · rintro ⟨r, hr⟩
        omega
    obtain ⟨ih1, ih2⟩ := ih (3 * w) (by omega)
    constructor
    · rw [Function.iterate_succ_apply, hstep1, ih1, pow_succ]
      ring_nf
    · rw [Function.iterate_succ_apply, hstep2, ih2, pow_succ]
      ring_nf

/-- The two arms at clock `35 + n`. -/
theorem pair_at_35_add {j n w : ℕ} (hw : 0 < w) (hD : DOf j = 2 ^ n * w) :
    shortcutStep^[35 + n] (BOf j) = 3 * (3 ^ n * w) - 1
      ∧ shortcutStep^[35 + n] (9 * BOf j - 1) = 3 ^ n * w - 1 := by
  obtain ⟨h1, h2⟩ := pair_at_35 j
  obtain ⟨hp1, hp2⟩ := pair_pow n w hw
  have hclock : ∀ x : ℕ, shortcutStep^[35 + n] x
      = shortcutStep^[n] (shortcutStep^[35] x) := by
    intro x
    rw [show 35 + n = n + 35 by omega, Function.iterate_add_apply]
  constructor
  · rw [hclock, h1, hD]
    exact hp1
  · rw [hclock, h2, hD]
    exact hp2

/-- Merge branch: the arms agree at clock `37 + n`. -/
theorem pair_merge {j n w : ℕ} (hw : 0 < w) (hD : DOf j = 2 ^ n * w)
    (hY : (3 ^ n * w) % 4 = 3) :
    shortcutStep^[37 + n] (BOf j)
      = shortcutStep^[37 + n] (9 * BOf j - 1) := by
  obtain ⟨h1, h2⟩ := pair_at_35_add hw hD
  have hclock : ∀ x : ℕ, shortcutStep^[37 + n] x
      = shortcutStep^[2] (shortcutStep^[35 + n] x) := by
    intro x
    rw [show 37 + n = 2 + (35 + n) by omega, Function.iterate_add_apply]
  rw [hclock, hclock, h1, h2]
  exact merge_two_steps hY

/-- Split branch: the pair at clock `37 + n` is `(9x+2, x)`,
`x = Y / 4`. -/
theorem pair_split {j n w : ℕ} (hw : 0 < w) (hD : DOf j = 2 ^ n * w)
    (hY : (3 ^ n * w) % 4 = 1) :
    shortcutStep^[37 + n] (BOf j) = 9 * ((3 ^ n * w) / 4) + 2
      ∧ shortcutStep^[37 + n] (9 * BOf j - 1) = (3 ^ n * w) / 4 := by
  obtain ⟨h1, h2⟩ := pair_at_35_add hw hD
  have hclock : ∀ x : ℕ, shortcutStep^[37 + n] x
      = shortcutStep^[2] (shortcutStep^[35 + n] x) := by
    intro x
    rw [show 37 + n = 2 + (35 + n) by omega, Function.iterate_add_apply]
  rw [hclock, hclock, h1, h2]
  exact restart_two_steps hY

/-- No equal-clock meeting before `37 + n`: determinism would
preserve an earlier equality to the distinct pair at `35 + n`. -/
theorem no_meeting_before {j n w : ℕ} (hw : w % 2 = 1)
    (hD : DOf j = 2 ^ n * w) :
    ∀ t < 37 + n,
      shortcutStep^[t] (BOf j) ≠ shortcutStep^[t] (9 * BOf j - 1) := by
  intro t ht heq
  obtain ⟨h1, h2⟩ := pair_at_35_add (by omega) hD
  have hYodd : (3 ^ n * w) % 2 = 1 := by
    have h3 : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, h3 n, hw]
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ n * w = 2 * s + 1 :=
    ⟨(3 ^ n * w) / 2, by omega⟩
  have h36 : t ≤ 36 + n := by omega
  have key : shortcutStep^[36 + n] (BOf j)
      = shortcutStep^[36 + n] (9 * BOf j - 1) := by
    have hcongr := congrArg (shortcutStep^[(36 + n) - t]) heq
    simpa only [← Function.iterate_add_apply,
      Nat.sub_add_cancel h36] using hcongr
  have h1' : shortcutStep^[36 + n] (BOf j) = 3 * s + 1 := by
    rw [show 36 + n = (35 + n) + 1 by omega,
      Function.iterate_succ_apply', h1, hs,
      OwnerRestartMerge.step_even (show Even (3 * (2 * s + 1) - 1) from
        ⟨3 * s + 1, by omega⟩)]
    omega
  have h2' : shortcutStep^[36 + n] (9 * BOf j - 1) = s := by
    rw [show 36 + n = (35 + n) + 1 by omega,
      Function.iterate_succ_apply', h2, hs,
      OwnerRestartMerge.step_even (show Even (2 * s + 1 - 1) from
        ⟨s, by omega⟩)]
    omega
  rw [h1', h2'] at key
  omega

/-- Merge branch owners are `Paid` for every weight. -/
theorem paid_of_merge {W : ℕ → ℕ} {j n w : ℕ} (hw : 0 < w)
    (hD : DOf j = 2 ^ n * w) (hY : (3 ^ n * w) % 4 = 3) :
    Paid W (hOf j) := by
  refine Or.inl ⟨37 + n, ?_⟩
  rw [parent_hOf]
  exact pair_merge hw hD hY

/-- `Y = 3^n * w` is odd when `w` is odd. -/
theorem Y_odd {n w : ℕ} (hw : w % 2 = 1) : (3 ^ n * w) % 2 = 1 := by
  have h3 : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.mul_mod, h3 n, hw]

/-- Residual forces the split branch and no equal-clock meeting
at any clock from `37 + n` on. -/
theorem residual_forces_split {s : ℕ} {fee : ℕ → ℕ}
    {F Keep Extra : ℕ → Prop} {j n w : ℕ} (hw : w % 2 = 1)
    (hD : DOf j = 2 ^ n * w)
    (res : Row314CostedPointed.Residual s fee F Keep Extra (hOf j)) :
    (3 ^ n * w) % 4 = 1
      ∧ shortcutStep^[37 + n] (BOf j) = 9 * ((3 ^ n * w) / 4) + 2
      ∧ shortcutStep^[37 + n] (9 * BOf j - 1) = (3 ^ n * w) / 4
      ∧ ∀ t : ℕ, shortcutStep^[37 + n + t] (BOf j)
          ≠ shortcutStep^[37 + n + t] (9 * BOf j - 1) := by
  have hnotpaid := res.2.2.2.1
  have hYodd : (3 ^ n * w) % 2 = 1 := Y_odd hw
  have hY4 : (3 ^ n * w) % 4 = 1 ∨ (3 ^ n * w) % 4 = 3 := by omega
  have hsplit : (3 ^ n * w) % 4 = 1 := by
    rcases hY4 with h | h
    · exact h
    · exact absurd (paid_of_merge (by omega) hD h) hnotpaid
  obtain ⟨hs1, hs2⟩ := pair_split (by omega) hD hsplit
  refine ⟨hsplit, hs1, hs2, ?_⟩
  intro t heq
  apply hnotpaid
  refine Or.inl ⟨37 + n + t, ?_⟩
  rw [parent_hOf]
  exact heq

#print axioms pair_at_35
#print axioms pair_at_35_add
#print axioms pair_merge
#print axioms pair_split
#print axioms no_meeting_before
#print axioms paid_of_merge
#print axioms residual_forces_split

end CollatzConjecture.SelectedOwnerMerger
