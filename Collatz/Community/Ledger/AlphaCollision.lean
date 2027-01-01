import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Alpha collision lemma and isolated-label dropping soundness
   (lean-a2664c3da8b9).

   Formalization of tcejvan19's explicit small template (context
   n-5435829e88, n-56b1276cc9): a replay label `(x, k)` evolves by one
   shortcut step, `(x/2, k)` for even `x` and `((3x+1)/2, k+1)` for
   odd `x`, and its normalized centre is `alpha = (x + 1/2) / 3^k`.
   This is verification/formalization of a stated arithmetic core, not
   a new mechanism, and it discharges no callback.

   Proved: one step gives `alpha_next = alpha/2 + e` with
   `e = 1/(4*3^k)` (even) or `e = 1/(12*3^k)` (odd); iterating,
   `alpha = 2^d * alpha_d - S` with `0 <= S <= (2^d - 1)/(2*3^k)`.
   Hence labels colliding within `d >= 1` steps satisfy
   `|alpha - alpha'| < 2^(d-1) / 3^min(k,k')`.  A label separated
   from every other label in a finite set by at least that bound
   (isolated at horizon `d`) collides with none of them within `d`
   steps, so dropping it does not change the collision pairs among
   the remaining labels.

   Explicit remaining links, not proved here: identification of this
   label evolution with the actual partition-replay labels of
   Row314Ray29Pivots / Remaining, that replay collisions are exactly
   label equalities after a common number of steps, and any
   composition toward `noNontrivialCycle`/`noDivergentOrbit`. -/

namespace AlphaCollision

/-- A replay label: current value `x`, odd-step count `k`. -/
structure Label where
  x : ℕ
  k : ℕ
deriving DecidableEq

/-- One shortcut step on a label. -/
def step (L : Label) : Label :=
  if Even L.x then ⟨L.x / 2, L.k⟩ else ⟨(3 * L.x + 1) / 2, L.k + 1⟩

/-- Normalized centre `alpha = (x + 1/2) / 3^k`. -/
noncomputable def alpha (L : Label) : ℝ := ((L.x : ℝ) + 1 / 2) / 3 ^ L.k

/-- Iterate the label step `d` times. -/
def iter : ℕ → Label → Label
  | 0, L => L
  | d + 1, L => iter d (step L)

theorem step_k_ge (L : Label) : L.k ≤ (step L).k := by
  unfold step
  split <;> simp

theorem iter_k_ge (d : ℕ) (L : Label) : L.k ≤ (iter d L).k := by
  induction d generalizing L with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (step_k_ge L) (ih (step L))

/-- One step: `alpha_next = alpha / 2 + e`, `0 <= e <= 1 / (4 * 3^k)`. -/
theorem alpha_step (L : Label) :
    ∃ e : ℝ, alpha (step L) = alpha L / 2 + e ∧ 0 ≤ e ∧
      e ≤ 1 / (4 * 3 ^ L.k) := by
  have h3 : (0 : ℝ) < 3 ^ L.k := by positivity
  by_cases hx : Even L.x
  · have hx' := hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨1 / (4 * 3 ^ L.k), ?_, by positivity, le_rfl⟩
    have hstep : step L = ⟨y, L.k⟩ := by
      unfold step
      rw [ite_eq_left hx']
      congr 1
      omega
    rw [hstep]
    unfold alpha
    have : (L.x : ℝ) = 2 * y := by rw [hy]; push_cast; ring
    rw [this]
    field_simp
    ring
  · have hodd : L.x % 2 = 1 := by
      rcases Nat.even_or_odd L.x with h | h
      · exact absurd h hx
      · exact Nat.odd_iff.mp h
    obtain ⟨y, hy⟩ : ∃ y, L.x = 2 * y + 1 := ⟨L.x / 2, by omega⟩
    refine ⟨1 / (12 * 3 ^ L.k), ?_, by positivity, ?_⟩
    · have hstep : step L = ⟨3 * y + 2, L.k + 1⟩ := by
        unfold step
        rw [ite_eq_right hx]
        congr 1; omega
      rw [hstep]
      unfold alpha
      have hxR : (L.x : ℝ) = 2 * y + 1 := by exact_mod_cast hy
      rw [hxR, pow_succ]
      field_simp
      push_cast
      ring
    · apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      · positivity
      · have : (4 : ℝ) * 3 ^ L.k ≤ 12 * 3 ^ L.k := by
          have := h3.le
          linarith
        exact this

/-- Iterated representation with the sharp error bound. -/
theorem alpha_iter (d : ℕ) (L : Label) :
    ∃ S : ℝ, alpha L = 2 ^ d * alpha (iter d L) - S ∧ 0 ≤ S ∧
      S ≤ ((2 : ℝ) ^ d - 1) / (2 * 3 ^ L.k) := by
  induction d generalizing L with
  | zero =>
      refine ⟨0, by simp [iter], le_rfl, by simp⟩
  | succ d ih =>
      obtain ⟨e, he, he0, he_le⟩ := alpha_step L
      obtain ⟨S, hS, hS0, hS_le⟩ := ih (step L)
      refine ⟨2 * S + 2 * e, ?_, by linarith, ?_⟩
      · have hiter : iter (d + 1) L = iter d (step L) := rfl
        rw [hiter, pow_succ]
        linarith [hS, he]
      · have h3 : (0 : ℝ) < 3 ^ L.k := by positivity
        have h3step : (3 : ℝ) ^ L.k ≤ 3 ^ (step L).k :=
          pow_le_pow_right₀ (by norm_num) (step_k_ge L)
        have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
          have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          linarith
        have hS' : S ≤ ((2 : ℝ) ^ d - 1) / (2 * 3 ^ L.k) :=
          le_trans hS_le
            (div_le_div_of_nonneg_left hnum (by positivity)
              (by linarith [h3step]))
        have he' : e ≤ 1 / (4 * 3 ^ L.k) := he_le
        rw [pow_succ]
        have hpos : (0 : ℝ) < 2 * 3 ^ L.k := by positivity
        rw [le_div_iff₀ hpos]
        have h1 : (2 * S + 2 * e) * (2 * 3 ^ L.k) ≤
            (2 * (((2 : ℝ) ^ d - 1) / (2 * 3 ^ L.k)) +
              2 * (1 / (4 * 3 ^ L.k))) * (2 * 3 ^ L.k) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          linarith [hS', he']
        refine le_trans h1 ?_
        field_simp
        ring_nf
        linarith [h3]

/-- Collision within `d >= 1` steps forces the alpha bound. -/
theorem alpha_close_of_collision {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d)
    {L L' : Label} (hcoll : iter i L = iter i L') :
    |alpha L - alpha L'| < (2 : ℝ) ^ (d - 1) / 3 ^ min L.k L'.k := by
  obtain ⟨S, hS, hS0, hS_le⟩ := alpha_iter i L
  obtain ⟨S', hS', hS'0, hS'_le⟩ := alpha_iter i L'
  have hbound : ∀ (M : Label) (T : ℝ), min L.k L'.k ≤ M.k →
      T ≤ ((2 : ℝ) ^ i - 1) / (2 * 3 ^ M.k) →
      T < (2 : ℝ) ^ (d - 1) / 3 ^ min L.k L'.k := by
    intro M T hmin hT
    have h3min : (0 : ℝ) < 3 ^ min L.k L'.k := by positivity
    have h3M : (3 : ℝ) ^ min L.k L'.k ≤ 3 ^ M.k :=
      pow_le_pow_right₀ (by norm_num) hmin
    have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ i - 1 := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      linarith
    have step1 : ((2 : ℝ) ^ i - 1) / (2 * 3 ^ M.k) ≤
        ((2 : ℝ) ^ i - 1) / (2 * 3 ^ min L.k L'.k) :=
      div_le_div_of_nonneg_left hnum (by positivity) (by linarith [h3M])
    have step2 : ((2 : ℝ) ^ i - 1) / (2 * 3 ^ min L.k L'.k) <
        (2 : ℝ) ^ i / (2 * 3 ^ min L.k L'.k) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    have step3 : (2 : ℝ) ^ i / (2 * 3 ^ min L.k L'.k) ≤
        (2 : ℝ) ^ (d - 1) / 3 ^ min L.k L'.k := by
      have h2 : (2 : ℝ) ^ i ≤ 2 * 2 ^ (d - 1) := by
        have hdi : i ≤ d := hi
        have : (2 : ℝ) ^ i ≤ 2 ^ d :=
          pow_le_pow_right₀ (by norm_num) hdi
        have hd' : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd]
          rw [pow_succ]
          ring
        linarith
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * 3 ^ min L.k L'.k)]
      rw [div_mul_eq_mul_div, le_div_iff₀ h3min]
      have hmul := mul_le_mul_of_nonneg_right h2 h3min.le
      nlinarith [hmul]
    exact lt_of_le_of_lt (le_trans hT step1) (lt_of_lt_of_le step2 step3)
  have hdiff : alpha L - alpha L' = S' - S := by
    rw [hS, hS', hcoll]
    ring
  rw [hdiff]
  have hSlt := hbound L S (min_le_left _ _) hS_le
  have hS'lt := hbound L' S' (min_le_right _ _) hS'_le
  rw [abs_lt]
  constructor <;> linarith [hS0, hS'0, hSlt, hS'lt]

/-- A label is isolated at horizon `d` in a finite set if its alpha is
    separated from every other label's alpha by at least the collision
    bound. -/
def Isolated (d : ℕ) (s : Finset Label) (L : Label) : Prop :=
  ∀ L' ∈ s, L' ≠ L →
    (2 : ℝ) ^ (d - 1) / 3 ^ min L.k L'.k ≤ |alpha L - alpha L'|

/-- An isolated label collides with no other label of the set within
    `d` steps. -/
theorem not_collision_of_isolated {d : ℕ} (hd : 1 ≤ d)
    {s : Finset Label} {L L' : Label}
    (hiso : Isolated d s L) (hL' : L' ∈ s) (hne : L' ≠ L)
    {i : ℕ} (hi : i ≤ d) : iter i L ≠ iter i L' := by
  intro hcoll
  have hclose := alpha_close_of_collision hd hi hcoll
  have hsep := hiso L' hL' hne
  linarith

/-- Dropping an isolated label does not change collision pairs:
    a colliding pair of distinct labels of `s` within `d` steps
    already lies in `s.erase L`. -/
theorem collision_pair_of_isolated {d : ℕ} (hd : 1 ≤ d)
    {s : Finset Label} {L A B : Label}
    (hiso : Isolated d s L) (hA : A ∈ s) (hB : B ∈ s) (hne : A ≠ B)
    {i : ℕ} (hi : i ≤ d) (hcoll : iter i A = iter i B) :
    A ∈ s.erase L ∧ B ∈ s.erase L := by
  have hAL : A ≠ L := by
    intro h
    subst h
    exact not_collision_of_isolated hd hiso hB (Ne.symm hne) hi hcoll
  have hBL : B ≠ L := by
    intro h
    subst h
    exact not_collision_of_isolated hd hiso hA hne hi hcoll.symm
  exact ⟨Finset.mem_erase.mpr ⟨hAL, hA⟩, Finset.mem_erase.mpr ⟨hBL, hB⟩⟩

#print axioms alpha_step
#print axioms alpha_iter
#print axioms alpha_close_of_collision
#print axioms not_collision_of_isolated
#print axioms collision_pair_of_isolated

end AlphaCollision
