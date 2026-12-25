import Mathlib

/- Tower inverse-path distortion, staged abstract core
(part lean-c2c7cc612417).

Word model: start `(m, lam) = (1, 1)`, `D` sends `(m, lam)` to
`(2m, 2 lam)`, and `I` (allowed when `m % 3 = 1`) sends it to
`((2m+1)/3, 2 lam / 3)`.  Proved here, sorry-free:

* positivity of `m` and `lam`, and `lam <= m` along valid words;
* the ratio `m / lam` is preserved by `D` and increases by exactly
  `1 / (2 lam)` at each `I`, so the terminal ratio is
  `1 + incSum`, the sum of the `I`-increments;
* Cauchy: `incSum^2 <= countI * incSq`;
* hence the distortion bound `m^2 <= (o+1) lam^2` under the explicit
  hypothesis `incSq <= 1/16` (the remaining hard input: a uniform
  bound on the squared increments, e.g. from distinct odd inputs);
* the reverse shortcut orbit: with `T x = x/2` for even `x` and
  `(3x+1)/2` for odd `x`, `T^[length] (-m_terminal) = -1`, and for a
  word beginning with `D` no earlier iterate is `-1` (first hitting);
* step parity: `D` outputs are even, valid `I` outputs are odd, so
  the reverse orbit parity decodes the word.

NOT established here: the uniform squared-increment bound
`incSq <= 1/16` itself (distinct-odd-input / growth argument),
list-equality decoding of two words from the same terminal `m`,
and any transfer to the fixed-clock exit tree, noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.TowerInversePathCore

inductive Step where
  | D : Step
  | I : Step
deriving DecidableEq

structure State where
  m : Nat
  lam : Rat

def start : State := ⟨1, 1⟩

def stepState : Step → State → State
  | .D, s => ⟨2 * s.m, 2 * s.lam⟩
  | .I, s => ⟨(2 * s.m + 1) / 3, 2 * s.lam / 3⟩

def run : List Step → State → State
  | [], s => s
  | a :: w, s => run w (stepState a s)

def Valid : List Step → State → Prop
  | [], _ => True
  | .D :: w, s => Valid w (stepState .D s)
  | .I :: w, s => s.m % 3 = 1 ∧ Valid w (stepState .I s)

def countI : List Step → Nat
  | [] => 0
  | .D :: w => countI w
  | .I :: w => countI w + 1

def incSum : List Step → State → Rat
  | [], _ => 0
  | .D :: w, s => incSum w (stepState .D s)
  | .I :: w, s => 1 / (2 * s.lam) + incSum w (stepState .I s)

def incSq : List Step → State → Rat
  | [], _ => 0
  | .D :: w, s => incSq w (stepState .D s)
  | .I :: w, s => (1 / (2 * s.lam)) ^ 2 + incSq w (stepState .I s)

theorem lam_pos {w : List Step} {s : State} (h : 0 < s.lam) :
    0 < (run w s).lam := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih =>
    cases a <;> exact ih (s := stepState _ s) (by
      simp only [stepState]; linarith)

theorem m_pos {w : List Step} {s : State} (h : 0 < s.m) :
    0 < (run w s).m := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s) (by simp only [stepState]; omega)
    · exact ih (s := stepState .I s) (by
        simp only [stepState]
        apply Nat.div_pos <;> omega)

theorem lam_le_m {w : List Step} {s : State}
    (h : s.lam ≤ (s.m : Rat)) (hv : Valid w s) :
    (run w s).lam ≤ ((run w s).m : Rat) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s) (by
        simp only [stepState]; push_cast; linarith) hv
    · obtain ⟨hmod, hv'⟩ := hv
      exact ih (s := stepState .I s) (by
        have hm : 3 * ((2 * s.m + 1) / 3) = 2 * s.m + 1 := by omega
        simp only [stepState]
        have hm' : (((2 * s.m + 1) / 3 : Nat) : Rat)
            = (2 * (s.m : Rat) + 1) / 3 := by
          have := congrArg (fun n : Nat => (n : Rat)) hm
          push_cast at this
          linarith
        rw [hm']; linarith) hv'

theorem ratio_eq {w : List Step} {s : State}
    (hv : Valid w s) (hlam : 0 < s.lam) :
    ((run w s).m : Rat) / (run w s).lam
      = (s.m : Rat) / s.lam + incSum w s := by
  induction w generalizing s with
  | nil => simp [run, incSum]
  | cons a w ih =>
    cases a
    · have hstep : 0 < (stepState .D s).lam := by
        simp only [stepState]; linarith
      have := ih (s := stepState .D s) hv hstep
      simp only [run, incSum] at this ⊢
      rw [this]
      simp only [stepState]
      push_cast
      field_simp
    · obtain ⟨hmod, hv'⟩ := hv
      have hstep : 0 < (stepState .I s).lam := by
        simp only [stepState]; linarith
      have := ih (s := stepState .I s) hv' hstep
      simp only [run, incSum] at this ⊢
      rw [this]
      have hm : 3 * ((2 * s.m + 1) / 3) = 2 * s.m + 1 := by omega
      simp only [stepState]
      have hm' : (((2 * s.m + 1) / 3 : Nat) : Rat)
          = (2 * (s.m : Rat) + 1) / 3 := by
        have := congrArg (fun n : Nat => (n : Rat)) hm
        push_cast at this
        linarith
      rw [hm']
      field_simp
      ring

theorem incSum_nonneg {w : List Step} {s : State} (h : 0 < s.lam) :
    0 ≤ incSum w s := by
  induction w generalizing s with
  | nil => simp [incSum]
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s) (by simp only [stepState]; linarith)
    · have h1 := ih (s := stepState .I s)
        (by simp only [stepState]; linarith)
      simp only [incSum]
      positivity

theorem incSq_nonneg {w : List Step} {s : State} :
    0 ≤ incSq w s := by
  induction w generalizing s with
  | nil => simp [incSq]
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s)
    · have h1 := ih (s := stepState .I s)
      simp only [incSq]
      positivity

theorem countI_eq_zero_incSum {w : List Step} {s : State}
    (h : countI w = 0) : incSum w s = 0 := by
  induction w generalizing s with
  | nil => simp [incSum]
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s) h
    · simp [countI] at h

theorem cauchy {w : List Step} {s : State} :
    (incSum w s) ^ 2 ≤ (countI w : Rat) * incSq w s := by
  induction w generalizing s with
  | nil => simp [incSum, countI, incSq]
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s)
    · have ih' := ih (s := stepState .I s)
      simp only [incSum, incSq, countI]
      set S := incSum w (stepState .I s) with hS
      set Q := incSq w (stepState .I s) with hQ
      set o := (countI w : Rat) with ho
      set d : Rat := 1 / (2 * s.lam) with hd
      have hQnn : 0 ≤ Q := incSq_nonneg
      have honn : 0 ≤ o := by positivity
      by_cases ho0 : countI w = 0
      · have hS0 : S = 0 := countI_eq_zero_incSum ho0
        rw [hS0]
        simp [ho0]
        nlinarith [hQnn, sq_nonneg d]
      · have hopos : 0 < o := by
          rw [ho]; exact_mod_cast Nat.pos_of_ne_zero ho0
        have h1 : 0 ≤ o * Q - S ^ 2 := by linarith [ih']
        have h2 : 0 ≤ (S - o * d) ^ 2 := sq_nonneg _
        have h3 : Q - 2 * S * d + o * d ^ 2
            = ((o * Q - S ^ 2) + (S - o * d) ^ 2) / o := by
          field_simp
          ring
        have h4 : 0 ≤ Q - 2 * S * d + o * d ^ 2 := by
          rw [h3]
          positivity
        push_cast
        nlinarith [h1, h4]

/-- Conditional distortion bound: if the squared `I`-increments sum
to at most `1/16`, then `m^2 <= (o+1) lam^2` at the terminal state.
The squared-increment bound is the explicit remaining input. -/
theorem distortion_of_incSq_le {w : List Step}
    (hv : Valid w start) (hQ : incSq w start ≤ 1 / 16) :
    ((run w start).m : Rat) ^ 2
      ≤ ((countI w : Rat) + 1) * (run w start).lam ^ 2 := by
  have hlam : 0 < (run w start).lam := lam_pos (by norm_num [start])
  have hratio := ratio_eq hv (s := start) (by norm_num [start])
  simp only [start] at hratio
  norm_num at hratio
  set S := incSum w start with hS
  set o := (countI w : Rat) with ho
  have hSnn : 0 ≤ S := incSum_nonneg (by norm_num [start])
  have hc := cauchy (w := w) (s := start)
  have hS2 : S ^ 2 ≤ o / 16 := by
    have honn : 0 ≤ o := by positivity
    nlinarith [hc, hQ, honn,
      mul_le_mul_of_nonneg_left hQ honn]
  have hr : ((run w start).m : Rat) / (run w start).lam = 1 + S :=
    hratio
  have hm : ((run w start).m : Rat) = (1 + S) * (run w start).lam := by
    field_simp at hr
    linarith [hr]
  rw [hm]
  have hlam2 : 0 ≤ (run w start).lam ^ 2 := sq_nonneg _
  by_cases ho0 : countI w = 0
  · have hS0 : S = 0 := countI_eq_zero_incSum ho0
    have ho0' : o = 0 := by simp [ho, ho0]
    rw [hS0, ho0']
    nlinarith [hlam2]
  · have ho1 : (1 : Rat) ≤ o := by
      rw [ho]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr ho0
    have hSle : S ≤ o / 4 := by
      by_contra hcon
      have hcon : o / 4 < S := lt_of_not_ge hcon
      nlinarith [hS2, hcon, hSnn, ho1, sq_nonneg (S - o / 4)]
    nlinarith [hS2, hSle, hSnn, ho1, hlam2,
      mul_le_mul_of_nonneg_right
        (show (1 + S) ^ 2 ≤ o + 1 by nlinarith [hS2, hSle, hSnn, ho1])
        hlam2]

/-- The shortcut map on integers (reverse-orbit map). -/
def T (x : Int) : Int := if Even x then x / 2 else (3 * x + 1) / 2

theorem T_neg_double (m : Nat) : T (-(2 * m : Nat)) = -(m : Int) := by
  have hev : Even (-((2 * m : Nat) : Int)) := ⟨-(m : Int), by push_cast; ring⟩
  simp only [T, if_pos hev]
  push_cast
  omega

theorem T_neg_I {m : Nat} (hmod : m % 3 = 1) :
    T (-(((2 * m + 1) / 3 : Nat) : Int)) = -(m : Int) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
  have hy : (2 * (3 * k + 1) + 1) / 3 = 2 * k + 1 := by omega
  rw [hy]
  have hodd : ¬ Even (-((2 * k + 1 : Nat) : Int)) := by
    rintro ⟨r, hr⟩
    push_cast at hr
    omega
  simp only [T, if_neg hodd]
  push_cast
  omega

theorem step_reverse {a : Step} {s : State}
    (h : a = .I → s.m % 3 = 1) :
    T (-((stepState a s).m : Int)) = -(s.m : Int) := by
  cases a
  · simp only [stepState]
    exact T_neg_double s.m
  · simp only [stepState]
    exact T_neg_I (h rfl)

theorem iterate_run {w : List Step} {s : State} (hv : Valid w s) :
    T^[w.length] (-((run w s).m : Int)) = -(s.m : Int) := by
  induction w generalizing s with
  | nil => simp [run]
  | cons a w ih =>
    cases a
    · have := ih (s := stepState .D s) hv
      simp only [run, List.length_cons]
      rw [Function.iterate_succ_apply', this]
      exact step_reverse (a := .D) (s := s) (by simp)
    · obtain ⟨hmod, hv'⟩ := hv
      have := ih (s := stepState .I s) hv'
      simp only [run, List.length_cons]
      rw [Function.iterate_succ_apply', this]
      exact step_reverse (a := .I) (s := s) (fun _ => hmod)

theorem run_append (w₁ w₂ : List Step) (s : State) :
    run (w₁ ++ w₂) s = run w₂ (run w₁ s) := by
  induction w₁ generalizing s with
  | nil => simp [run]
  | cons a w₁ ih =>
    simp only [List.cons_append, run]
    exact ih (s := stepState a s)

theorem valid_append {w₁ w₂ : List Step} {s : State} :
    Valid (w₁ ++ w₂) s ↔ Valid w₁ s ∧ Valid w₂ (run w₁ s) := by
  induction w₁ generalizing s with
  | nil => simp [Valid, run]
  | cons a w₁ ih =>
    cases a
    · simp only [List.cons_append, Valid, run]
      exact ih (s := stepState .D s)
    · simp only [List.cons_append, Valid, run]
      constructor
      · rintro ⟨hmod, hv⟩
        exact ⟨⟨hmod, (ih (s := stepState .I s)).mp hv |>.1⟩,
          (ih (s := stepState .I s)).mp hv |>.2⟩
      · rintro ⟨⟨hmod, hv₁⟩, hv₂⟩
        exact ⟨hmod, (ih (s := stepState .I s)).mpr ⟨hv₁, hv₂⟩⟩

theorem m_gt_one_of_gt_one {w : List Step} {s : State}
    (hm : 1 < s.m) (hv : Valid w s) : 1 < (run w s).m := by
  induction w generalizing s with
  | nil => exact hm
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s) (by simp only [stepState]; omega) hv
    · obtain ⟨hmod, hv'⟩ := hv
      exact ih (s := stepState .I s) (by
        simp only [stepState]; omega) hv'

theorem m_gt_one_of_D_start {w : List Step} (hv : Valid (.D :: w) start) :
    1 < (run (.D :: w) start).m := by
  simp only [run] at *
  exact m_gt_one_of_gt_one (s := stepState .D start) (by
    simp [stepState, start]) hv

/-- First hitting: for a valid word beginning with `D`, the reverse
shortcut orbit of `-m_terminal` first reaches `-1` at exactly
`length` steps.  Together with step parity below, this is the
decoding of the word from the terminal `m`. -/
theorem first_hit {w : List Step} (hv : Valid (.D :: w) start)
    {k : Nat} (hk : k < (Step.D :: w).length) :
    T^[k] (-((run (.D :: w) start).m : Int)) ≠ -1 := by
  set W := Step.D :: w with hW
  set w₁ := W.take (W.length - k) with hw₁
  set w₂ := W.drop (W.length - k) with hw₂
  have hsplit : w₁ ++ w₂ = W := List.take_append_drop _ _
  have hlen₂ : w₂.length = k := by
    rw [hw₂, List.length_drop]
    omega
  have hv' : Valid W start := hv
  rw [← hsplit] at hv'
  obtain ⟨hv₁, hv₂⟩ := valid_append.mp hv'
  have hterm : run W start = run w₂ (run w₁ start) := by
    rw [← hsplit, run_append]
  have horbit := iterate_run hv₂
  rw [hlen₂, ← hterm] at horbit
  rw [horbit]
  have hgt : 1 < (run w₁ start).m := by
    have hlen₁ : 0 < W.length - k := by omega
    have hw₁eq : ∃ w₁', w₁ = .D :: w₁' := by
      rw [hw₁, hW]
      cases h : W.length - k with
      | zero => omega
      | succ n => exact ⟨w.take n, by simp⟩
    obtain ⟨w₁', hw₁eq'⟩ := hw₁eq
    have hv₁' : Valid (.D :: w₁') start := hw₁eq' ▸ hv₁
    rw [hw₁eq']
    exact m_gt_one_of_D_start hv₁'
  intro hcon
  have : ((run w₁ start).m : Int) = 1 := by omega
  omega

theorem reaches_neg_one {w : List Step} (hv : Valid w start) :
    T^[w.length] (-((run w start).m : Int)) = -1 := by
  have := iterate_run hv
  simpa [start] using this

theorem step_D_even (s : State) : Even (stepState .D s).m := by
  simp only [stepState]
  exact ⟨s.m, by ring⟩

theorem step_I_odd {s : State} (hmod : s.m % 3 = 1) :
    Odd (stepState .I s).m := by
  obtain ⟨k, hk⟩ : ∃ k, s.m = 3 * k + 1 := ⟨s.m / 3, by omega⟩
  simp only [stepState]
  rw [hk]
  exact ⟨k, by omega⟩

/-- Sanity check: the word `D D I` ends at `m = 3`, `lam = 8/3`,
and `9 <= 2 * (8/3)^2`. -/
theorem example_DDI :
    run [.D, .D, .I] start = ⟨3, 8 / 3⟩
      ∧ (3 : Rat) ^ 2 ≤ 2 * (8 / 3 : Rat) ^ 2 := by
  constructor
  · simp [run, stepState, start]
    norm_num
  · norm_num

end CollatzConjecture.TowerInversePathCore
