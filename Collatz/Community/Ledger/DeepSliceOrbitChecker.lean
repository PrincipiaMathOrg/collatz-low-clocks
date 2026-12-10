import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

/-! Orbit checks with a separately certified terminal interval. A finite
evaluation of the checker can be reused for every later iterate. -/

namespace CollatzConjecture.DeepSliceOrbitChecker

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def targets : List ℕ :=
  [57686, 57687, 57688, 173055, 173059, 173060, 173063, 173065,
   519117, 519181, 519197, 519201, 519202, 1557607]

def bad (n : ℕ) : Bool := targets.contains n

private theorem cycle12 (i : ℕ) : T^[i] 1 = 1 ∨ T^[i] 1 = 2 := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl

def Avoids (bad : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ i, bad (T^[i] n) = false

private theorem zero_iterate (i : ℕ) : T^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem avoids_at_base {bad : ℕ → Bool}
    (h0 : bad 0 = false) (h1 : bad 1 = false) (h2 : bad 2 = false)
    (n : ℕ) (hn : n ≤ 1) : Avoids bad n := by
  intro i
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · simpa [zero_iterate] using h0
  · rcases cycle12 i with h | h
    · simpa [h] using h1
    · simpa [h] using h2

def check (bad : ℕ → Bool) (cut : ℕ) : ℕ → ℕ → Bool
  | 0, n => n ≤ cut
  | f + 1, n => if n ≤ cut then true else !bad n && check bad cut f (T n)

theorem check_sound {bad : ℕ → Bool} {cut : ℕ}
    (small : ∀ n ≤ cut, Avoids bad n) :
    ∀ f n, check bad cut f n = true → Avoids bad n
  | 0, n, h => small n (by simpa [check] using h)
  | f + 1, n, h => by
    by_cases hn : n ≤ cut
    · exact small n hn
    · have hcheck : bad n = false ∧ check bad cut f (T n) = true := by
        simpa [check, hn] using h
      intro i
      cases i with
      | zero => exact hcheck.1
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact check_sound small f (T n) hcheck.2 i

def scan (bad : ℕ → Bool) (cut fuel base stride : ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => check bad cut fuel (base + stride * start) &&
      scan bad cut fuel base stride (start + 1) len

theorem scan_sound {bad : ℕ → Bool} {cut fuel base stride : ℕ} :
    ∀ len start, scan bad cut fuel base stride start len = true →
      ∀ j < len, check bad cut fuel (base + stride * (start + j)) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | len + 1, start, h, j, hj => by
    simp only [scan, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      rw [show start + (j + 1) = start + 1 + j by omega]
      exact scan_sound len (start + 1) h.2 j (by omega)

theorem scan_append {bad : ℕ → Bool} {cut fuel base stride : ℕ} :
    ∀ left right start,
      scan bad cut fuel base stride start left = true →
      scan bad cut fuel base stride (start + left) right = true →
      scan bad cut fuel base stride start (left + right) = true
  | 0, _, _, _, hr => by simpa using hr
  | left + 1, right, start, hl, hr => by
    have hr' : scan bad cut fuel base stride (start + 1 + left) right = true := by
      simpa [Nat.add_assoc, Nat.add_comm 1 left] using hr
    rw [show left + 1 + right = left + right + 1 by omega]
    simp only [scan, Bool.and_eq_true] at hl ⊢
    exact ⟨hl.1, scan_append left right (start + 1) hl.2 hr'⟩

def predBad (n : ℕ) : Bool :=
  if n < 57686 || 1557607 < n then false else bad n

theorem predBad_eq (n : ℕ) : predBad n = bad n := by
  unfold predBad
  split
  · rename_i hout
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hout
    rcases hout with h | h <;>
      simp [bad, targets] <;> omega
  · rfl

end CollatzConjecture.DeepSliceOrbitChecker
