/-!
(D,W) pair-walk transitions and entry predecessors (n-3c8aac2e73,
think-727075100dfc), building on n-54b0251cf6.

Standalone, no imports.  For the k=21 mod 32 class B = 3034 + 4608*t,
U = 9*B - 1, x_a = T^a B, y_a = T^a U (T shortcut), D = o_B - o_U and
W the slope-free difference (W = 3^(D-2)*y - x for D > 2,
W = y - 3^(2-D)*x for D <= 2), absorption (identical affine forms) is
(D,W) = (2,0).  `upd D W p` is the exact one-step transition with
p = parity of x (false = even, true = odd); parity of y is forced by
W mod 2.  Formalized: the transition by cases, its entry predecessors
of (2,0) are exactly (2,0,false), (2,0,true), (1,1,true), (3,-1,false),
the scaled lower bound |W| <= 2*|W'| + 3^(|D-2|+1) + 1 (so same-D
states with large |W| cannot absorb in one step, and inductively the
L-step predecessor tree of the entry set is finite), D moves by at
most 1, and the initial state at clock 9: x9 = 729*t + 481,
y9 = 531441*t + 349919, y9 - 729*x9 = -730.

Plain significance: verification/formalization of an exact reduction +
obstruction, not a new mechanism.  No callback discharged; StepOnS and
the rigorous density tail bound (return/hitting estimate for the entry
set {(1,1),(3,-1)} under the full (D,W) chain) remain open and enter
only as explicit hypotheses.
-/

namespace PairWalkDW

/-- 3^n as an integer, n a natural exponent. -/
def pow3 (n : Nat) : Int := (3 : Int) ^ n

theorem pow3_pos (n : Nat) : 0 < pow3 n := by
  unfold pow3
  exact Int.pow_pos (by decide : (0:Int) < 3)

theorem pow3_odd (n : Nat) : pow3 n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold pow3 at *
    rw [Int.pow_succ]
    omega

theorem pow3_succ (n : Nat) : pow3 (n + 1) = 3 * pow3 n := by
  unfold pow3
  rw [Int.pow_succ]
  omega

theorem pow3_le_succ (n : Nat) : pow3 n ≤ pow3 (n + 1) := by
  rw [pow3_succ]
  have h := pow3_pos n
  omega

theorem pow3_mono {m n : Nat} (h : m ≤ n) : pow3 m ≤ pow3 n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : pow3 (m + k) ≤ pow3 (m + k + 1) := pow3_le_succ _
    have h2 : m + (k + 1) = m + k + 1 := by omega
    rw [h2]; omega

/-- Exact (D,W) transition, p = parity of x.  e = D - 2. -/
def upd (D W : Int) (p : Bool) : Int × Int :=
  if W % 2 = 0 then
    if p = false then
      (D, W / 2)
    else if 0 ≤ D - 2 then
      (D, (3 * W + pow3 (D - 2).natAbs - 1) / 2)
    else
      (D, (3 * W + 1 - pow3 (2 - D).natAbs) / 2)
  else if p = false then
    if 1 ≤ D - 2 then
      (D - 1, (W + pow3 (D - 3).natAbs) / 2)
    else
      (D - 1, (3 * W + 1) / 2)
  else if 0 ≤ D - 2 then
    (D + 1, (3 * W - 1) / 2)
  else if D - 2 = -1 then
    (D + 1, (W - 1) / 2)
  else
    (D + 1, (W - pow3 (1 - D).natAbs) / 2)

/-- D moves by at most one per step. -/
theorem upd_fst_close (D W : Int) (p : Bool) :
    (upd D W p).1 = D ∨ (upd D W p).1 = D - 1 ∨ (upd D W p).1 = D + 1 := by
  unfold upd
  by_cases hW : W % 2 = 0
  · rw [if_pos hW]
    by_cases hp : p = false
    · rw [if_pos hp]; exact Or.inl rfl
    · rw [if_neg hp]
      by_cases he : 0 ≤ D - 2
      · rw [if_pos he]; exact Or.inl rfl
      · rw [if_neg he]; exact Or.inl rfl
  · rw [if_neg hW]
    by_cases hp : p = false
    · rw [if_pos hp]
      by_cases he : 1 ≤ D - 2
      · rw [if_pos he]; exact Or.inr (Or.inl rfl)
      · rw [if_neg he]; exact Or.inr (Or.inl rfl)
    · rw [if_neg hp]
      by_cases he : 0 ≤ D - 2
      · rw [if_pos he]; exact Or.inr (Or.inr rfl)
      · rw [if_neg he]
        by_cases he1 : D - 2 = -1
        · rw [if_pos he1]; exact Or.inr (Or.inr rfl)
        · rw [if_neg he1]; exact Or.inr (Or.inr rfl)

/-- Entry predecessors of the absorbing state (2,0), exactly. -/
theorem upd_eq_two_zero_iff (D W : Int) (p : Bool) :
    upd D W p = (2, 0) ↔
      (D = 2 ∧ W = 0 ∧ p = false) ∨ (D = 2 ∧ W = 0 ∧ p = true) ∨
      (D = 1 ∧ W = 1 ∧ p = true) ∨ (D = 3 ∧ W = -1 ∧ p = false) := by
  constructor
  · intro h
    unfold upd at h
    by_cases hW : W % 2 = 0
    · rw [if_pos hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        have h1 : D = 2 := congrArg Prod.fst h
        have h2 : W / 2 = 0 := congrArg Prod.snd h
        left
        refine ⟨h1, ?_, hp⟩
        omega
      · rw [if_neg hp] at h
        have hpt : p = true := by cases p <;> simp_all
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D = 2 := congrArg Prod.fst h
          have h2 : (3 * W + pow3 (D - 2).natAbs - 1) / 2 = 0 :=
            congrArg Prod.snd h
          subst h1
          simp [pow3] at h2
          right; left
          refine ⟨rfl, ?_, hpt⟩
          omega
        · rw [if_neg he] at h
          have h1 : D = 2 := congrArg Prod.fst h
          omega
    · rw [if_neg hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        by_cases he : 1 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D - 1 = 2 := congrArg Prod.fst h
          have h2 : (W + pow3 (D - 3).natAbs) / 2 = 0 := congrArg Prod.snd h
          have hD : D = 3 := by omega
          subst hD
          simp [pow3] at h2
          right; right; right
          refine ⟨rfl, ?_, hp⟩
          omega
        · rw [if_neg he] at h
          have h1 : D - 1 = 2 := congrArg Prod.fst h
          omega
      · rw [if_neg hp] at h
        have hpt : p = true := by cases p <;> simp_all
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D + 1 = 2 := congrArg Prod.fst h
          omega
        · rw [if_neg he] at h
          by_cases he1 : D - 2 = -1
          · rw [if_pos he1] at h
            have h1 : D + 1 = 2 := congrArg Prod.fst h
            have h2 : (W - 1) / 2 = 0 := congrArg Prod.snd h
            have hD : D = 1 := by omega
            subst hD
            right; right; left
            refine ⟨rfl, ?_, hpt⟩
            omega
          · rw [if_neg he1] at h
            have h1 : D + 1 = 2 := congrArg Prod.fst h
            omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) <;> decide

/-- Absorption in one step from outside the entry set is impossible. -/
theorem not_absorb_of_not_entry (D W : Int) (p : Bool)
    (h : ¬ ((D = 2 ∧ W = 0) ∨ (D = 1 ∧ W = 1 ∧ p = true) ∨
      (D = 3 ∧ W = -1 ∧ p = false))) :
    upd D W p ≠ (2, 0) := by
  intro habs
  rw [upd_eq_two_zero_iff] at habs
  apply h
  rcases habs with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | h3 | h4
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

/-- Absolute value (standalone, no Mathlib notation). -/
def absI (x : Int) : Int := if 0 ≤ x then x else -x

theorem absI_of_nonneg {x : Int} (h : 0 ≤ x) : absI x = x := if_pos h

theorem absI_nonneg (x : Int) : 0 ≤ absI x := by
  unfold absI
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]; exact hx
  · rw [if_neg hx]; omega

theorem absI_of_nonpos {x : Int} (h : x ≤ 0) : absI x = -x := by
  by_cases hx : 0 ≤ x
  · rw [absI_of_nonneg hx]; omega
  · unfold absI; rw [if_neg hx]

theorem absI_neg (x : Int) : absI (-x) = absI x := by
  unfold absI
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    by_cases h2 : 0 ≤ -x
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega
  · rw [if_neg hx, if_pos (by omega : 0 ≤ -x)]

theorem absI_two_mul (x : Int) : absI (2 * x) = 2 * absI x := by
  by_cases hx : 0 ≤ x
  · rw [absI_of_nonneg (by omega), absI_of_nonneg hx]
  · rw [absI_of_nonpos (by omega), absI_of_nonpos (by omega)]; omega

theorem absI_three_mul (x : Int) : absI (3 * x) = 3 * absI x := by
  by_cases hx : 0 ≤ x
  · rw [absI_of_nonneg (by omega), absI_of_nonneg hx]
  · rw [absI_of_nonpos (by omega), absI_of_nonpos (by omega)]; omega

theorem absI_add_le (a b : Int) : absI (a + b) ≤ absI a + absI b := by
  unfold absI
  by_cases h1 : 0 ≤ a + b <;> by_cases h2 : 0 ≤ a <;> by_cases h3 : 0 ≤ b <;>
    simp only [h1, h2, h3, if_true, if_false] <;> omega

/-- Generic triangle step used below. -/
theorem abs_le_abs_add_abs (a b : Int) :
    absI a ≤ absI (a + b) + absI b := by
  have h := absI_add_le (a + b) (-b)
  rw [absI_neg] at h
  have h2 : a + b + -b = a := by omega
  rw [h2] at h
  exact h

/-- Scaled lower bound on |W'|: |W| <= 2|W'| + 3^(|D-2|+1) + 1,
i.e. |W'| >= (|W| - 3^(|D-2|+1) - 1)/2. -/
theorem upd_snd_abs_bound (D W : Int) (p : Bool) :
    absI (W) ≤ 2 * absI ((upd D W p).2) + pow3 ((D - 2).natAbs + 1) + 1 := by
  have hP : 0 < pow3 ((D - 2).natAbs + 1) := pow3_pos _
  have hPge : pow3 (D - 2).natAbs ≤ pow3 ((D - 2).natAbs + 1) :=
    pow3_le_succ _
  have hPge2 : pow3 (2 - D).natAbs ≤ pow3 ((D - 2).natAbs + 1) :=
    pow3_mono (by omega)
  have hPge3 : pow3 (D - 3).natAbs ≤ pow3 ((D - 2).natAbs + 1) :=
    pow3_mono (by omega)
  have hPge4 : pow3 (1 - D).natAbs ≤ pow3 ((D - 2).natAbs + 1) :=
    pow3_mono (by omega)
  -- In every case 2*W' = a*W + c with a ∈ {1,3} and absI (c) <= 3^(absI (D-2)+1)+1,
  -- or 2*W' = W.  We establish the bound case by case.
  unfold upd
  by_cases hW : W % 2 = 0
  · rw [if_pos hW]
    by_cases hp : p = false
    · rw [if_pos hp]
      simp only [Prod.snd]
      have h2 : 2 * (W / 2) = W := by omega
      have h3 : absI (2 * (W / 2)) = 2 * absI (W / 2) := by
        exact absI_two_mul _
      have h7 : absI W = 2 * absI (W / 2) := by
        have hthis := absI_two_mul (W / 2)
        rw [h2] at hthis; exact hthis
      omega
    · rw [if_neg hp]
      by_cases he : 0 ≤ D - 2
      · rw [if_pos he]
        simp only [Prod.snd]
        have hodd := pow3_odd (D - 2).natAbs
        have h2 : 2 * ((3 * W + pow3 (D - 2).natAbs - 1) / 2)
            = 3 * W + pow3 (D - 2).natAbs - 1 := by omega
        have h3 : absI (3 * W) ≤ absI (3 * W + pow3 (D - 2).natAbs - 1)
            + absI (pow3 (D - 2).natAbs - 1) := by
          have hthis := abs_le_abs_add_abs (3 * W) (pow3 (D - 2).natAbs - 1)
          have heq : 3 * W + (pow3 (D - 2).natAbs - 1)
              = 3 * W + pow3 (D - 2).natAbs - 1 := by omega
          rw [heq] at hthis
          exact hthis
        have h4 : absI (3 * W) = 3 * absI (W) := absI_three_mul W
        have h5 : absI (pow3 (D - 2).natAbs - 1) ≤ pow3 ((D - 2).natAbs + 1) := by
          have hp1 := pow3_pos (D - 2).natAbs
          rw [absI_of_nonneg (by omega : 0 ≤ pow3 (D - 2).natAbs - 1)]
          omega
        have h6 : absI (2 * ((3 * W + pow3 (D - 2).natAbs - 1) / 2))
            = 2 * absI ((3 * W + pow3 (D - 2).natAbs - 1) / 2) := by
          exact absI_two_mul _
        have h7 : absI (3 * W + pow3 (D - 2).natAbs - 1)
            = 2 * absI ((3 * W + pow3 (D - 2).natAbs - 1) / 2) := by
          have hthis := absI_two_mul ((3 * W + pow3 (D - 2).natAbs - 1) / 2)
          rw [h2] at hthis; exact hthis
        have hg : 0 ≤ absI W := absI_nonneg W
        omega
      · rw [if_neg he]
        simp only [Prod.snd]
        have hodd := pow3_odd (2 - D).natAbs
        have h2 : 2 * ((3 * W + 1 - pow3 (2 - D).natAbs) / 2)
            = 3 * W + 1 - pow3 (2 - D).natAbs := by omega
        have h3 : absI (3 * W) ≤ absI (3 * W + 1 - pow3 (2 - D).natAbs)
            + absI (1 - pow3 (2 - D).natAbs) := by
          have hthis := abs_le_abs_add_abs (3 * W) (1 - pow3 (2 - D).natAbs)
          have heq : 3 * W + (1 - pow3 (2 - D).natAbs)
              = 3 * W + 1 - pow3 (2 - D).natAbs := by omega
          rw [heq] at hthis
          exact hthis
        have h4 : absI (3 * W) = 3 * absI (W) := absI_three_mul W
        have h5 : absI (1 - pow3 (2 - D).natAbs) ≤ pow3 ((D - 2).natAbs + 1) := by
          have hp1 := pow3_pos (2 - D).natAbs
          rw [absI_of_nonpos (by omega : 1 - pow3 (2 - D).natAbs ≤ 0)]
          omega
        have h6 : absI (2 * ((3 * W + 1 - pow3 (2 - D).natAbs) / 2))
            = 2 * absI ((3 * W + 1 - pow3 (2 - D).natAbs) / 2) := by
          exact absI_two_mul _
        have h7 : absI (3 * W + 1 - pow3 (2 - D).natAbs)
            = 2 * absI ((3 * W + 1 - pow3 (2 - D).natAbs) / 2) := by
          have hthis := absI_two_mul ((3 * W + 1 - pow3 (2 - D).natAbs) / 2)
          rw [h2] at hthis; exact hthis
        have hg : 0 ≤ absI W := absI_nonneg W
        omega
  · rw [if_neg hW]
    have hWodd : W % 2 = 1 := by omega
    by_cases hp : p = false
    · rw [if_pos hp]
      by_cases he : 1 ≤ D - 2
      · rw [if_pos he]
        simp only [Prod.snd]
        have hodd := pow3_odd (D - 3).natAbs
        have h2 : 2 * ((W + pow3 (D - 3).natAbs) / 2)
            = W + pow3 (D - 3).natAbs := by omega
        have h3 : absI (W) ≤ absI (W + pow3 (D - 3).natAbs) + absI (pow3 (D - 3).natAbs) :=
          abs_le_abs_add_abs W _
        have h5 : absI (pow3 (D - 3).natAbs) = pow3 (D - 3).natAbs :=
          absI_of_nonneg (by have hpp := pow3_pos (D - 3).natAbs; omega)
        have h6 : absI (2 * ((W + pow3 (D - 3).natAbs) / 2))
            = 2 * absI ((W + pow3 (D - 3).natAbs) / 2) := by
          exact absI_two_mul _
        have h7 : absI (W + pow3 (D - 3).natAbs)
            = 2 * absI ((W + pow3 (D - 3).natAbs) / 2) := by
          have hthis := absI_two_mul ((W + pow3 (D - 3).natAbs) / 2)
          rw [h2] at hthis; exact hthis
        omega
      · rw [if_neg he]
        simp only [Prod.snd]
        have h2 : 2 * ((3 * W + 1) / 2) = 3 * W + 1 := by omega
        have h3 : absI (3 * W) ≤ absI (3 * W + 1) + absI ((1 : Int)) :=
          abs_le_abs_add_abs _ _
        have h4 : absI (3 * W) = 3 * absI (W) := absI_three_mul W
        have h6 : absI (2 * ((3 * W + 1) / 2)) = 2 * absI ((3 * W + 1) / 2) := by
          exact absI_two_mul _
        have h7 : absI (3 * W + 1) = 2 * absI ((3 * W + 1) / 2) := by
          have hthis := absI_two_mul ((3 * W + 1) / 2)
          rw [h2] at hthis; exact hthis
        have h8 : absI (1 : Int) = 1 := by decide
        have hg : 0 ≤ absI W := absI_nonneg W
        omega
    · rw [if_neg hp]
      by_cases he : 0 ≤ D - 2
      · rw [if_pos he]
        simp only [Prod.snd]
        have h2 : 2 * ((3 * W - 1) / 2) = 3 * W - 1 := by omega
        have h3 : absI (3 * W) ≤ absI (3 * W - 1) + absI ((-1 : Int)) := by
          have hthis := abs_le_abs_add_abs (3 * W) (-1)
          have heq : 3 * W + -1 = 3 * W - 1 := by omega
          rw [heq] at hthis
          exact hthis
        have h4 : absI (3 * W) = 3 * absI (W) := absI_three_mul W
        have h6 : absI (2 * ((3 * W - 1) / 2)) = 2 * absI ((3 * W - 1) / 2) := by
          exact absI_two_mul _
        have h7 : absI (3 * W - 1) = 2 * absI ((3 * W - 1) / 2) := by
          have hthis := absI_two_mul ((3 * W - 1) / 2)
          rw [h2] at hthis; exact hthis
        have h8 : absI (-1 : Int) = 1 := by decide
        have hg : 0 ≤ absI W := absI_nonneg W
        omega
      · rw [if_neg he]
        by_cases he1 : D - 2 = -1
        · rw [if_pos he1]
          simp only [Prod.snd]
          have h2 : 2 * ((W - 1) / 2) = W - 1 := by omega
          have h3 : absI (W) ≤ absI (W - 1) + absI ((-1 : Int)) := by
            have hthis := abs_le_abs_add_abs W (-1)
            have heq : W + -1 = W - 1 := by omega
            rw [heq] at hthis
            exact hthis
          have h6 : absI (2 * ((W - 1) / 2)) = 2 * absI ((W - 1) / 2) := by
            exact absI_two_mul _
          have h7 : absI (W - 1) = 2 * absI ((W - 1) / 2) := by
            have hthis := absI_two_mul ((W - 1) / 2)
            rw [h2] at hthis; exact hthis
          have h8 : absI (-1 : Int) = 1 := by decide
          omega
        · rw [if_neg he1]
          simp only [Prod.snd]
          have hodd := pow3_odd (1 - D).natAbs
          have h2 : 2 * ((W - pow3 (1 - D).natAbs) / 2)
              = W - pow3 (1 - D).natAbs := by omega
          have h3 : absI (W) ≤ absI (W - pow3 (1 - D).natAbs)
              + absI ((-pow3 (1 - D).natAbs)) := by
            have hthis := abs_le_abs_add_abs W (-pow3 (1 - D).natAbs)
            have heq : W + -pow3 (1 - D).natAbs
                = W - pow3 (1 - D).natAbs := by omega
            rw [heq] at hthis
            exact hthis
          have h5 : absI ((-pow3 (1 - D).natAbs)) = pow3 (1 - D).natAbs := by
            rw [absI_neg]; exact absI_of_nonneg (by have hpp := pow3_pos (1 - D).natAbs; omega)
          have h6 : absI (2 * ((W - pow3 (1 - D).natAbs) / 2))
              = 2 * absI ((W - pow3 (1 - D).natAbs) / 2) := by
            exact absI_two_mul _
          have h7 : absI (W - pow3 (1 - D).natAbs)
              = 2 * absI ((W - pow3 (1 - D).natAbs) / 2) := by
            have hthis := absI_two_mul ((W - pow3 (1 - D).natAbs) / 2)
            rw [h2] at hthis; exact hthis
          omega

/-- Initial state at clock 9 for B = 3034 + 4608*t: x9, y9 and
W = y9 - 729*x9 = -730, D = -4. -/
theorem initial_state (t : Int) :
    (531441 * t + 349919) - 729 * (729 * t + 481) = -730 ∧
    (729 : Int) = pow3 6 ∧ (531441 : Int) = pow3 12 := by
  refine ⟨by omega, by decide, by decide⟩

/-- Entry states absorb with the specified parity step. -/
theorem entry_absorbs :
    upd 1 1 true = (2, 0) ∧ upd 3 (-1) false = (2, 0) ∧
    upd 2 0 false = (2, 0) ∧ upd 2 0 true = (2, 0) := by
  decide

/-- Catalogue packaging: StepOnS link is an explicit hypothesis. -/
theorem stepOnS_of_catalogue {StepOnS : Prop}
    (hcat : (∀ D W : Int, ∀ p : Bool,
      upd D W p = (2, 0) ↔
        (D = 2 ∧ W = 0 ∧ p = false) ∨ (D = 2 ∧ W = 0 ∧ p = true) ∨
        (D = 1 ∧ W = 1 ∧ p = true) ∨ (D = 3 ∧ W = -1 ∧ p = false)) →
      StepOnS) :
    StepOnS :=
  hcat upd_eq_two_zero_iff

end PairWalkDW

#print axioms PairWalkDW.upd_eq_two_zero_iff
#print axioms PairWalkDW.upd_snd_abs_bound
#print axioms PairWalkDW.initial_state
