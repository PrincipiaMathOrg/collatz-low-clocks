import Collatz.Community.Ledger.CollatzRay29GradeOneClocks

namespace CollatzConjecture.Row314Ray29ExtremalOwners

open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run First)
open CollatzSequentialRay (ray29)
open CollatzRay29GradeOneClocks (port)

private theorem front (h x : Nat) : run (h+1) x = run h (shortcut x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem first_step (x h : Nat) :
    First x (h+1) ↔ x ≠ 1 ∧ First (shortcut x) h := by
  constructor
  · rintro ⟨hit, early⟩
    refine ⟨early 0 (by omega), (front h x).symm.trans hit, ?_⟩
    intro i hi
    rw [← front]
    exact early _ (by omega)
  · rintro ⟨ne, hit, early⟩
    refine ⟨(front h x).trans hit, ?_⟩
    intro i hi
    cases i with
    | zero => exact ne
    | succ i => rw [front]; exact early _ (by omega)

private theorem pow_first (h : Nat) : First (2^h) h := by
  induction h with
  | zero => exact ⟨rfl, by omega⟩
  | succ h ih =>
    rw [pow_succ, first_step]
    have evenStep : shortcut (2^h * 2) = 2^h := by
      exact (ite_eq_left (show (2^h*2) % 2 = 0 by omega)).trans (by omega)
    rw [evenStep]
    exact ⟨by omega, ih⟩

private theorem endpoint_bound {x h : Nat} (hit : run h x = 1) : x ≤ 2^h := by
  induction h generalizing x with
  | zero => change x = 1 at hit; omega
  | succ h ih =>
    rw [front] at hit
    have bound := ih hit
    change (if x % 2 = 0 then x/2 else (3*x+1)/2) ≤ 2^h at bound
    rw [pow_succ]
    split at bound <;> omega

private theorem upper_third {x h : Nat} (f : First x h) (high : 2^h < 3*x) :
    x = 2^h := by
  induction h generalizing x with
  | zero => exact f.1
  | succ h ih =>
    obtain ⟨_, tail⟩ := (first_step x h).mp f
    rw [pow_succ] at high ⊢
    by_cases parity : x%2 = 0
    · have st : shortcut x = x/2 := ite_eq_left parity
      rw [st] at tail
      have pure := ih tail (by omega)
      omega
    · have st : shortcut x = (3*x+1)/2 := ite_eq_right parity
      have cap := endpoint_bound tail.1
      rw [st] at cap
      omega

private theorem classify {x h : Nat} (f : First x h) (high : 2^h < 9*x) :
    x = 2^h ∨ ∃ j : Nat, j+4 ≤ h ∧ 3*x + 2^j = 2^h := by
  induction h generalizing x with
  | zero => exact Or.inl f.1
  | succ h ih =>
    obtain ⟨ne, tail⟩ := (first_step x h).mp f
    rw [pow_succ] at high
    by_cases parity : x%2 = 0
    · have st : shortcut x = x/2 := ite_eq_left parity
      rw [st] at tail
      rcases ih tail (by omega) with eq | ⟨j, bound, eq⟩
      · left; rw [pow_succ]; omega
      · refine Or.inr ⟨j+1, by omega, ?_⟩
        rw [pow_succ 2 j, pow_succ 2 h]
        omega
    · have st : shortcut x = (3*x+1)/2 := ite_eq_right parity
      rw [st] at tail
      have pure := upper_third tail (by omega)
      have atLeast : 3 ≤ h := by
        by_contra! small
        have short : (2:Nat)^h ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at short
        omega
      refine Or.inr ⟨0, by omega, ?_⟩
      rw [pow_succ]; simp only [pow_zero]; omega

/-- The exact one-odd equation, with a long enough final halving segment,
gives a true first hit, including the exclusion of an earlier hit. -/
theorem oneOdd {x h j : Nat} (bound : j+4 ≤ h) (word : 3*x+2^j = 2^h) :
    First x h := by
  induction j generalizing x h with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      rw [pow_succ] at word
      simp only [pow_zero] at word
      have large : 2^3 ≤ (2:Nat)^h := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at large
      have parity : x%2 ≠ 0 := by omega
      have st : shortcut x = (3*x+1)/2 := ite_eq_right parity
      rw [first_step, st]
      have eq : (3*x+1)/2 = 2^h := by omega
      exact ⟨by omega, eq ▸ pow_first h⟩
  | succ j ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [pow_succ 2 j, pow_succ 2 h] at word
      have parity : x%2 = 0 := by omega
      have st : shortcut x = x/2 := ite_eq_left parity
      rw [first_step, st]
      exact ⟨by omega, ih (by omega) (by omega)⟩

private theorem run_add (a b x : Nat) : run (a+b) x = run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg shortcut ih

private theorem ray_shift (t h : Nat) :
    First (ray29 t) (24+h) ↔ First (port t) h := by
  have meet := (CollatzRay29GradeOneClocks.physical t).1
  constructor
  · rintro ⟨hit, early⟩
    rw [run_add, meet] at hit
    refine ⟨hit, ?_⟩
    intro i hi
    rw [← meet, ← run_add]
    exact early _ (by omega)
  · intro tail
    have large : 2 < port t := by change 2 < 1426592066453 + 3^25*t; omega
    exact CollatzSameClockFirstHit.prepend (meet ▸ large) (meet ▸ tail)

/-- Above one ninth of the largest possible section start these two integer
equations classify the original numbered buyer's exact first hit. -/
theorem ray_iff (t h : Nat) (high : 2^h < 9 * port t) :
    First (ray29 t) (24+h) ↔
      port t = 2^h ∨ ∃ j : Nat, j+4 ≤ h ∧ 3 * port t + 2^j = 2^h := by
  rw [ray_shift]
  constructor
  · exact fun f => classify f high
  · rintro (eq | ⟨j, bound, word⟩)
    · rw [eq]; exact pow_first h
    · exact oneOdd bound word

private theorem asIterate (k x : Nat) : run k x = shortcutStep^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change shortcut (run k x) = _
    rw [ih, Function.iterate_succ_apply']
    let n := shortcutStep^[k] x
    change (if n % 2 = 0 then n/2 else (3*n+1)/2) =
      (if Even n then n/2 else (3*n+1)/2)
    simp only [Nat.even_iff]

/-- The classification directly on the original shortcutStep iterates. -/
theorem ordinary_iff (t h : Nat) (high : 2^h < 9 * port t) :
    (shortcutStep^[24+h] (ray29 t) = 1 ∧
      ∀ d < 24+h, shortcutStep^[d] (ray29 t) ≠ 1) ↔
      port t = 2^h ∨ ∃ j : Nat, j+4 ≤ h ∧ 3 * port t + 2^j = 2^h := by
  have physical := ray_iff t h high
  change (run (24+h) (ray29 t) = 1 ∧ ∀ d < 24+h, run d (ray29 t) ≠ 1) ↔ _ at physical
  simpa only [asIterate] using physical

/-- An eligible pure power is the largest original buyer at that clock. -/
theorem pure_maximal (t h : Nat) (power : port t = 2^h) :
    First (ray29 t) (24+h) ∧ ∀ u, First (ray29 u) (24+h) → u ≤ t := by
  refine ⟨(ray_shift t h).mpr (power ▸ pow_first h), ?_⟩
  intro u hit
  have cap := endpoint_bound ((ray_shift u h).mp hit).1
  rw [← power] at cap
  change 1426592066453 + 3^25 * u ≤ 1426592066453 + 3^25 * t at cap
  norm_num at cap
  omega

/-- If there is no pure-power owner, the eligible one-odd owner with
smallest exponent is a largest original buyer at that clock. -/
theorem maximal (t h j : Nat) (bound : j+4 ≤ h) (word : 3 * port t + 2^j = 2^h)
    (noPower : ∀ u, port u ≠ 2^h)
    (least : ∀ u k, k+4 ≤ h → 3 * port u + 2^k = 2^h → j ≤ k) :
    First (ray29 t) (24+h) ∧ ∀ u, First (ray29 u) (24+h) → u ≤ t := by
  have half : (2:Nat)^(j+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at half
  have pos : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
  have high : 2^h < 9 * port t := by omega
  refine ⟨(ray_shift t h).mpr (oneOdd bound word), ?_⟩
  intro u hit
  by_contra! larger
  have more : port t < port u := by
    change 1426592066453 + 3^25 * t < 1426592066453 + 3^25 * u
    norm_num
    omega
  rcases (ray_iff u h (by omega)).mp hit with eq | ⟨k, hk, eq⟩
  · exact noPower u eq
  · have pk := Nat.pow_le_pow_right (n := 2) (by decide) (least u k hk eq)
    omega

#print axioms oneOdd
#print axioms ray_iff
#print axioms ordinary_iff
#print axioms pure_maximal
#print axioms maximal
end CollatzConjecture.Row314Ray29ExtremalOwners
