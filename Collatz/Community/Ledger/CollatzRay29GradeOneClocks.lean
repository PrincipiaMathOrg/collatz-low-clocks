import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.CollatzRay29GradeOneClocks

open CollatzSameClockFirstHit (run First)
open CollatzSequentialRay (ray29)

def buyer24 (i : ℕ) : ℕ := 1215985532833810 + 722204136308736 * i
def buyer38 (i : ℕ) : ℕ := 27328816145309842 + 16231265527136256 * i
def port (i : ℕ) : ℕ := 1426592066453 + 3^25 * i

private theorem asIterate (k x : ℕ) : run k x = shortcutStep^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change CoefficientForms.shortcut (run k x) = _
    rw [ih, Function.iterate_succ_apply']
    let n := shortcutStep^[k] x
    change (if n % 2 = 0 then n/2 else (3*n+1)/2) =
      (if Even n then n/2 else (3*n+1)/2)
    simp only [Nat.even_iff]

private theorem affine (k a s i : ℕ)
    (base : shortcutStep^[k] a = 1426592066453)
    (slope : shortcutSlope k a * s = 3^25) :
    run k (a + (2^k * s) * i) = port i := by
  rw [asIterate, Nat.mul_assoc, shortcutIterate_add_pow, base, ← Nat.mul_assoc, slope]
  rfl

/-- Four literal ordinary paths on every natural index. -/
theorem physical (i : ℕ) :
    run 24 (ray29 i) = port i ∧ run 24 (buyer24 i) = port i ∧
    run 38 (buyer38 i) = port i ∧ run 38 (9 * buyer38 i - 1) = port i := by
  have h₁ := affine 24 5004055690642 177147 i (by decide +kernel) (by decide +kernel)
  have h₂ := affine 24 1215985532833810 43046721 i (by decide +kernel) (by decide +kernel)
  have h₃ := affine 38 27328816145309842 59049 i (by decide +kernel) (by decide +kernel)
  have h₄ := affine 38 245959345307788577 531441 i (by decide +kernel) (by decide +kernel)
  have upper : 9 * buyer38 i - 1 = 245959345307788577 + (2^38*531441)*i := by
    unfold buyer38
    norm_num
    omega
  exact ⟨h₁, h₂, h₃, upper ▸ h₄⟩

private theorem run_add (a b x : ℕ) : run (a+b) x = run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg CoefficientForms.shortcut ih

private theorem staysSmall {x : ℕ} (h : x ≤ 2) (k : ℕ) : run k x ≤ 2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change CoefficientForms.shortcut (run k x) ≤ 2
    change (if run k x % 2 = 0 then run k x / 2 else (3 * run k x + 1) / 2) ≤ 2
    split <;> omega

private theorem splitFirst {x k y : ℕ} (eq : run k x = y) (large : 2 < y) (h : ℕ) :
    First x h ↔ ∃ r, h = k+r ∧ First y r := by
  constructor
  · intro first
    have late : k ≤ h := by
      by_contra! early
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le early.le
      have small := staysSmall (by decide : 1 ≤ 2) r
      rw [← first.1, ← run_add, ← hr, eq] at small
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
    refine ⟨r,rfl,?_,?_⟩
    · rw [← eq, ← run_add]
      exact first.1
    · intro j hj
      rw [← eq, ← run_add]
      exact first.2 _ (by omega)
  · rintro ⟨r, rfl, last⟩
    exact CollatzSameClockFirstHit.prepend (eq ▸ large) (eq ▸ last)

/-- The first-hit clock on the first buyer agrees with the input clock. Both
arms of the second buyer have exactly fourteen additional steps. -/
theorem firsts (i h : ℕ) :
    (First (ray29 i) h ↔ First (buyer24 i) h) ∧
    (First (ray29 i) h ↔ First (buyer38 i) (h+14)) ∧
    (First (ray29 i) h ↔ First (9*buyer38 i-1) (h+14)) := by
  obtain ⟨r,a,b,c⟩ := physical i
  have large : 2 < port i := by unfold port; omega
  have shifts : (∃ q, h=24+q ∧ First (port i) q) ↔
      (∃ q, h+14=38+q ∧ First (port i) q) := by
    constructor <;> rintro ⟨q,hq,hf⟩ <;> exact ⟨q,by omega,hf⟩
  exact ⟨(splitFirst r large h).trans (splitFirst a large h).symm,
    (splitFirst r large h).trans (shifts.trans (splitFirst b large (h+14)).symm),
    (splitFirst r large h).trans (shifts.trans (splitFirst c large (h+14)).symm)⟩

#print axioms physical
#print axioms firsts

end CollatzConjecture.CollatzRay29GradeOneClocks
