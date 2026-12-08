import Mathlib

/-! An exhaustive inverse-tree test for the two deep clock-20 progressions.
The test keeps every possible affordable first gate, including charged forms.
Its sole reverse-gate candidate is the current parent. -/
namespace CollatzConjecture.TriplingClockTwentyReverseSieve
abbrev Form := ℕ × ℕ

/-- Ordinary inverse paths with separate caps on doubling and inverse odd steps. -/
inductive Reach (D I : Form → Option Form) : ℕ → ℕ → Form → Form → Prop where
  | here {d i a} : Reach D I d i a a
  | viaD {d i a b c} (edge : D a = some b) (tail : Reach D I d i b c) :
      Reach D I (d+1) i a c
  | viaI {d i a b c} (edge : I a = some b) (tail : Reach D I d i b c) :
      Reach D I d (i+1) a c

private def visit (n : ℕ) (child : Option Form) (next : ℕ → Form → Bool) : Bool :=
  match n, child with
  | k+1, some b => next k b
  | _, _ => true

private def scan (D I : Form → Option Form) (good : Form → Bool) : ℕ → ℕ → ℕ → Form → Bool
  | 0, _, _, a => good a
  | f+1, d, i, a => good a &&
      (visit d (D a) (fun k b => scan D I good f k i b) &&
       visit i (I a) (fun k b => scan D I good f d k b))

private theorem scan_sound {D I : Form → Option Form} {good : Form → Bool}
    {d i : ℕ} {a b : Form} (p : Reach D I d i a b) : ∀ f, d+i ≤ f →
    scan D I good f d i a = true → good b = true := by
  induction p with
  | here =>
    intro f _ h
    cases f with
    | zero => exact h
    | succ f =>
      simp only [scan, Bool.and_eq_true] at h
      exact h.1
  | viaD edge _ ih =>
    intro f bound h
    cases f with
    | zero => omega
    | succ f =>
      simp only [scan, edge, visit, Bool.and_eq_true] at h
      exact ih f (by omega) h.2.1
  | viaI edge _ ih =>
    intro f bound h
    cases f with
    | zero => omega
    | succ f =>
      simp only [scan, edge, visit, Bool.and_eq_true] at h
      exact ih f (by omega) h.2.2

def twice (x : Form) : Option Form := some (2*x.1,2*x.2)
def inverseOdd (x : Form) : Option Form :=
  if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3,2*x.2/3) else none

def NoExit (b S : ℕ) (x : Form) : Prop :=
  38*x.2>S ∧ ¬(x.1%9=1 ∧ x.2%9=0 ∧ x.2≤S) ∧
    ((x.1%81=8 ∧ x.2%81=0 ∧ x.2≤9*S) → x=(9*b-1,9*S))

private instance (b S : ℕ) (x : Form) : Decidable (NoExit b S x) := by
  unfold NoExit
  infer_instance

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem row29 : scan twice inverseOdd (fun x => decide
    (NoExit 9992981759131648 10133099161583616 x)) 56 22 34
    (16446574721217581,16677181699666569) = true := by decide +kernel

private theorem row39 : scan twice inverseOdd (fun x => decide
    (NoExit 2792667725330120704 10376293541461622784 x)) 66 21 45
    (795121467328402264907,2954312706550833698643) = true := by decide +kernel

theorem noExit29 {x : Form} (p : Reach twice inverseOdd 22 34
    (16446574721217581,16677181699666569) x) :
    NoExit 9992981759131648 10133099161583616 x :=
  of_decide_eq_true (scan_sound p 56 (by decide) row29)

theorem noExit39 {x : Form} (p : Reach twice inverseOdd 21 45
    (795121467328402264907,2954312706550833698643) x) :
    NoExit 2792667725330120704 10376293541461622784 x :=
  of_decide_eq_true (scan_sound p 66 (by decide) row39)

#print axioms noExit29
#print axioms noExit39
end CollatzConjecture.TriplingClockTwentyReverseSieve
