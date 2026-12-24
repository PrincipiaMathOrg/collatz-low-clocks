import Collatz.Community.Ledger.Row314CommonTernaryCounting

namespace CollatzConjecture.Row314CommonTernaryUnion
open Row314CommonTernaryCounting

/-- Join two original proof trees on the same progression, examining at most d trits. -/
def join {F : Nat → Prop} {r m : Nat} : Nat → Cover F r m → Cover F r m → Cover F r m
  | _, .gap, b => b
  | _, .full h, _ => .full h
  | _, a, .gap => a
  | _, _, .full h => .full h
  | 0, .fork _ _ _, .fork _ _ _ => .gap
  | d+1, .fork a b c, .fork x y z => .fork (join d a x) (join d b y) (join d c z)

private theorem gap_read {F : Nat → Prop} {r m : Nat} (d k : Nat) :
    read d (shape (Cover.gap : Cover F r m)) k = false := by cases d <;> rfl

private theorem full_read {F : Nat → Prop} {r m : Nat} (g : ∀ k, F (r + m * k)) (d k : Nat) :
    read d (shape (Cover.full g)) k = true := by cases d <;> rfl

private theorem zero_fork {F : Nat → Prop} {r m : Nat}
    (a : Cover F r (3*m)) (b : Cover F (r+m) (3*m)) (c : Cover F (r+2*m) (3*m)) (k : Nat) :
    read 0 (shape (.fork a b c)) k = false := rfl

private theorem next_fork {F : Nat → Prop} {r m : Nat}
    (a : Cover F r (3*m)) (b : Cover F (r+m) (3*m)) (c : Cover F (r+2*m) (3*m)) (d k : Nat) :
    read (d+1) (shape (.fork a b c)) k =
      (if k % 3 = 0 then read d (shape a) (k/3)
       else if k % 3 = 1 then read d (shape b) (k/3) else read d (shape c) (k/3)) := rfl

/-- The joined certificate accepts exactly the union of the two input address sets. -/
theorem read_join {F : Nat → Prop} {r m : Nat} (d : Nat) (a b : Cover F r m) (k : Nat) :
    read d (shape (join d a b)) k = (read d (shape a) k || read d (shape b) k) := by
  induction d generalizing r m k with
  | zero => cases a <;> cases b <;> simp [join, gap_read, full_read, zero_fork]
  | succ d ih =>
    cases a <;> cases b <;>
      simp only [join, gap_read, full_read, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, next_fork]
    all_goals by_cases h : k % 3 = 0 <;> by_cases j : k % 3 = 1 <;> simp only [h, j, ↓reduceIte, ih] <;> rfl

end CollatzConjecture.Row314CommonTernaryUnion
#print axioms CollatzConjecture.Row314CommonTernaryUnion.read_join
