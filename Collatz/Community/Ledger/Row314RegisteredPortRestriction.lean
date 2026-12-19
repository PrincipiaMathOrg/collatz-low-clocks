import Collatz.Community.Ledger.Row314AffineRegisteredPrefix
import Collatz.Community.Ledger.Row314Common13OddTraces

namespace CollatzConjecture.Row314RegisteredPortRestriction
open Row314AffineWordReplay (run)
open Row314Common13OddTraces (Pair Ports after)
open Row314AffineRegisteredPrefix (restrict)

/-- Select exactly the natural subprogression with index i+j*k. -/
def select (p : Pair) (i j : Nat) : Pair := (p.1+p.2*i,p.2*j)

def Ports.selectBoth (p : Ports) (i j : Nat) : Ports :=
  ⟨select p.lower i j, select p.upper i j⟩

theorem both {h a s : Nat} {p : Ports} (positive : 0<a)
    (ok : after h (a,s) = some p) (i j : Nat) :
    after h (select (a,s) i j) = some (Ports.selectBoth p i j) := by
  cases low : run h a s with
  | none => simp [after,low] at ok
  | some lo =>
    cases high : run h (9*a-1) (9*s) with
    | none => simp [after,low,high] at ok
    | some hi =>
      have result : Ports.mk lo hi = p := by simpa [after,low,high] using ok
      subst p
      have first := restrict (b:=lo.1) (e:=lo.2) low i j
      have second := restrict (b:=hi.1) (e:=hi.2) high i j
      have upper : 9*(a+s*i)-1=(9*a-1)+(9*s)*i := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        omega
      simp [select,Ports.selectBoth,after,upper,← Nat.mul_assoc,first,second]

private theorem branches {h a s : Nat} {p : Ports} (ok : after h (a,s) = some p) :
    run h a s = some p.lower ∧ run h (9*a-1) (9*s) = some p.upper := by
  cases lo : run h a s with
  | none => simp [after,lo] at ok
  | some x =>
    cases hi : run h (9*a-1) (9*s) with
    | none => simp [after,lo,hi] at ok
    | some y =>
      have eqn : Ports.mk x y = p := by simpa [after,lo,hi] using ok
      subst p
      exact ⟨rfl,rfl⟩

/-- Precompute a registered donor's first h ticks on both physical ports once.
    Each later subprogression pays only for the two remaining words. -/
theorem suffixes {h n a s i j : Nat} {p q : Ports} (positive : 0<a)
    (ok : after h (a,s) = some p)
    (low : run n (p.lower.1+p.lower.2*i) (p.lower.2*j) = some q.lower)
    (high : run n (p.upper.1+p.upper.2*i) (p.upper.2*j) = some q.upper) :
    after (h+n) (select (a,s) i j) = some q := by
  have checked := both positive ok i j
  obtain ⟨foundLow,foundHigh⟩ := branches checked
  have l := Row314AffineRegisteredPrefix.append foundLow (c:=q.lower.1) (f:=q.lower.2) low
  have u := Row314AffineRegisteredPrefix.append foundHigh (c:=q.upper.1) (f:=q.upper.2) high
  change after (h+n) (a+s*i,s*j) = some q
  simp only [select, Ports.selectBoth] at l u
  cases q
  simpa [after,l,u]

#print axioms both
#print axioms suffixes
end CollatzConjecture.Row314RegisteredPortRestriction
