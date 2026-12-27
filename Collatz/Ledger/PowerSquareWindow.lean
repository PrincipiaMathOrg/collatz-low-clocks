import Collatz.Ledger.PowerSquareEdgeData

/-!
# The last six forward positions and the first five reverse heights

At the first common cost the entire sixth shift on the forward
side is paid even without the endpoint seed. For the reverse step
the upper seed matters. A terminal odd part on the fifth shift
can also be treated by the odd fork.
-/
namespace CollatzConjecture.PowerSquareFirst
open PowerSquareEdgeData
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerShortTree (val)
open PowerSixShort (turn)
open Row314TowerZero (zero_line minus_line)
open PowerRayTernary (oddStep)
open PowerShiftWindow (Free)
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {x k t j a h r : ℕ}

theorem Prior.restrict (p : Prior P k) (b : x ≤ k) : Prior P x :=
  fun _ y o => p _ (lt_of_lt_of_le y b) o

theorem forward_six (i : Inv P) (o : P 1) (l : Prior P k)
    (e : 64*t=27*k+1) (y : P t) : P (t-1) := by
  have f:=PowerShiftPrefix.residue (q:=64) 19 (by decide) (by decide) e
  obtain ⟨j,rfl⟩ : ∃ j, t=27*j+19 := ⟨t/27,by clear e;omega⟩
  have w:=Row18.solved P i j k (by unfold val;omega) o l
    ⟨fun _ => by unfold val;rwa [show 27*j+18+1=27*j+19 by omega],by intro h;omega⟩
  rwa [show 27*j+19-1=val 27 18 j by unfold val;omega]

/-- If the seed is odd the target halves. Otherwise the seed itself halves. -/
theorem six (i : Inv P) (o : P 1) (l : Prior P k)
    (e : 64*t=27*k+1) : P (t-1) := by
  by_cases v : t%2=1
  · rw [show t-1=2*(t/2) by omega,halves i]
    exact interval i o l (by omega) (by omega)
  apply forward_six i o l e
  rw [show t=2*(t/2) by omega,halves i]
  exact interval i o l (by omega) (by omega)

theorem reverse_six (i : Inv P) (o : P 1) (l : Prior P k)
    (e : 64*t=27*k+1) (v : t%2=1) (y : P (27*k)) : P t := by
  have f:=PowerShiftPrefix.residue (q:=64) 19 (by decide) (by decide) e
  obtain ⟨j,rfl⟩ : ∃ j, t=54*j+19 := ⟨t/54,by clear e;omega⟩
  exact Row19.solved P i j k (by unfold val;omega) o l
    ⟨by intro h;omega,fun _ => y⟩

theorem shifted (i : Inv P) (o : P 1) (p : Prior P k) (s : 6 ≤ j)
    (e : 2^j*t=27*k+1) (u : 1 < t) : P (t-1) := by
  rcases eq_or_lt_of_le s with rfl|g
  · exact six i o p e
  exact shorten i o p g u e

theorem tower (i : Inv P) (o : P 1) (p : Prior P k) (e : 2^h*r=27*k+1)
    (v : 0 < r) (s : a+6 ≤ h) (g : 1 < 2^a*r) : P (3^a*r-1) := by
  apply (minus_line i a r v).mp
  exact shifted i o p (j:=h-a) (by omega)
    (by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : a ≤ h),e]) g

theorem forward_free (i : Inv P) (o : P 1) (p : Prior P k) (e : 2^h*r=27*k+1)
    (v : 0 < r) (no : ¬P (27*k)) : Free h r 6 := by
  have g : ¬P (3^h*r-1) := by rwa [←minus_line i h r v,e,Nat.add_sub_cancel]
  exact Free.from_prior i v g (fun _ s _ y => tower i o p e v (by omega) y)

theorem reverse_limit (i : Inv P) (o : P 1) (p : Prior P k) (e : 2^h*r=27*k+1)
    (u : r%2=1) (y : P (27*k)) (no : ¬P r) : h ≤ 5 := by
  by_contra! g
  rcases (show h=6 ∨ 7 ≤ h by omega) with rfl|v
  · exact no (reverse_six i o p e u y)
  exact no (seven i o p v (by omega) e)

/-- For odd t=2 mod 3, the two seeds are ordinary values at w and 2w+1.
An already reached w/2 settles the remaining choice. -/
theorem neighbor (i : Inv P) (o : P 1) (l : Prior P k)
    (e : t%6=5) (u : 5 < t) (small : 40*((t-5)/6)<9*k) (f : P t) : P (t-1) := by
  let w:=(t-2)/3
  have odd : w%2=1 := by unfold w;omega
  have r : 3*w+2=t := by unfold w;omega
  have a : P (2*w+1) := (turn i (x:=2*w+1) (y:=t) (by omega) (by omega)).mpr f
  have b : P w := by
    rcases PowerSixTriple.triple i odd with h|h
    · exact h.mpr (interval i o l (by unfold w;omega) (by unfold w;omega))
    exact h.mpr a
  rw [show t-1=1+3*w by omega]
  exact (oddStep i odd).mp b

theorem five (i : Inv P) (o : P 1) (l : Prior P k)
    (e : 32*t=27*k+1) (v : t%2=1) (f : P t) : P (t-1) := by
  have g:=PowerShiftPrefix.residue (q:=32) 11 (by decide) (by decide) e
  exact neighbor i o l (by omega) (by omega) (by omega) f

#print axioms Prior.restrict
#print axioms forward_six
#print axioms six
#print axioms reverse_six
#print axioms shifted
#print axioms tower
#print axioms forward_free
#print axioms reverse_limit
#print axioms neighbor
#print axioms five
end CollatzConjecture.PowerSquareFirst
