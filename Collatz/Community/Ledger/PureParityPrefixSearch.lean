import Collatz.Community.Ledger.PureParityPrefixWindow
import Collatz.Community.Ledger.PureParityWordOrbit

namespace CollatzConjecture.PureParityPrefixSearch
open Function PureParitySuffixBounds PureParityPrefixWindow PureParityWordOrbit

structure AffineInput where
  base : ℕ
  stride : ℕ

def AffineInput.eval (a : AffineInput) (q : ℕ) : ℕ := a.base + a.stride*q

def digit : Bool → ℕ
  | false => 0
  | true => 1

def AffineInput.bit (a : AffineInput) (b : Bool) : Bool := parity (a.eval (digit b))

def AffineInput.advance (a : AffineInput) (b : Bool) : AffineInput :=
  ⟨shortcutStep (a.eval (digit b)),oddsFactor (a.eval (digit b))*a.stride⟩

theorem branchWord (a : AffineInput) (b : Bool) (q m : ℕ) :
    orbitWord (m+1) (a.eval (digit b+2*q)) = a.bit b :: orbitWord m ((a.advance b).eval q) := by
  have split : a.eval (digit b+2*q) = a.eval (digit b)+2*(a.stride*q) := by
    unfold AffineInput.eval; ring
  rw [split,orbitWord,parityAddDouble,stepAddDouble]
  change _ :: orbitWord m (shortcutStep (a.eval (digit b)) + oddsFactor (a.eval (digit b))*(a.stride*q)) =
    _ :: orbitWord m (shortcutStep (a.eval (digit b)) + (oddsFactor (a.eval (digit b))*a.stride)*q)
  rw [mul_assoc]
  rfl

/-- Explore low bits of the common parameter. The integer suffix window can
discard a node only if every possible completion has incompatible intercepts. -/
def search (gap : ℕ) : ℕ → List Bool → List Bool → AffineInput → AffineInput → Bool
  | 0, pp, dp, _, _ => decide (oddCount dp = oddCount pp + gap ∧ intercept pp = intercept dp)
  | m+1, pp, dp, p, d =>
    possible pp.length (m+1) gap (oddCount pp) (oddCount dp) (intercept pp : ℤ) (intercept dp : ℤ) &&
      (search gap m (pp ++ [p.bit false]) (dp ++ [d.bit false]) (p.advance false) (d.advance false) ||
       search gap m (pp ++ [p.bit true]) (dp ++ [d.bit true]) (p.advance true) (d.advance true))

theorem searchComplete (gap m q : ℕ) (pp dp : List Bool) (p d : AffineInput)
    (preLen : pp.length = dp.length)
    (slope : oddCount (dp ++ orbitWord m (d.eval q)) = oddCount (pp ++ orbitWord m (p.eval q)) + gap)
    (contact : intercept (pp ++ orbitWord m (p.eval q)) = intercept (dp ++ orbitWord m (d.eval q))) :
    search gap m pp dp p d = true := by
  induction m generalizing pp dp p d q with
  | zero =>
    simp only [orbitWord,List.append_nil] at slope contact
    rw [search,decide_eq_true_eq]
    exact ⟨slope,contact⟩
  | succ m ih =>
    have keep := possibleNecessary pp dp (orbitWord (m+1) (p.eval q))
      (orbitWord (m+1) (d.eval q)) gap preLen (by rw [wordLength,wordLength]) slope contact
    rw [wordLength] at keep
    let b := parity q
    have split : q = digit b + 2*(q/2) := by
      have rem : digit b = q%2 := by
        by_cases h : q%2=1
        · simp [b,parity,h,digit]
        · have rem0 : q%2=0 := by omega
          simp [b,parity,digit,rem0]
      omega
    have app (pre : List Bool) (a : AffineInput) :
        pre ++ orbitWord (m+1) (a.eval q) =
          (pre ++ [a.bit b]) ++ orbitWord m ((a.advance b).eval (q/2)) := by
      conv_lhs => rw [split]
      rw [branchWord,List.append_assoc,List.singleton_append]
    rw [app dp d,app pp p] at slope
    rw [app pp p,app dp d] at contact
    have same : (pp ++ [p.bit b]).length = (dp ++ [d.bit b]).length := by simp [preLen]
    have chosen := ih (q/2) _ _ _ _ same slope contact
    rw [search,keep]
    cases h : b <;> simp only [h] at chosen <;> simp [chosen]

theorem rejectsPowerContact (n gap q ep ed : ℕ) (p d : AffineInput)
    (hp : n ≤ ep) (hd : n ≤ ed) (egap : ep = ed+gap)
    (parentResidue : (3^ep-1) % 2^n = p.eval q % 2^n)
    (donorResidue : (3^ed-1) % 2^n = d.eval q % 2^n)
    (reject : search gap n [] [] p d = false) :
    shortcutStep^[n] (3^ep-1) ≠ shortcutStep^[n] (3^ed-1) := by
  intro hit
  obtain ⟨slope,contact⟩ := powerContact n ep ed hp hd hit
  have pw : orbitWord n (3^ep-1) = orbitWord n (p.eval q) := by
    rw [←wordModPow n (3^ep-1),parentResidue,wordModPow]
  have dw : orbitWord n (3^ed-1) = orbitWord n (d.eval q) := by
    rw [←wordModPow n (3^ed-1),donorResidue,wordModPow]
  rw [pw,dw] at slope contact
  have order : oddCount (orbitWord n (d.eval q)) = oddCount (orbitWord n (p.eval q)) + gap := by omega
  have pass := searchComplete gap n q [] [] p d rfl (by simpa using order) (by simpa using contact)
  rw [reject] at pass
  contradiction

#print axioms branchWord
#print axioms searchComplete
#print axioms rejectsPowerContact
end CollatzConjecture.PureParityPrefixSearch
