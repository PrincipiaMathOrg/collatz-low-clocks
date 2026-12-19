import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314AffineRegisteredPrefix
open Row314AffineWordReplay (run)

/-- A registered affine trace can be used by every arithmetic subprogression,
    without evaluating the original shortcut steps again. -/
theorem restrict {h a s b e : Nat} (ok : run h a s = some (b,e)) (i j : Nat) :
    run h (a+s*i) (s*j) = some (b+e*i,e*j) := by
  induction h generalizing a s b e with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at ok
    rcases ok with ⟨rfl,rfl⟩
    rfl
  | succ h ih =>
    by_cases hs : s%2=0
    · have factor : s=2*(s/2) := by omega
      have times (x : Nat) : s*x=2*((s/2)*x) := by
        calc
          _ = (2*(s/2))*x := congrArg (fun z => z*x) factor
          _ = _ := by ring
      have phase : (a+s*i)%2=a%2 := by rw [times i]; omega
      have stride : (s*j)%2=0 := by rw [times j]; omega
      have half : (s*j)/2=(s/2)*j := by rw [times j]; omega
      simp only [run, if_pos hs] at ok
      simp only [run, if_pos stride, phase, half]
      by_cases ha : a%2=0
      · simp only [if_pos ha] at ok ⊢
        have hsum : (a+s*i)/2=a/2+s/2*i := by rw [times i]; omega
        rw [hsum]
        exact ih ok
      · simp only [if_neg ha] at ok ⊢
        have num : 3*(a+s*i)+1=(3*a+1)+2*((3*(s/2))*i) := by
          rw [times i]
          ring
        have hsum : (3*(a+s*i)+1)/2=(3*a+1)/2+(3*(s/2))*i := by
          rw [num]
          omega
        rw [hsum]
        simpa only [Nat.mul_assoc] using ih ok
    · simp [run,hs] at ok

/-- An already checked prefix can be followed by a separately checked suffix. -/
theorem append {h n a s b e c f : Nat}
    (prefixProof : run h a s = some (b,e)) (suffixProof : run n b e = some (c,f)) :
    run (h+n) a s = some (c,f) := by
  induction h generalizing a s with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at prefixProof
    rcases prefixProof with ⟨rfl,rfl⟩
    simpa using suffixProof
  | succ h ih =>
    rw [Nat.succ_add]
    simp only [run] at prefixProof ⊢
    split at prefixProof
    · next hs =>
      simp only [if_pos hs]
      split at prefixProof
      · next ha => simpa only [if_pos ha] using ih prefixProof
      · next ha => simpa only [if_neg ha] using ih prefixProof
    · contradiction

/-- The donor's first index and its stride in the registered ray may differ. -/
theorem registered_word {h n a s b e c f i j : Nat} (registered : run h a s = some (b,e))
    (suffixProof : run n (b+e*i) (e*j) = some (c,f)) :
    run (h+n) (a+s*i) (s*j) = some (c,f) :=
  append (restrict registered i j) suffixProof

#print axioms restrict
#print axioms append
#print axioms registered_word
end CollatzConjecture.Row314AffineRegisteredPrefix
