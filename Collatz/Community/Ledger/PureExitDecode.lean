import Collatz.Community.Ledger.PureExitWord
namespace CollatzConjecture.PureExitDecode
open Function PureExitWord

def empty : Word := ⟨0,1,0⟩
private theorem empty_ok : Good empty := by
  constructor
  · decide
  intro x y eq;simpa [empty] using eq

def size (h : ℕ) := 2^h
def decode : ℕ→ℕ→ℕ→Word
  | 0,n,c=>if n=0 then empty else word8 c
  | h+1,n,c=>
    if n≤ size h then decode h n c else
      let M:=2^(8*size h)
      join (decode h (size h) (c%M)) (decode h (n-size h) (c/M))

theorem good (h n c : ℕ) : Good (decode h n c) := by
  induction h generalizing n c with
  | zero=>simp only [decode];split
          · exact empty_ok
          · exact good8 _
  | succ h ih=>simp only [decode];split
               · exact ih .. 
               · exact good_join (ih ..) (ih ..)

theorem receipt (h n code start A C D stop : ℕ)
    (checked : decode h n code=⟨D,A,C⟩) (eq : A*start+C=2^D*stop) :
    shortcutStep^[D] start=stop := by
  have ok:=good h n code;rw [checked] at ok;exact ok.2 _ _ eq
#print axioms receipt
end CollatzConjecture.PureExitDecode
