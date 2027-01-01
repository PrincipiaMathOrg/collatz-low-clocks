import Collatz.Community.Ledger.OneFamilySourceCandidate
namespace CollatzConjecture.OneFamily2828Special
open OneFamilySparse14567Pure (Row readRows chunks digit unpack)
open OneFamilySourceCandidate (accepts)
def checkChunk (block : Nat × Nat × String) : Bool :=
  (readRows block.1 block.2.1 (unpack block.2.2)).all accepts

def atChunk (i : Nat) : Bool := checkChunk (chunks[i]!)

theorem attested (i n start bits : Nat) (cs : List Char)
    (literal : chunks[i]! = (n,start,String.ofList cs))
    (code : cs.foldr (fun c k => digit c + 64*k) 0 = bits)
    (rows : (readRows n start bits).all accepts = true) : atChunk i = true :=
  OneFamilySourceCandidate.verify_of_decoded accepts i n start bits cs literal code rows

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000


def span : Nat → Nat → Prop
  | 0, _ => True
  | n+1, a => atChunk a=true ∧ span n (a+1)

theorem merge (left right start : Nat) (h : span left start)
    (k : span right (start+left)) : span (left+right) start := by
  induction left generalizing start with
  | zero => simpa using k
  | succ n ih =>
    rw [Nat.succ_add]
    refine ⟨h.1,ih (start+1) h.2 ?_⟩
    simpa only [show start+1+n=start+(n+1) by omega] using k

theorem get (n a i : Nat) (s : span n a) (lt : i<n) : atChunk (a+i)=true := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact s.1
    | succ i =>
      simpa only [show a+(i+1)=a+1+i by omega] using ih (a+1) i s.2 (by omega)


theorem original_verifies (i : Nat) : OneFamilySourceCandidate.verify accepts i=atChunk i := rfl
end CollatzConjecture.OneFamily2828Special
