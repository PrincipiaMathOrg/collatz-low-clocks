import Collatz.Community.Ledger.Zero81NestedWords
namespace CollatzConjecture.Zero81EncodedWords
open Zero81HeightThreeCells
structure Code where
  digit : ℕ
  length : ℕ
  bits : ℕ
deriving DecidableEq
def decode : ℕ→ℕ→List ℕ
 | 0,_ => []
 | l+1,b => b%6 :: decode l (b/6)
def parent (w : Cell) (j : ℕ) : ℕ×ℕ := (B w j,db w*27)
def donor (w : Cell) (j : ℕ) : ℕ×ℕ := (C w j,w.dc*27)
def codeValid (w : Cell) (c : Code) : Bool := decide (c.digit<27) &&
  Zero81NestedWords.good (parent w c.digit) (donor w c.digit) (decode c.length c.bits)
def previous (w : Cell) (j : ℕ) : Bool :=
  let x:=C w j
  (decide (x%82944≠11035 ∧ x%248832∉Zero81NestedWords.nineList)) ||
  decide (x%82944=11035) || decide (x%248832=241435 ∧
    18313291+18874368*(x/248832)<57*B w j ∧ 18874368*(w.dc*27/248832)≤57*(db w*27))
abbrev Record := Cell × List Code
def digitOK (r : Record) (j : ℕ) := previous r.1 j || r.2.any (fun c=>c.digit==j)
def kept (r : Record) := (List.range 27).filter (digitOK r)
def recordOK (r : Record) := r.2.all (codeValid r.1)
theorem checked {w : Cell} {c : Code} (ok : codeValid w c=true) :
    c.digit<27 ∧ Zero81NestedWords.good (parent w c.digit) (donor w c.digit) (decode c.length c.bits)=true := by
  obtain ⟨lt,hit⟩:=Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true lt,hit⟩
#print axioms checked
end CollatzConjecture.Zero81EncodedWords
