import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingThirteenProfilesTree

/-! # The TriplingEightProfiles tree: class list and patch code

`banned` lists the charged classes of the stage: all admitted parents outside the rows
(2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), (3;2,5).

A chunk of the tree of this stage is a chunk of `TriplingThirteenProfilesTree` with some leaves replaced
(`patched`).  The replacing trees are written as one number, a range code read by `trees`: tokens
with fixed widths out of 256 (`sym`), old words by their number in `TriplingThirteenProfilesTree.look`, new
words by their macro moves (`prog`), repeated words by a reference to an earlier one (`back`).  A
new word is a list of macro moves: forward steps and the moves `I_k`, `G_k`, `R_k`, each of them
some doublings followed by the letter `3`, `4`, `5`.  The number of doublings and the choice between
halving and odd step depend on the first number of the cell of the leaf, so the letters are filled
in by `resolve` once the patch sits in its chunk.  Nothing here is trusted: every chunk is
re-checked by kernel evaluation of `TriplingChargedClassRank.gSafe` on the resulting letters. -/

namespace CollatzConjecture.TriplingEightProfilesTree
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- The charged classes, as residues of the admitted parents (`b % 9 = 1`): every admitted parent
except those of the rows (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), (3;2,5). -/
def banned : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280),(288,82)]

/-- `banned` is the landed nine-row list followed by the class of the row (3;1,4). -/
theorem banned_eq : banned = TriplingClockTwoNine.marks ++ [(288,82)] := rfl

/-- One symbol of a range code of total width 256: the slot `s` lies in exactly one of the
intervals of the widths; the result is the number of that interval and the rest of the code. -/
def pick : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, q, i => (i,q)
  | w :: ws, s, q, i => if s<w then (i,w*q+s) else pick ws (s-w) q (i+1)

/-- The next symbol of the code `x` under the widths `ws`, and the rest of the code. -/
def sym (ws : List ℕ) (x : ℕ) : ℕ × ℕ := pick ws (x%256) (x/256) 0

/-- Widths of the tokens of a patch code: `0` a word of `TriplingThirteenProfilesTree.look`,
`1` a new word given by its macro moves, `2` a word read before, `3` and `4` join the top two or
three trees, `5` joins the top three words into a fork leaf, `6` the end. -/
def kindTab : List ℕ := [17,51,90,60,16,21,1]

/-- Widths of the sizes of a reference to a word read before: size `0` is the latest word, size
`k+1` is followed by `k` binary digits. -/
def backTab : List ℕ := [20,10,15,17,27,38,40,38,34,13,1,1,1,1]

/-- Widths of the macro moves after a move of kind `c` (`0` start, `1` forward run, `2` `I`,
`3` `G`, `4` `R`): `0` end of the word, `1..5` the moves `I_0..I_4`, `6..8` `G_0..G_2`,
`9..11` `R_0..R_2`, `12` a forward run. -/
def moveTab : ℕ → List ℕ
  | 0 => [1,11,19,4,1,1,2,1,1,1,1,1,212]
  | 1 => [62,76,76,12,4,1,17,1,1,4,1,1,0]
  | 2 => [8,166,36,4,1,1,13,1,1,22,1,1,1]
  | 3 => [1,6,1,1,1,1,1,1,1,1,1,1,239]
  | _ => [7,10,3,1,1,1,1,1,1,1,1,1,227]

/-- Widths of the lengths of a forward run after a move of kind `c`: entry `i<31` is the length
`i+1`, the last entry is followed by the length minus 32 below 64. -/
def runTab : ℕ → List ℕ
  | 0 => [77,23,4,23,9,6,18,16,14,10,7,3,3,2,5,5,4,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1]
  | 2 => [63,21,43,21,1,1,1,21,21,1,1,1,21,1,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 3 => [1,1,60,2,5,1,4,3,7,7,9,8,10,10,9,11,11,11,11,10,10,9,8,8,6,5,4,3,3,2,2,5]
  | _ => [26,10,16,31,16,12,13,15,12,12,12,8,8,9,7,6,7,5,4,4,4,3,3,2,2,2,1,1,1,1,1,2]

/-- The macro moves of a new word, read from the code `x` up to the end symbol: `0` is one
forward step, `1..11` are the moves `I_k`, `G_k`, `R_k` as in `moveTab`. -/
def prog : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, x => ([],x)
  | n+1, c, x =>
    let r := sym (moveTab c) x
    if r.1=0 then ([],r.2)
    else if r.1=12 then
      let l := sym (runTab c) r.2
      let len : ℕ × ℕ := if l.1<31 then (l.1+1,l.2) else (32+l.2%64,l.2/64)
      let t := prog n 1 len.2
      (List.replicate len.1 0 ++ t.1,t.2)
    else
      let t := prog n (if r.1<6 then 2 else if r.1<9 then 3 else 4) r.2
      (r.1 :: t.1,t.2)

/-- A reference to a word read before: how many words back, and the rest of the code. -/
def back (x : ℕ) : ℕ × ℕ :=
  let r := sym backTab x
  if r.1=0 then (0,r.2) else (2^(r.1-1)+r.2%2^(r.1-1),r.2/2^(r.1-1))

/-- The trees of a patch code, last tree first.  `ds` holds the words read so far, latest first;
a new word is kept as `6 :: moves` until `resolve` knows its cell. -/
def trees : ℕ → ℕ → List (List ℕ) → List NCover → List NCover
  | 0, _, _, st => st
  | n+1, x, ds, st =>
    let r := sym kindTab x
    if r.1=0 then
      let w := TriplingThirteenProfilesTree.look (r.2%6293)
      trees n (r.2/6293) (w :: ds) (.word w :: st)
    else if r.1=1 then
      let p := prog 400 0 r.2
      trees n p.2 ((6 :: p.1) :: ds) (.word (6 :: p.1) :: st)
    else if r.1=2 then
      let d := back r.2
      trees n d.2 ds (.word (ds.getD d.1 []) :: st)
    else if r.1=3 then
      (match st with
       | b :: a :: t => trees n r.2 ds (.two a b :: t)
       | _ => st)
    else if r.1=4 then
      (match st with
       | c :: b :: a :: t => trees n r.2 ds (.three a b c :: t)
       | _ => st)
    else if r.1=5 then
      (match st with
       | .word c :: .word b :: .word a :: t => trees n r.2 ds (.fork a b c :: t)
       | _ => st)
    else st

/-- The first number of a cell after the letters of a word. -/
def run : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, l :: w =>
    run (if l=0 then 2*a else if l=1 then a/2 else if l=2 then (3*a+1)/2
      else if l=3 then (2*a-1)/3 else if l=4 then 9*a-1 else (a+1)/9) w

/-- The least number of doublings, among the first `n`, that bring `a` to the residue `r` mod `m`. -/
def seek (m r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => if a%m=r then 0 else seek m r n (2*a)+1

/-- The letters of the macro moves `p` on a cell with first number `a`: a forward step is the
halving `1` or the odd step `2`; `I_k`, `G_k`, `R_k` are the letter `3`, `4`, `5` after the least
number of doublings `0` that makes it possible, plus `2k`, `6k`, `54k` more. -/
def expand : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, t :: p =>
    if t=0 then
      (if a%2=0 then 1 :: expand (a/2) p else 2 :: expand ((3*a+1)/2) p)
    else if t<6 then
      let j := (if a%3=1 then 1 else 0)+2*(t-1)
      List.replicate j 0 ++ (3 :: expand ((2*(2^j*a)-1)/3) p)
    else if t<9 then
      let j := seek 9 1 6 a+6*(t-6)
      List.replicate j 0 ++ (4 :: expand (9*(2^j*a)-1) p)
    else
      let j := seek 81 8 54 a+54*(t-9)
      List.replicate j 0 ++ (5 :: expand ((2^j*a+1)/9) p)

/-- A word of a patch on a cell with first number `a`: `6 :: moves` stands for the letters of
the moves, any other word for itself. -/
def fill (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: p => if t=6 then expand a p else t :: p

/-- The tree on the cell `a + s k` with every word `6 :: moves` replaced by its letters; the
arms of a fork leaf start at `(x-1)/2` and `2x+1`, where `x` is the first number after the prefix. -/
def resolve : NCover → ℕ → ℕ → NCover
  | .word w, a, _ => .word (fill a w)
  | .fork p l r, a, _ =>
    let q := fill a p
    let x := run a q
    .fork q (fill ((x-1)/2) l) (fill (2*x+1) r)
  | .two l r, a, s => .two (resolve l a (2*s)) (resolve r (a+s) (2*s))
  | .three l m r, a, s =>
    .three (resolve l a (3*s)) (resolve m (a+s) (3*s)) (resolve r (a+2*s) (3*s))

/-- Child `i` of a tree. -/
def kid : NCover → ℕ → NCover
  | .two l r, i => if i=0 then l else r
  | .three l m r, i => if i=0 then l else if i=1 then m else r
  | t, _ => t

/-- The leaf numbers given by their gaps: each entry is the number of leaves skipped since the
previous number. -/
def places (gaps : List ℕ) : List ℕ :=
  (gaps.foldl (fun (acc : List ℕ × ℕ) g => ((acc.2+g) :: acc.1,acc.2+g+1)) ([],0)).1.reverse

/-- A tree of `TriplingThirteenProfilesTree` on the cell `a + s k` with the leaves at `places gaps`
(depth-first from 0) replaced by the trees of the patch code `code`. -/
def patched (t : NCover) (a s : ℕ) (gaps : List ℕ) (code : ℕ) : NCover :=
  resolve (TriplingEighteenProfilesTree.patchLeaves t 0
    ((places gaps).zip (trees 100000 code [] []).reverse)).1 a s

#print axioms banned_eq

end CollatzConjecture.TriplingEightProfilesTree
