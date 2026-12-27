import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeTree
import Collatz.Community.Ledger.TriplingEighteenProfilesWords

/-! # The TriplingEighteenProfiles tree, part 1: class list, patching and first chunks

The cover of `TriplingClockThreeTree` with 319 leaves replaced, so that no gate is bought in the
classes of 6 more profiles.  Chunk `q_i` is the landed chunk `TriplingClockThreeTree.p_i`, as it
is or with some leaves replaced (`patched`); `w_i` re-checks it by kernel evaluation of
`TriplingChargedClassRank.gSafe` under the longer class list `banned`. -/

namespace CollatzConjecture.TriplingEighteenProfilesTree
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- The charged classes: those of `TriplingClockThreeTree.banned` and the classes of the profiles
(3;6,8), (3;5,7), (3;5,8), (3;4,6), (3;4,7), (3;3,6). -/
def banned : List (ℕ × ℕ) :=
  TriplingClockThreeTree.banned ++
  [(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8)]

/-- Word `i`: the words of `TriplingClockThreeTree.look` first, then the new ones. -/
def look (i : ℕ) : List ℕ :=
  if i<3030 then TriplingClockThreeTree.look i
  else TriplingLowClockTree.unpack 400 (TriplingEighteenProfilesWords.dictA[i-3030]!)

/-- Replace the leaves whose numbers (depth-first, counted from the second argument) head the
list by the trees paired with them. -/
def patchLeaves : NCover → ℕ → List (ℕ × NCover) → NCover × ℕ × List (ℕ × NCover)
  | .word w, i, ps =>
    match ps with
    | (j,t) :: rest => if i=j then (t,i+1,rest) else (.word w,i+1,ps)
    | [] => (.word w,i+1,[])
  | .fork p l r, i, ps =>
    match ps with
    | (j,t) :: rest => if i=j then (t,i+1,rest) else (.fork p l r,i+1,ps)
    | [] => (.fork p l r,i+1,[])
  | .two l r, i, ps =>
    let x := patchLeaves l i ps
    let y := patchLeaves r x.2.1 x.2.2
    (.two x.1 y.1,y.2.1,y.2.2)
  | .three l m r, i, ps =>
    let x := patchLeaves l i ps
    let y := patchLeaves m x.2.1 x.2.2
    let z := patchLeaves r y.2.1 y.2.2
    (.three x.1 y.1 z.1,z.2.1,z.2.2)

/-- A landed chunk with the leaves numbered `idx` replaced by the trees coded in `code` (the
postfix code of `TriplingChargedClassRank.dec`, several trees in a row). -/
def patched (t : NCover) (idx : List ℕ) (code : ℕ) : NCover :=
  (patchLeaves t 0 (idx.zip (dec look 4096 100000 code []).reverse)).1

set_option maxRecDepth 100000

def q2 : NCover := TriplingClockThreeTree.p2
theorem w2 : gSafe banned 38 38 q2 2 2=true := by decide +kernel
def q6 : NCover := TriplingClockThreeTree.p6
theorem w6 : gSafe banned 38 38 q6 3 16=true := by decide +kernel
def q8 : NCover := TriplingClockThreeTree.p8
theorem w8 : gSafe banned 38 38 q8 11 48=true := by decide +kernel
def q12 : NCover := TriplingClockThreeTree.p12
theorem w12 : gSafe banned 38 38 q12 27 864=true := by decide +kernel
def q14 : NCover := patched TriplingClockThreeTree.p14 [14,149,150,152] 0x1b187b1871bab03dd3ffc61c6eac0f74ffc6eac0f74ffc6eac0f74fff197
theorem w14 : gSafe banned 38 38 q14 315 2592=true := by decide +kernel
def q15 : NCover := TriplingClockThreeTree.p15
theorem w15 : gSafe banned 38 38 q15 1179 2592=true := by decide +kernel
def q16 : NCover := patched TriplingClockThreeTree.p16 [2,8,117,144,148] 0x668aec7fda2b68ada2ba657995f027aa63aa63c1bea63a98dbefd19f703defa3c96f197
theorem w16 : gSafe banned 38 38 q16 2043 2592=true := by decide +kernel
def q13 : NCover := .three q14 q15 q16
theorem w13 : gSafe banned 38 38 q13 315 864=true := three w14 w15 w16
def q17 : NCover := patched TriplingClockThreeTree.p17 [162,164,165,169,170,172,180] 0x700f785de17298c67f298c67f
theorem w17 : gSafe banned 38 38 q17 603 864=true := by decide +kernel
def q11 : NCover := .three q12 q13 q17
theorem w11 : gSafe banned 38 38 q11 27 288=true := three w12 w13 w17
def q18 : NCover := TriplingClockThreeTree.p18
theorem w18 : gSafe banned 38 38 q18 171 288=true := by decide +kernel
def q10 : NCover := .two q11 q18
theorem w10 : gSafe banned 38 38 q10 27 144=true := two w11 w18
def q20 : NCover := TriplingClockThreeTree.p20
theorem w20 : gSafe banned 38 38 q20 75 432=true := by decide +kernel
def q21 : NCover := patched TriplingClockThreeTree.p21 [18,205] 0x1c7bdcafebcf
theorem w21 : gSafe banned 38 38 q21 219 432=true := by decide +kernel
def q22 : NCover := patched TriplingClockThreeTree.p22 [37,95,159,162,211,214,215,218,219,220] 0x1a2ae8abcd6e8abc4cea2ae8abc1fd275b678d6bfab07fc1fec1fe7343c98f07fc1ff07fc1ff07fc1fec1febf9f07fc1ff07f7103275b678d6bfcd1e23ccc88c0f74ffc8f3
theorem w22 : gSafe banned 38 38 q22 363 432=true := by decide +kernel
def q19 : NCover := .three q20 q21 q22
theorem w19 : gSafe banned 38 38 q19 75 144=true := three w20 w21 w22
def q24 : NCover := patched TriplingClockThreeTree.p24 [31,32,34,35,36,46,106,122,128] 0x1530ab03df02f13ec915c0f7503d4c2ac0f7c0bc4fb245703dd40fb1379e0e78354bf31c6c6ff5e1b4c45c0f754ddcc32a6b03ddadfc6af1abc6af1ab
theorem w24 : gSafe banned 38 38 q24 123 432=true := by decide +kernel
def q26 : NCover := TriplingClockThreeTree.p26
theorem w26 : gSafe banned 38 38 q26 267 864=true := by decide +kernel
def q28 : NCover := TriplingClockThreeTree.p28
theorem w28 : gSafe banned 38 38 q28 699 2592=true := by decide +kernel
def q29 : NCover := TriplingClockThreeTree.p29
theorem w29 : gSafe banned 38 38 q29 1563 2592=true := by decide +kernel
def q30 : NCover := TriplingClockThreeTree.p30
theorem w30 : gSafe banned 38 38 q30 2427 2592=true := by decide +kernel
def q27 : NCover := .three q28 q29 q30
theorem w27 : gSafe banned 38 38 q27 699 864=true := three w28 w29 w30
def q25 : NCover := .two q26 q27
theorem w25 : gSafe banned 38 38 q25 267 432=true := two w26 w27
def q31 : NCover := TriplingClockThreeTree.p31
theorem w31 : gSafe banned 38 38 q31 411 432=true := by decide +kernel
def q23 : NCover := .three q24 q25 q31
theorem w23 : gSafe banned 38 38 q23 123 144=true := three w24 w25 w31
def q9 : NCover := .three q10 q19 q23
theorem w9 : gSafe banned 38 38 q9 27 48=true := three w10 w19 w23
def q34 : NCover := patched TriplingClockThreeTree.p34 [15,21,61,79,91] 0x71c3c70f1c3c70f1c3
theorem w34 : gSafe banned 38 38 q34 43 432=true := by decide +kernel
def q35 : NCover := patched TriplingClockThreeTree.p35 [2,33,36,48,49,52,53,83,253] 0x71c3ac70f1c3b1c372bb305b03df05fc70f1c3c70ed73c47ed73c47f29fca7f1c3
theorem w35 : gSafe banned 38 38 q35 187 432=true := by decide +kernel
def q36 : NCover := patched TriplingClockThreeTree.p36 [170,174] 0x14c56c0f7be4efa7308303defc3
theorem w36 : gSafe banned 38 38 q36 331 432=true := by decide +kernel
def q33 : NCover := .three q34 q35 q36
theorem w33 : gSafe banned 38 38 q33 43 144=true := three w34 w35 w36
def q37 : NCover := TriplingClockThreeTree.p37
theorem w37 : gSafe banned 38 38 q37 91 144=true := by decide +kernel
def q38 : NCover := TriplingClockThreeTree.p38
theorem w38 : gSafe banned 38 38 q38 139 144=true := by decide +kernel
def q32 : NCover := .three q33 q37 q38
theorem w32 : gSafe banned 38 38 q32 43 48=true := three w33 w37 w38
def q7 : NCover := .three q8 q9 q32
theorem w7 : gSafe banned 38 38 q7 11 16=true := three w8 w9 w32
def q5 : NCover := .two q6 q7
theorem w5 : gSafe banned 38 38 q5 3 8=true := two w6 w7
def q43 : NCover := patched TriplingClockThreeTree.p43 [42,44,72,130] 0x6257895f387858bce1c58b
theorem w43 : gSafe banned 38 38 q43 7 432=true := by decide +kernel
def q44 : NCover := patched TriplingClockThreeTree.p44 [29,58] 0x1895e257
theorem w44 : gSafe banned 38 38 q44 151 432=true := by decide +kernel
def q45 : NCover := patched TriplingClockThreeTree.p45 [38,75,95] 0x6895e257a257895f093895e257
theorem w45 : gSafe banned 38 38 q45 295 432=true := by decide +kernel
def q42 : NCover := .three q43 q44 q45
theorem w42 : gSafe banned 38 38 q42 7 144=true := three w43 w44 w45
def q46 : NCover := TriplingClockThreeTree.p46
theorem w46 : gSafe banned 38 38 q46 55 144=true := by decide +kernel
def q47 : NCover := TriplingClockThreeTree.p47
theorem w47 : gSafe banned 38 38 q47 103 144=true := by decide +kernel
def q41 : NCover := .three q42 q46 q47
theorem w41 : gSafe banned 38 38 q41 7 48=true := three w42 w46 w47
def q48 : NCover := TriplingClockThreeTree.p48
theorem w48 : gSafe banned 38 38 q48 23 48=true := by decide +kernel
def q49 : NCover := patched TriplingClockThreeTree.p49 [202,279,280,283,286,287,288,290,291,292] 0x15c4ec257a9ff0af298f0afc2bd4257c4eea7fcabcc30c0f7500dcabea7f2fef03dd403
theorem w49 : gSafe banned 38 38 q49 39 48=true := by decide +kernel
def q40 : NCover := .three q41 q48 q49
theorem w40 : gSafe banned 38 38 q40 7 16=true := three w41 w48 w49
def q55 : NCover := patched TriplingClockThreeTree.p55 [57] 0x18b432d0f227
theorem w55 : gSafe banned 38 38 q55 15 2592=true := by decide +kernel

end CollatzConjecture.TriplingEighteenProfilesTree
