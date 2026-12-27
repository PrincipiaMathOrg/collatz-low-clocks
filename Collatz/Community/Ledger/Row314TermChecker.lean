import Collatz.Community.Ledger.Row314FootData
set_option maxHeartbeats 40000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
namespace CollatzConjecture.Row314TermChecker
def FULL : Nat := (1 <<< 729) - 1
def ev : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  | 0, y, A, _, _ => (A <<< 7) ||| y
  | d + 1, y, A, p, r =>
    let A1 := if r &&& 1 == 1 then A + p else A
    if A1 &&& 1 == 1 then ev d (y + 1) ((3 * A1 + 1) / 2) (3 * p) (r >>> 1)
    else ev d y (A1 >>> 1) p (r >>> 1)
def evolveForm (form r d : Nat) : Nat := ev d (form &&& 127) (form >>> 7) (3 ^ (form &&& 127)) r
def classPat : Nat -> Nat
  | 0 => FULL
  | 1 => 0x49249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249
  | 2 => 0x1008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201
  | 3 => 0x40000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001
  | 4 => 0x1000000000000000000008000000000000000000040000000000000000000200000000000000000001000000000000000000008000000000000000000040000000000000000000200000000000000000001
  | 5 => 0x40000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000001
  | _ => 1
def pow3 : Nat -> Nat | 0 => 1 | 1 => 3 | 2 => 9 | 3 => 27 | 4 => 81 | 5 => 243 | _ => 729
def expandLoop (hMaskBlob : Nat) : Nat -> Nat -> Nat -> Nat -> Nat × Bool
  | 0, _, _, acc => (acc, true)
  | n + 1, off, j, acc =>
    let c := (hMaskBlob >>> (off + 5 + 13 * j)) &&& 8191
    let k := c >>> 10; let r := c &&& 1023
    if k > 6 || r >= pow3 k then (acc, false)
    else expandLoop hMaskBlob n off (j + 1) (acc ||| (classPat k <<< r))
def expandMask (hOff hMaskBlob i : Nat) : Nat × Bool :=
  let off := (hOff >>> (15 * i)) &&& 32767
  expandLoop hMaskBlob ((hMaskBlob >>> off) &&& 31) off 0 0
structure Blobs where
  hBlob : Nat
  hOff : Nat
  hMaskBlob : Nat
  eBlob : Nat
  nH : Nat
  nE : Nat
def checkTerm (b : Blobs) (d r nodeOr t : Nat) : Nat × Bool :=
  let hL := t &&& 511; let hR := (t >>> 9) &&& 511
  let e1 := (t >>> 18) &&& 1023; let orient := (t >>> 28) &&& 1
  if hL >= b.nH || hR >= b.nH || e1 > b.nE then (nodeOr, false)
  else
    let hvL := (b.hBlob >>> (103 * hL)) &&& 0x7fffffffffffffffffffffffff
    let hvR := (b.hBlob >>> (103 * hR)) &&& 0x7fffffffffffffffffffffffff
    if (hvL >>> 89) &&& 1 != 0 || (hvR >>> 89) &&& 1 != 1 then (nodeOr, false)
    else
      let eL := evolveForm (hvL &&& 0x1ffffffffffffffffffffff) r d
      let eR := evolveForm (hvR &&& 0x1ffffffffffffffffffffff) r d
      let mergeOk := if e1 == 0 then eL == eR else
        let evv := (b.eBlob >>> (194 * (e1 - 1))) &&& 0x3ffffffffffffffffffffffffffffffffffffffffffffffff
        let eu := evolveForm (evv &&& 0x1ffffffffffffffffffffff) r d
        let ev2 := evolveForm ((evv >>> 89) &&& 0x1ffffffffffffffffffffff) r d
        if orient == 0 then eL == eu && eR == ev2 else eL == ev2 && eR == eu
      if !mergeOk then (nodeOr, false)
      else let mL := expandMask b.hOff b.hMaskBlob hL; let mR := expandMask b.hOff b.hMaskBlob hR
        (nodeOr ||| (mL.1 &&& mR.1), mL.2 && mR.2)
def checkTerms (b : Blobs) : Nat -> Nat -> Nat -> Nat -> Nat -> Nat × Nat × Bool
  | 0, blob, _, _, nodeOr => (blob, nodeOr, true)
  | n + 1, blob, d, r, nodeOr =>
    let res := checkTerm b d r nodeOr (blob &&& 0x1fffffff)
    if res.2 then checkTerms b n (blob >>> 29) d r res.1 else (blob, res.1, false)
def popTo (d : Nat) : List (Nat × Nat × Nat × Bool) -> List (Nat × Nat × Nat × Bool)
  | [] => []
  | (d0, r0, o, f) :: rest => if d0 >= d then popTo d rest else (d0, r0, o, f) :: rest
/-- shardDepth/shardResidue: subtree root; kraftTarget = 2^(40-shardDepth) for d>=shardDepth frontier, ancestor terms replicated. -/
def checkNodes (b : Blobs) (shardDepth shardResidue kraftTarget : Nat) :
    Nat -> Nat -> List (Nat × Nat × Nat × Bool) -> Nat -> Nat -> Nat -> Bool
  | 0, blob, _, _, _, kraft => blob == 0 && kraft == kraftTarget
  | n + 1, blob, stack, prevD, prevR, kraft =>
    let hdr := blob &&& 4095; let d := hdr &&& 63
    let front := (hdr >>> 6) &&& 1; let tc := (hdr >>> 7) &&& 31
    let blob1 := blob >>> 12
    let r := if d == 0 then 0 else blob1 &&& ((1 <<< d) - 1)
    let blob2 := blob1 >>> d
    let inShard := if d >= shardDepth then r &&& ((1 <<< shardDepth) - 1) == shardResidue
      else r == shardResidue &&& (if d == 0 then 0 else (1 <<< d) - 1)
    let stack' := popTo d stack
    let parentOk : Bool × Nat := match stack' with
      | [] => (d == 0 && prevD == 999, 0)
      | (pd, pr, po, pf) :: _ => (pd + 1 == d && !pf
          && (if pd == 0 then true else r &&& ((1 <<< pd) - 1) == pr)
          && (if d == prevD + 1 then true else (r >>> (d - 1)) &&& 1 == 1 && (prevR >>> (d - 1)) &&& 1 == 0), po)
    if d > 40 || !inShard || !parentOk.1 then false
    else let res := checkTerms b tc blob2 d r parentOk.2
      if !res.2.2 then false
      else if front == 1 && !(res.2.1 == FULL && d >= shardDepth) then false
      else checkNodes b shardDepth shardResidue kraftTarget n res.1 ((d, r, res.2.1, front == 1) :: stack') d r
             (kraft + if front == 1 then 1 <<< (40 - d) else 0)
theorem classPat_zero : classPat 0 = FULL := rfl
theorem evolveForm_zero (form : Nat) : evolveForm form 0 0 = ((form >>> 7) <<< 7) ||| (form &&& 127) := rfl
#print axioms classPat_zero
end CollatzConjecture.Row314TermChecker
