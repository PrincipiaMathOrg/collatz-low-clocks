import Mathlib
import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
The full request-table check uses the compressed data and decoder from
TriplingMersenneSupport. An offline generator supplies candidate row
witnesses and offsets. Ordinary Lean proofs verify every witness against
the original data and prove the full table reduction.
-/
namespace CollatzConjecture.FailedCofactorTableScan

open TriplingOneFamilySparseRequests (RequestRay parent)
open TriplingMersenneSupport (initialRequests paperRequests chunks)
open private readRows unpack symbol digit from Collatz.Community.Ledger.TriplingMersenneSupport

private def rowZero : RequestRay := ⟨615,576,154,144⟩
private def rowOne : RequestRay := ⟨12799,6912,136522,73728⟩

private def rayTest (r : RequestRay) : Bool :=
  let short := Nat.gcd 9216 r.parentStride
  if r.parentBase % short ≠ 47019283786 % short then true
  else
    let g := Nat.gcd 61917364224 r.parentStride
    if r.parentBase % g ≠ 47019283786 % g then true
    else decide (r = rowZero ∨ r = rowOne)

def checkChunk (i : ℕ) : Bool :=
  match chunks[i]? with
  | none => false
  | some c => (readRows c.1 c.2.1 (unpack c.2.2)).all rayTest

private def decodeStep (previous bits : ℕ) : RequestRay × ℕ :=
  let (delta, b₁) := symbol TriplingMersenneSupport.sourceDeltas 0 bits
  let (s, b₂) := symbol TriplingMersenneSupport.sourceStrides 0 b₁
  let (offset, b₃) := symbol TriplingMersenneSupport.parentResiduals 0 b₂
  let (d, b₄) := symbol TriplingMersenneSupport.indexStrides 0 b₃
  let n := ((previous : Int) + delta).toNat
  let k := (((d.toNat * n / s.toNat : ℕ) : Int) + offset).toNat
  (⟨n, s.toNat, 10 + 144*k, 144*d.toNat⟩, b₄)

private theorem readRows_succ_eq (n prev bits : ℕ) :
    readRows (n+1) prev bits =
      let rb := decodeStep prev bits
      rb.1 :: readRows n rb.1.sourceBase rb.2 := by
  rw [readRows]
  rfl


/-- Check payload bits one character at a time, without evaluating the
nested packed multiplication over the whole string. -/
def payloadOK (bits offset : Nat) : List Char → Bool
  | [] => (bits >>> offset) == 0
  | c::cs => ((bits >>> offset) % 64 == digit c) && payloadOK bits (offset+6) cs

private theorem payload_correct (bits : Nat) (chars : List Char) (off : Nat)
    (h : payloadOK bits off chars=true) :
    chars.foldr (fun c n => digit c+64*n) 0 = bits >>> off := by
  induction chars generalizing off with
  | nil =>
    exact (beq_iff_eq.mp h).symm
  | cons c cs ih =>
    simp only [payloadOK,Bool.and_eq_true,beq_iff_eq] at h
    change digit c+64*(cs.foldr (fun c n => digit c+64*n) 0) = bits >>> off
    rw [ih _ h.2,Nat.shiftRight_add,←h.1,Nat.shiftRight_eq_div_pow (bits >>> off) 6]
    exact Nat.mod_add_div _ _

/-- The offline witness records the next source and bit offset. The
checker computes the request and verifies both values on the actual
input bits before checking the excluded parent congruence. -/
def rowsOK (bits prev off : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (newPrev,newOff)::rest =>
    let rb := decodeStep prev (bits >>> off)
    (rb.1.sourceBase == newPrev) &&
      ((rb.2 == (bits >>> newOff)) && (rayTest rb.1 && rowsOK bits newPrev newOff rest))

private theorem rows_correct (bits : Nat) (witness : List (Nat × Nat)) (prev off : Nat)
    (h : rowsOK bits prev off witness=true) :
    (readRows witness.length prev (bits >>> off)).all rayTest = true := by
  induction witness generalizing prev off with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨newPrev,newOff⟩ := pair
    let rb := decodeStep prev (bits >>> off)
    change ((rb.1.sourceBase == newPrev) &&
      ((rb.2 == (bits >>> newOff)) && (rayTest rb.1 && rowsOK bits newPrev newOff rest)))=true at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hprev,hbits,hrow,hrest⟩ := h
    rw [List.length_cons,readRows_succ_eq]
    change (rb.1 :: readRows rest.length rb.1.sourceBase rb.2).all rayTest = true
    rw [hprev,hbits]
    simp only [List.all_cons,hrow,ih _ _ hrest,Bool.and_self]

/-- Certify one actual native chunk through two finite Boolean checks. -/
theorem chunkAccepted {i prev bits : Nat} {raw : String} {rows : List (Nat × Nat)}
    (entry : chunks[i]?=some (rows.length,prev,raw))
    (payload : payloadOK bits 0 raw.toList=true)
    (scan : rowsOK bits prev 0 rows=true) : checkChunk i=true := by
  have packed : unpack raw=bits := by
    simpa only [unpack,Nat.shiftRight_zero] using payload_correct bits raw.toList 0 payload
  have scans : (readRows rows.length prev bits).all rayTest=true := by
    simpa only [Nat.shiftRight_zero] using rows_correct bits rows prev 0 scan
  simp only [checkChunk,entry,packed,scans]
set_option maxRecDepth 12000 in
private theorem checked_chunks (indexed : ∀ i, i < 295 → checkChunk i=true) :
    chunks.all (fun r => (readRows r.1 r.2.1 (unpack r.2.2)).all rayTest) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨ib,_⟩ := List.getElem?_eq_some_iff.mp hi
  have total : chunks.length=295 := by decide
  have chk := indexed i (by rwa [←total])
  simpa only [checkChunk,hi] using chk

set_option maxRecDepth 12000 in
/-- Only the two literal requests can meet the target parent chart. -/
theorem target_rays_of_indexed
    (indexed : ∀ i, i < 295 → checkChunk i=true) {r : RequestRay} (mem : r ∈ paperRequests) {k t : ℕ}
    (eq : parent r k = 47019283786+61917364224*t) :
    r = ⟨615,576,154,144⟩ ∨ r = ⟨12799,6912,136522,73728⟩ := by
  have ok : rayTest r=true := by
    change r ∈ initialRequests ++ chunks.flatMap (fun c =>
      readRows c.1 c.2.1 (unpack c.2.2)) at mem
    rcases List.mem_append.mp mem with h|h
    · exact List.all_eq_true.mp (by decide : initialRequests.all rayTest=true) r h
    · obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp h
      exact List.all_eq_true.mp (List.all_eq_true.mp (checked_chunks indexed) c hc) r hr
  let g := Nat.gcd 61917364224 r.parentStride
  let short := Nat.gcd 9216 r.parentStride
  have ld : g ∣ r.parentStride := Nat.gcd_dvd_right _ _
  have rd : g ∣ (61917364224:ℕ) := Nat.gcd_dvd_left _ _
  have lz : r.parentStride*k ≡ 0 [MOD g] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ld _)
  have rz : 61917364224*t ≡ 0 [MOD g] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left rd _)
  have lhs : parent r k ≡ r.parentBase [MOD g] := by
    simpa only [parent,Nat.add_zero] using lz.add_left r.parentBase
  have rhs : 47019283786+61917364224*t ≡ 47019283786 [MOD g] := by
    simpa only [Nat.add_zero] using rz.add_left 47019283786
  rw [eq] at lhs
  have hit : r.parentBase ≡ 47019283786 [MOD g] := lhs.symm.trans rhs
  have hshort : short ∣ g := Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (by decide : (9216:ℕ) ∣ 61917364224))
    (Nat.gcd_dvd_right ..)
  have longHit : r.parentBase%g=47019283786%g := hit
  have shortHit : r.parentBase%short=47019283786%short := hit.of_dvd hshort
  change (if r.parentBase%short≠47019283786%short then true
    else if r.parentBase%g≠47019283786%g then true else decide (r=rowZero ∨ r=rowOne))=true at ok
  rw [ite_eq_right (fun h => h shortHit),ite_eq_right (fun h => h longHit)] at ok
  change r = rowZero ∨ r = rowOne
  exact of_decide_eq_true ok


end CollatzConjecture.FailedCofactorTableScan
