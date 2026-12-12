import Collatz.Community.Ledger.OneFamilySparseIndexedCore
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.OneFamilyReduction

/-! Thirteen small pieces of the paper residue tree (subtree addresses
49064, 49005, 81780, 89994, 32638, 33903, 48947, 48966, 65350, 65409, 81741, 32501, 73509), one namespace `CollatzConjecture.OneFamilyPaperPiece<A>` each, with the
same template and exports as the single-piece files OneFamilyPaperPiece<A>:
`ents` (literal table of canonical paper requests used; empty for the twelve
gate-free pieces), `ents_ok` / `tab_paper` (each entry is a canonical
`TriplingMersenneSupport.paperRequests` ray, by the canonical decoder),
`walk_piece` (kernel replay of the landed `OneFamilySparseIndexedTree.leaf`
on the subtree), `atRow`, and `row` = `PaperRow P r h` of
OneFamilyPaperSourceAdapter written out. Piece 73509 has one comparison. -/

namespace CollatzConjecture.OneFamilyPaperPiece49064
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*49064) 0 4
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 0 4 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(0+4*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(0+4*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece49064

namespace CollatzConjecture.OneFamilyPaperPiece49005
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*49005) 2 12
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 2 12 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(2+12*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(2+12*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece49005

namespace CollatzConjecture.OneFamilyPaperPiece81780
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*81780) 5 12
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 5 12 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(5+12*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(5+12*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece81780

namespace CollatzConjecture.OneFamilyPaperPiece89994
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*89994) 3 48
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 3 48 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(3+48*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(3+48*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece89994

namespace CollatzConjecture.OneFamilyPaperPiece32638
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*32638) 78 96
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 78 96 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(78+96*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(78+96*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece32638

namespace CollatzConjecture.OneFamilyPaperPiece33903
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*33903) 18 24
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 18 24 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(18+24*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(18+24*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece33903

namespace CollatzConjecture.OneFamilyPaperPiece48947
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*48947) 70 72
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 70 72 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(70+72*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(70+72*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece48947

namespace CollatzConjecture.OneFamilyPaperPiece48966
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*48966) 10 24
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 10 24 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(10+24*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(10+24*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece48966

namespace CollatzConjecture.OneFamilyPaperPiece65350
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*65350) 25 72
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 25 72 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(25+72*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(25+72*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece65350

namespace CollatzConjecture.OneFamilyPaperPiece65409
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*65409) 13 24
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 13 24 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(13+24*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(13+24*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece65409

namespace CollatzConjecture.OneFamilyPaperPiece81741
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*81741) 21 24
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 21 24 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(21+24*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(21+24*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece81741

namespace CollatzConjecture.OneFamilyPaperPiece32501
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  []

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*32501) 30 192
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 30 192 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(30+192*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(30+192*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece32501

namespace CollatzConjecture.OneFamilyPaperPiece73509
open OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

def ents : List (List (ℕ × CReq)) :=
  [[(0,⟨615,576,154,144⟩)]]

def tab (i : ℕ) : Option CReq :=
  match ents[i / 64]? with
  | none => none
  | some b =>
    match b[i % 64]? with
    | none => none
    | some e => some e.2

def entOK (e : ℕ × CReq) : Bool :=
  if e.1 < 2 then
    decide ((TriplingMersenneSupport.initialRequests.map toReq)[e.1]? = some e.2)
  else
    match TriplingMersenneSupport.chunks[(e.1 - 2) / 64]? with
    | none => false
    | some c => decide (((readRows c.1 c.2.1 (unpack c.2.2)).map toReq)[(e.1 - 2) % 64]? = some e.2)

theorem ents_ok : ents.all (fun b => b.all entOK) = true := by decide +kernel

theorem entOK_sound (e : ℕ × CReq) (ok : entOK e = true) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = e.2 := by
  unfold entOK at ok
  split at ok
  · have h := of_decide_eq_true ok
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨r, ?_, eq⟩
    change r ∈ TriplingMersenneSupport.initialRequests ++
      TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
    exact List.mem_append_left _ mem
  · split at ok
    · exact absurd ok (by decide)
    · rename_i c hc
      have h := of_decide_eq_true ok
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨r, ?_, eq⟩
      change r ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩)

theorem tab_paper (i : ℕ) (q : CReq) (h : tab i = some q) :
    ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q := by
  unfold tab at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · exact absurd h (by simp)
    · rename_i e he
      have hq : e.2 = q := Option.some.inj h
      subst hq
      have bmem : b ∈ ents := List.mem_of_getElem? hb
      have emem : e ∈ b := List.mem_of_getElem? he
      have hb' : b.all entOK = true := List.all_eq_true.mp ents_ok b bmem
      exact entOK_sound e (List.all_eq_true.mp hb' e emem)

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar tab
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*73509) 9 144
    0x0 = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    OneFamilySparseIndexedTree.AtRow P tab 9 144 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(9+144*j)+3 →
      TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    OneFamilyReduction.Smaller P (4*(9+144*j)+3) :=
  atRow L j (fun i q hq t hs => by
    obtain ⟨r, mem, rfl⟩ := tab_paper i q hq
    exact hyp r mem t hs)

#print axioms row

end CollatzConjecture.OneFamilyPaperPiece73509
