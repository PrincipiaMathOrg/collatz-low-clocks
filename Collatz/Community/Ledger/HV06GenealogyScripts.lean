import Collatz.Community.Ledger.HV06RetainedGenealogy
import Collatz.Community.Ledger.HV06WitnessFrames

/-! Literal ordinary-script adapters for the actual retained genealogy.
No probabilistic, Subspace, or capacity conclusion is assumed here. -/

namespace CollatzConjecture.HV06GenealogyScripts

open HV06RetainedGenealogy ForwardWordScripts HV06WitnessFrames FirstHitOddWords

set_option maxHeartbeats 2500000

private def appendScript {u v p q : List ℕ} (s : EditScript u v) (t : EditScript p q) :
    EditScript (u++p) (v++q) :=
  match s with
  | .done => t
  | .keep a s => .keep a (appendScript s t)
  | .substitute a b s => .substitute a b (appendScript s t)
  | .delete a s => .delete a (appendScript s t)
  | .insert b s => .insert b (appendScript s t)

private theorem appendScript_cost {u v p q : List ℕ} (s : EditScript u v) (t : EditScript p q) :
    (appendScript s t).cost = s.cost+t.cost := by
  induction s <;> simp_all [appendScript,EditScript.cost,Nat.add_comm,Nat.add_left_comm]

private def commonScript (w : List ℕ) : EditScript w w :=
  match w with
  | [] => .done
  | a::w => .keep a (commonScript w)

private theorem commonScript_cost (w : List ℕ) : (commonScript w).cost = 0 := by
  induction w <;> simp_all [commonScript,EditScript.cost]

private def paidScript : (u v : Option ℕ) → EditScript u.toList v.toList
  | none,none => .done
  | some a,none => .delete a .done
  | none,some b => .insert b .done
  | some a,some b => .substitute a b .done

private def cellScript (c : Cell) : EditScript c.leftWord c.rightWord :=
  appendScript (commonScript c.common) (paidScript c.leftPaid c.rightPaid)

private theorem cellScript_cost (c : Cell) : (cellScript c).cost = c.cost := by
  rcases c with ⟨w,l,r⟩
  change (appendScript (commonScript w) (paidScript l r)).cost = (Cell.mk w l r).cost
  rw [appendScript_cost,commonScript_cost,zero_add]
  cases l <;> cases r <;> rfl

private def cellsScript : (cs : List Cell) →
    EditScript (cs.flatMap Cell.leftWord) (cs.flatMap Cell.rightWord)
  | [] => .done
  | c::cs => appendScript (cellScript c) (cellsScript cs)

private theorem cellsScript_cost (cs : List Cell) : (cellsScript cs).cost = cellsCost cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [cellsScript,appendScript_cost,cellScript_cost,cellsCost,ih]

/-- The genealogy's literal certificates are genuine ordinary edit scripts,
with exactly their stated costs. No extra alignment-budget premise is needed. -/
def toEditScript {u v : List ℕ} (c : Splice u v) : EditScript u v := by
  simpa only [c.left_eq,c.right_eq] using cellsScript c.cells

theorem toEditScript_cost {u v : List ℕ} (c : Splice u v) :
    (toEditScript c).cost = c.cost := by
  rcases c with ⟨cs,hl,hr⟩
  subst u v
  exact cellsScript_cost cs

/-- Excluding the actual ordinary-script witnesses suffices for the exact
NoShortWitness premise of the uniform sparse-band theorem. -/
theorem noShortWitness_of_script_exclusion {K : ℕ} {H : ℝ} {u v : List ℕ}
    (h : ∀ (p p' A U V B t t' : List ℕ)
      (cp : EditScript p p') (cU : EditScript U V) (ct : EditScript t t'),
      cp.cost+cU.cost+ct.cost ≤ K →
      u=p++A++U++B++t → v=p'++A++V++B++t' →
      100*H ≤ (A.sum:ℝ) → 100*H ≤ (B.sum:ℝ) → (U.sum:ℝ) ≤ B.sum/10 →
      U.sum=V.sum ∧ U.length=V.length) : NoShortWitness K H u v := by
  intro p p' A U V B t t' cp cU ct hc hl hr hA hB hshort
  exact h p p' A U V B t t' (toEditScript cp) (toEditScript cU) (toEditScript ct)
    (by simpa only [toEditScript_cost] using hc) hl hr hA hB hshort

/-- Reuse the accepted exact ordinary-script compression. -/
def cellsOfFrame : Frame → List Cell
  | .terminal w => [⟨w,none,none⟩]
  | .next w l r t => ⟨w,l,r⟩::cellsOfFrame t

theorem frame_cells_left (f : Frame) : (cellsOfFrame f).flatMap Cell.leftWord = f.leftWord := by
  induction f <;> simp_all [cellsOfFrame,Cell.leftWord,Frame.leftWord,List.append_assoc]

theorem frame_cells_right (f : Frame) : (cellsOfFrame f).flatMap Cell.rightWord = f.rightWord := by
  induction f <;> simp_all [cellsOfFrame,Cell.rightWord,Frame.rightWord,List.append_assoc]

theorem frame_cells_length (f : Frame) : (cellsOfFrame f).length = f.edits+1 := by
  induction f <;> simp_all [cellsOfFrame,Frame.edits]

theorem frame_cells_cost (f : Frame) : cellsCost (cellsOfFrame f) ≤ f.edits := by
  induction f with
  | terminal w => simp [cellsOfFrame,cellsCost,Cell.cost,Frame.edits]
  | next w l r t ih =>
    have hc : (Cell.mk w l r).cost ≤ 1 := by unfold Cell.cost; split <;> omega
    simp only [cellsOfFrame,cellsCost,List.map_cons,List.sum_cons,Frame.edits] at *
    omega

theorem padded_cells {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty) =
      cs++List.replicate (d-cs.length) Cell.empty := by
  induction cs generalizing d with
  | nil => simp
  | cons c cs ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      rw [List.ofFn_succ]
      simp only [List.getD_cons_zero,Fin.val_zero,Fin.val_succ,List.getD_cons_succ]
      rw [ih (by simpa using hd)]
      simp

theorem padded_left {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    (List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty)).flatMap Cell.leftWord =
      cs.flatMap Cell.leftWord := by
  rw [padded_cells hd]
  simp [Cell.empty,Cell.leftWord]

theorem padded_right {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    (List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty)).flatMap Cell.rightWord =
      cs.flatMap Cell.rightWord := by
  rw [padded_cells hd]
  simp [Cell.empty,Cell.rightWord]

theorem padded_cost {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    cellsCost (List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty)) = cellsCost cs := by
  rw [padded_cells hd]
  simp [cellsCost,Cell.empty,Cell.cost]

/-- A fixed-width actual Band is constructed from ANY original ordinary
script within the sparse edit budget, retaining both complete words/tails. -/
def bandOfScript {w v : List ℕ} (s : EditScript w v) (Q x y : ℕ)
    (hQ : s.cost ≤ Q) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr)) : Band (Q+1) := by
  let cs := cellsOfFrame (Frame.ofScript s)
  have hc : cs.length ≤ Q+1 := by
    simpa only [cs,frame_cells_length,Frame.ofScript_edits] using (Nat.add_le_add_right hQ 1)
  refine {
    cells := fun i => cs.getD i.val Cell.empty
    sourceLeft := x
    sourceRight := y
    futureLeft := tl
    futureRight := tr
    leftHit := ?_
    rightHit := ?_
  }
  · simpa only [padded_left hc,cs,frame_cells_left,Frame.ofScript_left] using hl
  · simpa only [padded_right hc,cs,frame_cells_right,Frame.ofScript_right] using hr

theorem bandOfScript_left {w v : List ℕ} (s : EditScript w v) (Q x y : ℕ)
    (hQ : s.cost ≤ Q) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr)) :
    (bandOfScript s Q x y hQ tl tr hl hr).leftWord = w := by
  apply Eq.trans (padded_left (d:=Q+1) (by simp [frame_cells_length,hQ]))
  simp [frame_cells_left]

theorem bandOfScript_right {w v : List ℕ} (s : EditScript w v) (Q x y : ℕ)
    (hQ : s.cost ≤ Q) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr)) :
    (bandOfScript s Q x y hQ tl tr hl hr).rightWord = v := by
  apply Eq.trans (padded_right (d:=Q+1) (by simp [frame_cells_length,hQ]))
  simp [frame_cells_right]

theorem bandOfScript_cost {w v : List ℕ} (s : EditScript w v) (Q x y : ℕ)
    (hQ : s.cost ≤ Q) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr)) :
    (bandOfScript s Q x y hQ tl tr hl hr).cost ≤ s.cost := by
  change cellsCost (List.ofFn (fun i : Fin (Q+1) =>
    (cellsOfFrame (Frame.ofScript s)).getD i.val Cell.empty)) ≤ s.cost
  rw [padded_cost (by simp [frame_cells_length,hQ])]
  simpa only [Frame.ofScript_edits] using frame_cells_cost (Frame.ofScript s)

theorem frame_paid_left (f : Frame) (G : ℕ)
    (hg : ∀ a ∈ f.leftWord, a ≤ G) :
    ((cellsOfFrame f).map (fun c => c.leftPaid.toList.sum)).sum ≤ f.edits*G := by
  induction f with
  | terminal w => simp [cellsOfFrame,Frame.edits]
  | next w l r t ih =>
    have ht := ih (fun a ha => hg a (by simp [Frame.leftWord,ha]))
    have hp : l.toList.sum ≤ G := by
      cases l with
      | none => simp
      | some a => simpa using hg a (by simp [Frame.leftWord])
    simp only [cellsOfFrame,List.map_cons,List.sum_cons,Frame.edits,Nat.add_mul,Nat.one_mul]
    omega

theorem frame_paid_right (f : Frame) (G : ℕ)
    (hg : ∀ a ∈ f.rightWord, a ≤ G) :
    ((cellsOfFrame f).map (fun c => c.rightPaid.toList.sum)).sum ≤ f.edits*G := by
  induction f with
  | terminal w => simp [cellsOfFrame,Frame.edits]
  | next w l r t ih =>
    have ht := ih (fun a ha => hg a (by simp [Frame.rightWord,ha]))
    have hp : r.toList.sum ≤ G := by
      cases r with
      | none => simp
      | some a => simpa using hg a (by simp [Frame.rightWord])
    simp only [cellsOfFrame,List.map_cons,List.sum_cons,Frame.edits,Nat.add_mul,Nat.one_mul]
    omega

theorem padded_paid_left {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    (∑ i : Fin d, (cs.getD i.val Cell.empty).leftPaid.toList.sum) =
      (cs.map (fun c => c.leftPaid.toList.sum)).sum := by
  have h : ((List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty)).map
      (fun c => c.leftPaid.toList.sum)).sum =
      (cs.map (fun c => c.leftPaid.toList.sum)).sum := by
    rw [padded_cells hd]
    simp [Cell.empty]
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using h

theorem padded_paid_right {cs : List Cell} {d : ℕ} (hd : cs.length ≤ d) :
    (∑ i : Fin d, (cs.getD i.val Cell.empty).rightPaid.toList.sum) =
      (cs.map (fun c => c.rightPaid.toList.sum)).sum := by
  have h : ((List.ofFn (fun i : Fin d => cs.getD i.val Cell.empty)).map
      (fun c => c.rightPaid.toList.sum)).sum =
      (cs.map (fun c => c.rightPaid.toList.sum)).sum := by
    rw [padded_cells hd]
    simp [Cell.empty]
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using h

/-- The normalized paid-clock error is derived from actual paid gaps and
the original edit budget; padding adds no symbols, time, or cost. -/
theorem bandOfScript_paid {w v : List ℕ} (s : EditScript w v) (Q x y G : ℕ)
    (hQ : s.cost ≤ Q) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr))
    (hg : ∀ a ∈ w++v, a ≤ G) :
    (bandOfScript s Q x y hQ tl tr hl hr).paid ≤ 2*Q*G := by
  let f := Frame.ofScript s
  have hc : (cellsOfFrame f).length ≤ Q+1 := by
    simp only [f,frame_cells_length,Frame.ofScript_edits]
    omega
  have hL : ((cellsOfFrame f).map (fun c => c.leftPaid.toList.sum)).sum ≤ Q*G :=
    (frame_paid_left f G (fun a ha => hg a (List.mem_append_left _
      (by simpa only [f,Frame.ofScript_left] using ha)))).trans
      (Nat.mul_le_mul_right G (by simpa only [f,Frame.ofScript_edits] using hQ))
  have hR : ((cellsOfFrame f).map (fun c => c.rightPaid.toList.sum)).sum ≤ Q*G :=
    (frame_paid_right f G (fun a ha => hg a (List.mem_append_right _
      (by simpa only [f,Frame.ofScript_right] using ha)))).trans
      (Nat.mul_le_mul_right G (by simpa only [f,Frame.ofScript_edits] using hQ))
  change (∑ i : Fin (Q+1), ((cellsOfFrame f).getD i.val Cell.empty).leftPaid.toList.sum)+
    (∑ i : Fin (Q+1), ((cellsOfFrame f).getD i.val Cell.empty).rightPaid.toList.sum) ≤ 2*Q*G
  rw [padded_paid_left hc,padded_paid_right hc]
  nlinarith

def OrdinaryNoShortWitness (K : ℕ) (H : ℝ) (u v : List ℕ) : Prop :=
  ∀ (p p' A U V B t t' : List ℕ)
    (cp : EditScript p p') (cU : EditScript U V) (ct : EditScript t t'),
    cp.cost+cU.cost+ct.cost ≤ K →
    u=p++A++U++B++t → v=p'++A++V++B++t' →
    100*H ≤ (A.sum:ℝ) → 100*H ≤ (B.sum:ℝ) → (U.sum:ℝ) ≤ B.sum/10 →
    U.sum=V.sum ∧ U.length=V.length

theorem noShortWitness_mono {k K : ℕ} {H : ℝ} {u v : List ℕ}
    (h : NoShortWitness K H u v) (hk : k ≤ K) : NoShortWitness k H u v := by
  intro p p' A U V B t t' cp cU ct hc hl hr hA hB hshort
  exact h p p' A U V B t t' cp cU ct (hc.trans hk) hl hr hA hB hshort

/-- Uniform exclusion directly for canonical ordinary scripts. All cells,
retained genealogies and paid-clock errors are constructed from that script.
The only excluded event is the ordinary five-piece unequal witness. -/
theorem uniform_ordinary_script_exclusion (hST : HV06Subspace.RationalSubspaceInput) (Q : ℕ) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧
      ∀ (w v : List ℕ) (s : EditScript w v) (x y G : ℕ) (tl tr : List ℕ)
        (b e H : ℝ),
      s.cost ≤ Q → FirstHitWord 13 x (w++tl) → FirstHitWord 53 y (v++tr) →
      0 < b → B ≤ b → 0 ≤ e → 0 ≤ H →
      (22/10:ℝ)*b ≤ w.sum → (w.sum:ℝ) ≤ (27/10:ℝ)*b →
      (x:ℝ) ≤ Real.exp (b*Real.log 2+e) → (y:ℝ) ≤ Real.exp (b*Real.log 2+e) →
      e ≤ η*b → H ≤ η*b → 2*(Q:ℝ)*G ≤ η*b →
      (∀ a ∈ w++v, a ≤ G) → OrdinaryNoShortWitness s.cost H w v → False := by
  obtain ⟨B,η,hB,hη,hex⟩ := uniform_sparse_band_exclusion hST (Q+1)
  refine ⟨B,η,hB,hη,?_⟩
  intro w v s x y G tl tr b e H hQ hl hr hb hBb he0 hH0 htime0 htime1 hx hy he hH hp hg hn
  let D := bandOfScript s Q x y hQ tl tr hl hr
  have hleft : D.leftWord = w := bandOfScript_left s Q x y hQ tl tr hl hr
  have hright : D.rightWord = v := bandOfScript_right s Q x y hQ tl tr hl hr
  have hcost : D.cost ≤ s.cost := bandOfScript_cost s Q x y hQ tl tr hl hr
  have hno : NoShortWitness D.cost H D.leftWord D.rightWord := by
    rw [hleft,hright]
    exact noShortWitness_mono (noShortWitness_of_script_exclusion hn) hcost
  let Z : SparseBand (Q+1) := {
    band := D
    scale := b
    error := e
    threshold := H
    scale_pos := hb
    error_nonneg := he0
    threshold_nonneg := hH0
    duration_lower := by simpa only [hleft] using htime0
    duration_upper := by simpa only [hleft] using htime1
    source_left := hx
    source_right := hy
    noWitness := hno
  }
  apply hex Z hBb he hH
  have hp' : (D.paid:ℝ) ≤ 2*(Q:ℝ)*G := by
    exact_mod_cast bandOfScript_paid s Q x y G hQ tl tr hl hr hg
  exact hp'.trans hp

/-- A genuine full-word certificate with an unmatched right tail. -/
def certifiedScript : EditScript [3,3,2,11,2] [2,4,2,2,11] :=
  .substitute 3 2 (.substitute 3 4 (.keep 2 (.delete 11 (.keep 2 (.insert 11 .done)))))

def certifiedBand : Band 7 :=
  bandOfScript certifiedScript 6 110029 457393 (by decide) [] []
    (by simpa [HV06ActualPackets.certifiedPrefix] using HV06ActualPackets.certifiedPrefix.leftHit)
    (by simpa [HV06ActualPackets.certifiedPrefix] using HV06ActualPackets.certifiedPrefix.rightHit)

theorem certified_unmatched_tail_padding :
    certifiedBand.leftWord = [3,3,2,11,2] ∧
    certifiedBand.rightWord = [2,4,2,2,11] ∧
    certifiedBand.cost = 4 ∧ certifiedBand.paid = 34 ∧
    certifiedBand.cells ⟨5,by decide⟩ = Cell.empty ∧
    certifiedBand.cells ⟨6,by decide⟩ = Cell.empty := by decide

end CollatzConjecture.HV06GenealogyScripts
