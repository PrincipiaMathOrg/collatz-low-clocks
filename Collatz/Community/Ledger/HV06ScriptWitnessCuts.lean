import Collatz.Community.Ledger.HV06GlobalWitness
import Collatz.Community.Ledger.HV06ScriptColumns

/-! Exact extraction of the three literal scripts required by the global
witness count, at arbitrary unpaid blocks of an original full script. -/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.HV06ScriptWitnessCuts

open ForwardWordScripts HV06ScriptColumns HV06WitnessFrames HV06GlobalWitness

structure Piece where
  left : List ℕ
  right : List ℕ
  script : EditScript left right

/-- Splitting at a literal column retains BOTH complete word remainders
and partitions the original paid cost exactly. -/
theorem split_script {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    ∃ p q : Piece, w=p.left++q.left ∧ v=p.right++q.right ∧
      columns p.script=(columns s).take n ∧ columns q.script=(columns s).drop n ∧
      p.script.cost+q.script.cost=s.cost := by
  induction s generalizing n with
  | done => exact ⟨⟨[],[],.done⟩,⟨[],[],.done⟩,rfl,rfl,by simp [columns],by simp [columns],rfl⟩
  | keep a s ih =>
    cases n with
    | zero => exact ⟨⟨[],[],.done⟩,⟨_,_,.keep a s⟩,rfl,rfl,rfl,rfl,by simp [EditScript.cost]⟩
    | succ n =>
      obtain ⟨p,q,hl,hr,hp,hq,hc⟩ := ih n
      refine ⟨⟨a::p.left,a::p.right,.keep a p.script⟩,q,
        congrArg (List.cons a) hl,congrArg (List.cons a) hr,?_,?_,hc⟩
      · simpa only [columns,List.take_succ_cons] using
          congrArg (List.cons (⟨some a,some a,false⟩:Column)) hp
      · simpa only [columns,List.drop_succ_cons] using hq
  | substitute a b s ih =>
    cases n with
    | zero => exact ⟨⟨[],[],.done⟩,⟨_,_,.substitute a b s⟩,rfl,rfl,rfl,rfl,by simp [EditScript.cost]⟩
    | succ n =>
      obtain ⟨p,q,hl,hr,hp,hq,hc⟩ := ih n
      refine ⟨⟨a::p.left,b::p.right,.substitute a b p.script⟩,q,
        congrArg (List.cons a) hl,congrArg (List.cons b) hr,?_,?_,?_⟩
      · simpa only [columns,List.take_succ_cons] using
          congrArg (List.cons (⟨some a,some b,true⟩:Column)) hp
      · simpa only [columns,List.drop_succ_cons] using hq
      · change p.script.cost+1+q.script.cost=s.cost+1
        omega
  | delete a s ih =>
    cases n with
    | zero => exact ⟨⟨[],[],.done⟩,⟨_,_,.delete a s⟩,rfl,rfl,rfl,rfl,by simp [EditScript.cost]⟩
    | succ n =>
      obtain ⟨p,q,hl,hr,hp,hq,hc⟩ := ih n
      refine ⟨⟨a::p.left,p.right,.delete a p.script⟩,q,
        congrArg (List.cons a) hl,hr,?_,?_,?_⟩
      · simpa only [columns,List.take_succ_cons] using
          congrArg (List.cons (⟨some a,none,true⟩:Column)) hp
      · simpa only [columns,List.drop_succ_cons] using hq
      · change p.script.cost+1+q.script.cost=s.cost+1
        omega
  | insert b s ih =>
    cases n with
    | zero => exact ⟨⟨[],[],.done⟩,⟨_,_,.insert b s⟩,rfl,rfl,rfl,rfl,by simp [EditScript.cost]⟩
    | succ n =>
      obtain ⟨p,q,hl,hr,hp,hq,hc⟩ := ih n
      refine ⟨⟨p.left,b::p.right,.insert b p.script⟩,q,
        hl,congrArg (List.cons b) hr,?_,?_,?_⟩
      · simpa only [columns,List.take_succ_cons] using
          congrArg (List.cons (⟨none,some b,true⟩:Column)) hp
      · simpa only [columns,List.drop_succ_cons] using hq
      · change p.script.cost+1+q.script.cost=s.cost+1
        omega

theorem unpaid_script {w v : List ℕ} (s : EditScript w v)
    (h : ∀ c∈columns s,c.paid=false) : w=v ∧ s.cost=0 := by
  induction s with
  | done => exact ⟨rfl,rfl⟩
  | keep a s ih =>
    obtain ⟨he,hc⟩ := ih (fun c hc => h c (by simp [columns,hc]))
    exact ⟨congrArg (List.cons a) he,hc⟩
  | substitute a b s =>
    have hh := h ⟨some a,some b,true⟩ (by simp [columns])
    contradiction
  | delete a s =>
    have hh := h ⟨some a,none,true⟩ (by simp [columns])
    contradiction
  | insert b s =>
    have hh := h ⟨none,some b,true⟩ (by simp [columns])
    contradiction

theorem split_columns {w v : List ℕ} (s : EditScript w v) (a b : List Column)
    (he : columns s=a++b) :
    ∃ p q : Piece, w=p.left++q.left ∧ v=p.right++q.right ∧
      columns p.script=a ∧ columns q.script=b ∧ p.script.cost+q.script.cost=s.cost := by
  obtain ⟨p,q,hl,hr,hp,hq,hc⟩ := split_script s a.length
  exact ⟨p,q,hl,hr,by simpa only [he,List.take_left] using hp,
    by simpa only [he,List.drop_left] using hq,hc⟩

structure MarkedSplit {w v : List ℕ} (s : EditScript w v) where
  initial : Piece
  first : Piece
  middle : Piece
  second : Piece
  suffix : Piece
  first_common : first.left=first.right
  second_common : second.left=second.right
  left_eq : w=initial.left++first.left++middle.left++second.left++suffix.left
  right_eq : v=initial.right++first.left++middle.right++second.left++suffix.right
  cost_eq : initial.script.cost+middle.script.cost+suffix.script.cost=s.cost

/-- Any two unpaid column blocks, even strict subblocks of a maximal run,
give the literal witness decomposition with exact original paid cost. -/
theorem marked_split {w v : List ℕ} (s : EditScript w v)
    (cp ca cu cb cq : List Column) (he : columns s=cp++ca++cu++cb++cq)
    (hA : ∀ c∈ca,c.paid=false) (hB : ∀ c∈cb,c.paid=false) :
    ∃ d : MarkedSplit s, columns d.initial.script=cp ∧ columns d.first.script=ca ∧
      columns d.middle.script=cu ∧ columns d.second.script=cb ∧ columns d.suffix.script=cq := by
  obtain ⟨p,t0,hL0,hR0,hCp,hCt0,hc0⟩ := split_columns s cp (ca++(cu++(cb++cq)))
    (by simpa only [List.append_assoc] using he)
  obtain ⟨a,t1,hLa,hRa,hCa,hCt1,hca⟩ := split_columns t0.script ca (cu++(cb++cq)) hCt0
  obtain ⟨u,t2,hLu,hRu,hCu,hCt2,hcu⟩ := split_columns t1.script cu (cb++cq) hCt1
  obtain ⟨b,q,hLb,hRb,hCb,hCq,hcb⟩ := split_columns t2.script cb cq hCt2
  obtain ⟨ha,ha0⟩ := unpaid_script a.script (by
    intro c hc
    exact hA c (by simpa only [hCa] using hc))
  obtain ⟨hb,hb0⟩ := unpaid_script b.script (by
    intro c hc
    exact hB c (by simpa only [hCb] using hc))
  have hleft := hL0
  rw [hLa,hLu,hLb] at hleft
  have hright := hR0
  rw [hRa,hRu,hRb,← ha,← hb] at hright
  let d : MarkedSplit s :=
    ⟨p,a,u,b,q,ha,hb,by simpa only [List.append_assoc] using hleft,
      by simpa only [List.append_assoc] using hright,by omega⟩
  exact ⟨d,hCp,hCa,hCu,hCb,hCq⟩

/-- Converting the actual marked script to the raw word data of the global
mass theorem uses only the original paths and concrete good-cut budgets. -/
def MarkedSplit.toRawWitness {w w' : List ℕ} {s : EditScript w w'} (d : MarkedSplit s)
    (K T G : ℕ) (R : ℝ) (N : ℕ) (Slo : ℝ) (v o : ℕ×ℕ)
    (hK : s.cost≤K) (hw : w.sum≤T) (hw' : w'.sum≤T)
    (hg : ∀ a∈w++w',0<a ∧ a≤G) (hbud : RunBudgets R w)
    (hl : AffineWord w v.1 o.1) (hr : AffineWord w' v.2 o.2) (ho : Odd o.1)
    (hne : (d.middle.left.sum,d.middle.left.length)≠(d.middle.right.sum,d.middle.right.length))
    (hfloor : Slo≤(N:ℝ)*AdaptiveRestart.scale w.sum w.length) :
    RawWitness K T G R N Slo v o where
  p := d.initial.left
  p' := d.initial.right
  A := d.first.left
  U := d.middle.left
  V := d.middle.right
  B := d.second.left
  q := d.suffix.left
  q' := d.suffix.right
  prefix_script := d.initial.script
  bridge_script := d.middle.script
  suffix_script := d.suffix.script
  edit_budget := by rw [d.cost_eq]; exact hK
  left_clock := by simpa only [← d.left_eq] using hw
  right_clock := by simpa only [← d.right_eq] using hw'
  gaps := by simpa only [← d.left_eq,← d.right_eq] using hg
  run_budgets := by simpa only [← d.left_eq] using hbud
  left_path := by simpa only [← d.left_eq] using hl
  right_path := by simpa only [← d.right_eq] using hr
  terminal_odd := ho
  unequal := hne
  slope_floor := by simpa only [← d.left_eq] using hfloor

end CollatzConjecture.HV06ScriptWitnessCuts
