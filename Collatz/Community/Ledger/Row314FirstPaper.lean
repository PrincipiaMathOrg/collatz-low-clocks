import Collatz.Community.Ledger.Row314FirstSource
import Collatz.Community.Ledger.Row314SourcePrice
import Collatz.Community.Ledger.Row314Packed89
import Collatz.Community.Ledger.Row314ZeroCofinal

namespace CollatzConjecture.Row314FirstPaper
open Row314FirstSource (Listed Book Paid level rank Remaining)
open Row314SourcePrice (Ticket)
open Row314OnlyZero (buyer helper)
open OneFamilyRetainedSource (Keep live ForwardPaid)
open TriplingMersenneSupport (paperRequests S)
open TriplingOneFamilySparseRequests (source parent sparse_iff Q)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)

set_option maxHeartbeats 20000000
set_option maxRecDepth 90000

def Raw (n c : ℕ) : Prop := live n ∧ ∃ q∈paperRequests, ∃ j, source q j=n ∧ parent q j=c

variable {n c : ℕ} {P : ℕ → Prop}

theorem raw_of_contact (h : Row314SourceContact.Contact n c) : Raw n c :=
  ⟨h.1.2.2.1,h.2.2⟩

theorem sub (h : Ticket n c) : Raw n c := raw_of_contact h.1

theorem raw : Book Raw 196609 where
  positive := by decide
  bounds := by
    rintro m d ⟨_,q,hq,t,rfl,rfl⟩
    exact (OneFamilyPaperRequestBounds.paper_ray_bounds q hq).2 t
  request := by
    intro P inv m minimum
    obtain ⟨e,h,f⟩ := minimum.request inv
    exact ⟨e,raw_of_contact h,f⟩

theorem filtered : Book Ticket 196609 where
  positive := by decide
  bounds := fun _ _ h => raw.bounds (sub h)
  request := fun _ inv _ m => Row314SourcePrice.obligation inv m

theorem same_support : Listed Raw c ↔ S c := by
  constructor
  · rintro ⟨m,lv,q,hq,t,rfl,rfl⟩
    obtain ⟨ps,h⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
    exact sparse_iff.mpr ⟨q,hq,t,ps,rfl,(h t).2.1,lv⟩
  intro s
  obtain ⟨q,hq,t,_,eq,_,lv⟩ := sparse_iff.mp s
  exact ⟨_,lv,q,hq,t,rfl,eq⟩

theorem preserves (s : S c) (old : ForwardPaid c) : Paid Raw c :=
  raw.forward (same_support.mpr s) old

theorem level_at (t : ℕ) (s : Listed Raw (buyer t)) :
    level Raw (buyer t)=4*buyer t-1 := by
  obtain ⟨_,q,hq,u,eq,hit⟩ := Row314FirstSource.issued s
  exact eq.symm.trans (Row314OnlyZero.incoming q hq u t hit)

theorem paid (t : ℕ) (s : Listed Raw (buyer t)) : Paid Raw (buyer t) := by
  obtain ⟨p,row,lt,hp,unit,smaller⟩ := Row314OnlyZero.sizes t
  have h := level_at t s
  exact ⟨buyer t,helper t,p,.inr (.inl (by omega)),by omega,
    hp,.inr (.inl unit),by omega,fun _ inv => ⟨Iff.rfl,Row314OnlyZero.contact inv t⟩⟩

theorem pay (inv : Inv P) (t : ℕ) (low : Below (rank Raw 196609) P (buyer t)) :
    Q P (buyer t) := by
  by_cases s : Listed Raw (buyer t)
  · exact raw.pay inv low (paid t s)
  obtain ⟨pos,pr,_⟩ := Row314OnlyZero.sizes t
  exact raw.outside inv ⟨pos,by omega⟩ s low

theorem pay_filtered (inv : Inv P) (t : ℕ)
    (low : Below (rank Ticket 196609) P (buyer t)) : Q P (buyer t) := by
  by_cases s : Listed Ticket (buyer t)
  · obtain ⟨n,call⟩ := (show ∃ n, Ticket n (buyer t) from s)
    exact filtered.pay inv low ((paid t ⟨n,sub call⟩).transport (fun _ _ h => sub h) s)
  obtain ⟨pos,pr,_⟩ := Row314OnlyZero.sizes t
  exact filtered.outside inv ⟨pos,by omega⟩ s low

/-- The cost comparison uses the unbounded forward clocks of the
old rule as a control, and a live support member as a strict witness. -/
theorem strict :
    (∀ c, Listed Raw c → ¬Paid Raw c → S c ∧ ¬ForwardPaid c) ∧
    (∃ c, S c ∧ ¬ForwardPaid c ∧ Listed Raw c ∧ Paid Raw c) := by
  refine ⟨fun _ h no => ⟨same_support.mp h, fun f => no (raw.forward h f)⟩,?_⟩
  have live0 := Row314OnlyZero.first_live
  have s := same_support.mpr live0
  exact ⟨buyer 0,live0,Row314OnlyZero.first_unpaid,s,paid 0 s⟩

/-- Unbounded old support. No claim of unbounded ¬ForwardPaid. -/
theorem cofinal (M : ℕ) :
    ∃ c, M<c ∧ S c ∧ Paid Raw c ∧ (∀ (P : ℕ → Prop), Inv P → Below (rank Raw 196609) P c → Q P c) := by
  obtain ⟨t,lt,s⟩ := Row314ZeroCofinal.cofinal M
  have old : S (buyer t) := s
  refine ⟨buyer t,?_,old,paid t (same_support.mpr old),fun _ inv => pay inv t⟩
  unfold buyer Row314OnlyZero.A Row314OnlyZero.S
  omega

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Raw 196609 ReachesOne := raw.open_steps_iff

theorem filtered_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Ticket 196609 ReachesOne := filtered.open_steps_iff

#print axioms same_support
#print axioms preserves
#print axioms level_at
#print axioms pay
#print axioms pay_filtered
#print axioms strict
#print axioms cofinal
#print axioms open_steps_iff
#print axioms filtered_iff
end CollatzConjecture.Row314FirstPaper
