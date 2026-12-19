import Collatz.Community.Ledger.Row314RetainedPart0
import Collatz.Community.Ledger.Row314RetainedPart1
import Collatz.Community.Ledger.Row314Rebase
import Collatz.Community.Ledger.Row314SourcePrice
import Collatz.Community.Ledger.Row314PhysicalRank

namespace CollatzConjecture.Row314DualSource
open Row314PhysicalCore (Pays combine_bounds)
open Row314RetainedCore (Descent at_row)
open Row314RetainedPart0
open Row314RetainedPart1
open Row314Rebase (Row index NoEarlier)
open Row314SourceContact (Minimum Eligible)
open Row314SourcePrice (Ticket Tracked Cover Avoid)
open Row314CriticalTransfer (Inv)
open Row314PhysicalRank (Fast)
open OneFamilyRetainedSource (live iterate_unit)
open OneFamilyChainEndToEnd (label_iterate)
open TriplingOneFamilySparseRequests (RequestRay RayBounds source parent Q sparse sparse_of_request)
set_option maxHeartbeats 140000000
set_option maxRecDepth 100000

def requests : List RequestRay :=
  requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))

theorem count : requests.length=4712 := by decide +kernel

theorem bounds : RayBounds requests 4096 :=
  combine_bounds bounds3 (combine_bounds bounds7
    (combine_bounds bounds15 (combine_bounds bounds19 bounds27)))

variable {P : ℕ → Prop} {n c : ℕ}

theorem descend (inv : Inv P) (row : Row n) (pay : Pays P n requests) : Descent P n := by
  have q : Pays P n (requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))) := pay
  obtain ⟨p3,r⟩ := q.split
  obtain ⟨p7,s⟩ := r.split
  obtain ⟨p15,v⟩ := s.split
  obtain ⟨p19,p27⟩ := v.split
  rcases row with e|e|e|e|e
  · exact at_row inv valid3 e p3
  · exact at_row inv valid7 e p7
  · exact at_row inv valid15 e p15
  · exact at_row inv valid19 e p19
  exact at_row inv valid27 e p27


def Second (n c : ℕ) : Prop :=
  Eligible n ∧ Avoid n ∧ Row (index n) ∧ live (index n) ∧ ¬Fast c ∧
    ∃ r∈requests, ∃ t, source r t=index n ∧ parent r t=c

theorem info (a : Second n c) :
    0<c ∧ c%144=10 ∧ c<4096*index n ∧ c<4096*n ∧ sparse Nat.size requests c=true := by
  obtain ⟨h,_,_,alive,_,r,rm,t,eq,rfl⟩ := a
  obtain ⟨stride,test⟩ := bounds r rm
  obtain ⟨pos,row,lt⟩ := test t
  have le : index n ≤ n := by
    have four := h.2.1
    unfold index
    split_ifs <;> omega
  rw [eq] at lt
  exact ⟨pos,row,lt,by omega,sparse_of_request rm stride row (by rw [eq]; exact alive)⟩

theorem no_earlier (h : Minimum P n) : NoEarlier P n :=
  fun y yp lt k eq => h.differs (eq.trans (h.prior _ lt yp k))

theorem fast_paid (inv : Inv P) (h : Minimum P n) (pr : c%144=10)
    (small : c<4096*n) (f : Fast c) : Q P c := by
  obtain ⟨i,j,lp,lb,rp,rb⟩ := f
  have l := h.prior _ (by omega : shortcutStep^[i] c < n) lp
    (.inr (.inl (iterate_unit (by omega) i)))
  have r := h.prior _ (by omega : shortcutStep^[j] (9*c-1) < n) rp
    (.inr (.inl (iterate_unit (by omega) j)))
  exact ((label_iterate inv i c).trans l).trans
    ((label_iterate inv j (9*c-1)).trans r).symm

theorem second (inv : Inv P) (h : Minimum P n) (elig : Eligible n) :
    ∃ c, Second n c ∧ ¬Q P c := by
  have free := Row314SourcePrice.avoid inv h
  have four := elig.2.1
  have no := no_earlier h
  obtain ⟨row,alive⟩ := Row314Rebase.position inv four no
  obtain ⟨_,le,_,eq⟩ := Row314Rebase.entry inv four
  by_contra none
  have pay : Pays P (index n) requests := by
    intro r rm t e
    obtain ⟨_,test⟩ := bounds r rm
    obtain ⟨_,pr,cap⟩ := test t
    rw [e] at cap
    by_cases f : Fast (parent r t)
    · exact fast_paid inv h pr (by omega) f
    by_contra bad
    exact none ⟨_,⟨elig,free,row,alive,f,r,rm,t,e,rfl⟩,bad⟩
  obtain ⟨z,pos,lt,k,hit⟩ := descend inv row pay
  exact no z pos (lt.trans_le le) k (eq.trans hit)

theorem both (inv : Inv P) (h : Minimum P n) :
    ∃ d c, Ticket n d ∧ Second n c ∧ ¬Q P d ∧ ¬Q P c := by
  obtain ⟨d,t,bad⟩ := Row314SourcePrice.obligation inv h
  obtain ⟨e,s,diff⟩ := second inv h t.1.1
  exact ⟨d,e,t,s,bad,diff⟩

def Primary (d : ℕ) : Prop := ∃ n, Ticket n d ∧ ∃ c, Second n c
def Secondary (c : ℕ) : Prop := ∃ n, Second n c ∧ ∃ d, Ticket n d

theorem primary_sub {d} (m : Primary d) : Tracked d := by
  obtain ⟨n,t,_⟩ := m
  exact ⟨n,t⟩

theorem primary : Cover Primary 196609 where
  profile := fun _ m => Row314SourcePrice.tracked.profile (primary_sub m)
  hit := by
    intro P inv n m
    obtain ⟨d,c,t,s,bad,_⟩ := both inv m
    exact ⟨d,⟨n,t,c,s⟩,(Row314SourceContact.data t.1).2.2.1,bad⟩

theorem secondary : Cover Secondary 4096 where
  profile := by
    rintro c ⟨n,s,_⟩
    exact (info s).2.1
  hit := by
    intro P inv n m
    obtain ⟨d,c,t,s,_,bad⟩ := both inv m
    exact ⟨c,⟨n,s,d,t⟩,(info s).2.2.2.1,bad⟩

/-- A source can switch to the 4096 witnesses if all possible new
prices at that source have already been admitted by the old support. -/
def CanSwitch (n : ℕ) : Prop := ∀ c, Second n c → Tracked c

def Mixed (c : ℕ) : Prop :=
  ∃ n, (∃ e, Second n e) ∧ (∃ d, Ticket n d) ∧
    ((CanSwitch n ∧ Second n c) ∨ (¬CanSwitch n ∧ Ticket n c))

theorem sub (h : Mixed c) : Tracked c := by
  obtain ⟨n,_,_,choice⟩ := h
  rcases choice with ⟨ok,t⟩|⟨_,t⟩
  · exact ok c t
  exact ⟨n,t⟩

theorem mixed : Cover Mixed 196609 where
  profile := fun _ m => Row314SourcePrice.tracked.profile (sub m)
  hit := by
    intro P inv n m
    obtain ⟨d,c,t,s,bd,bc⟩ := both inv m
    by_cases yes : CanSwitch n
    · have lt := (info s).2.2.2.1
      exact ⟨c,⟨n,⟨c,s⟩,⟨d,t⟩,.inl ⟨yes,s⟩⟩,by omega,bc⟩
    exact ⟨d,⟨n,⟨c,s⟩,⟨d,t⟩,.inr ⟨yes,t⟩⟩,(Row314SourceContact.data t.1).2.2.1,bd⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314SourcePrice.Remaining Mixed 196609 ReachesOne := mixed.open_steps_iff

theorem open_steps_iff_4096 : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314SourcePrice.Remaining Secondary 4096 ReachesOne := secondary.open_steps_iff

#print axioms count
#print axioms descend
#print axioms second
#print axioms both
#print axioms primary_sub
#print axioms sub
#print axioms open_steps_iff
#print axioms open_steps_iff_4096
end CollatzConjecture.Row314DualSource
