import Collatz.Ledger.HLScopeClocks

/-!
# Connected extension graphs obstruct any reflected supply

At related positions of a common n-word, either the right extensions
agree, or the preceding symbol agrees. The clock can then be read with
one fewer future symbol. Connectivity is needed only on the recurrent
language, as quantified by the cutoffs N and M below.
-/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLScopeFactors
open HLScopeRange (Bounded)
open HLScopeThin (Supply)
open HLScopeTerminal (Above)

variable {e f x : Seq} {m k C n i j N : ℕ}

def Link (e : Seq) (n N i j : ℕ) :=
  (N ≤ i ∧ N ≤ j ∧ read e (n+1) i=read e (n+1) j) ∨
  ∃ a b, i=a+1 ∧ j=b+1 ∧ N ≤ a ∧ N ≤ b ∧ read e (n+1) a=read e (n+1) b

def Joined (e : Seq) (n : ℕ) :=
  ∀ N, ∃ M, ∀ i j, M ≤ i → M ≤ j → read e n i=read e n j →
    Relation.ReflTransGen (Link e n N) i j

def Connected (e : Seq) := ∃ n, ∀ t, n ≤ t → Joined e t

theorem step (e : Seq) (m k i : ℕ) :
    height e m k (i+1)=height e m k i+m-k*((e i:ℤ)-1) := by
  unfold height
  rw [date]
  push_cast
  ring

theorem along (h : ∀ i j, N ≤ i → N ≤ j → read e (n+1) i=read e (n+1) j →
        (C:ℤ) ∣ height e m k i-height e m k j)
    (p : Relation.ReflTransGen (Link e n N) i j) :
    (C:ℤ) ∣ height e m k i-height e m k j := by
  have one {a b} (w : Link e n N a b) :
      (C:ℤ) ∣ height e m k a-height e m k b := by
    rcases w with ⟨s,t,r⟩|⟨u,v,rfl,rfl,s,t,r⟩
    · exact h _ _ s t r
    have eq : e u=e v := get r 0 (by omega)
    rw [step,step,eq,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    exact h _ _ s t r
  induction p with
  | refl => simp
  | tail p v ih => simpa only [sub_add_sub_cancel] using dvd_add ih (one v)

theorem Local.reduce (p : Local e m k C (n+1)) (j : Joined e n) : Local e m k C n := by
  obtain ⟨N,h⟩ := p
  obtain ⟨M,w⟩ := j N
  exact ⟨M,fun _ _ a b r => along h (w _ _ a b r)⟩

theorem Local.grow (p : Local e m k C n) (h : n ≤ i) : Local e m k C i := by
  obtain ⟨N,g⟩ := p
  refine ⟨N,fun a b l r w => g _ _ l r ?_⟩
  exact agree (fun t v => get w t (v.trans_le h))

theorem localize (p : Clock e m k C) (h : ∀ t, n ≤ t → Joined e t) :
    Local e m k C n := by
  obtain ⟨_,t,v⟩ := p
  rcases le_total t n with l|l
  · exact v.grow l
  induction t,l using Nat.le_induction with
  | base => exact v
  | succ i r ih => exact ih (v.reduce (h i r))

theorem Large.disconnected (a : Large e) (h : Marks x e) (b : Bounded e) :
    ¬ Connected e := by
  rintro ⟨n,v⟩
  obtain ⟨B,c⟩ := a
  obtain ⟨m,k,C,p,_,_,l,t⟩ := c (count e n+1)
  exact l.not_ge (cap h b t.1 (localize t v) p).le

theorem disconnected (s : Supply e) (v : Above e f) (b : Bounded f) :
    ∀ n, ∃ t, n ≤ t ∧ ¬ Joined f t := by
  obtain ⟨y,h,_⟩ := v.2
  have g := (large s v b).disconnected h b
  unfold Connected at g
  push Not at g
  exact g

#print axioms along
#print axioms Local.reduce
#print axioms localize
#print axioms disconnected

end CollatzConjecture.HLScopeClock
