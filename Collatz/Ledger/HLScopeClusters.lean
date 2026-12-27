import Collatz.Ledger.HLScopeClusterDeep

/-! # Reflected models and both run lengths at the common minimum -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLPriority HLRestartPrice HLScopeTerminal
open HLScopeWide (Pulse)

variable {x e P R A : Seq} {s r p q j : ℕ} {L : List Test}

/-- Hart's second cluster language. -/
structure TwoRun (e P R : Seq) (s r p q j : ℕ) : Prop where
  src : Pulse e P
  lt : s<r
  pp : 0<p
  pj : 0<j
  small : j≤q
  start : R 0=0
  step : ∀ i, R (i+1)=R i+(p+q) ∨ R (i+1)=R i+(p+q+j)
  short : ∀ i n, R i≤n → n<R i+p → P (n+1)=P n+s
  long : ∀ i n, R i+p≤n → n<R (i+1) → P (n+1)=P n+r

theorem TwoRun.cluster (c : TwoRun e P R s r p q j) :
    Cluster e P R (fun t => s*t) r p q j := by
  refine ⟨c.src,c.pp,c.pj,c.small,c.start,c.step,?_,?_,?_⟩
  · intro i k h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc (R i) k 1,c.short i _ (by omega) (by omega),ih (by omega),
        Nat.mul_succ,Nat.add_assoc]
  · intro k _
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left c.lt _
  intro i k h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc (R i+p) k 1,c.long i _ (by omega) (by omega),ih (by omega),
      Nat.mul_succ,Nat.add_assoc]

theorem TwoRun.target (c : TwoRun e P R s r p q j) : Target e := by
  apply c.cluster.target
  intro t _ _
  have h := Nat.mul_le_mul_right t (Nat.mul_le_mul_right q c.lt.le)
  nlinarith only [h,Nat.zero_le (s*p*t),Nat.zero_le (r*q*t)]

def more (L : List Test) := barrier Target :: L

noncomputable def allTests (L : List Test) := HLScopeWide.allTests (more L)

theorem more_stable (st : Stable L) : Stable (more L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem all_stable (st : Stable L) : Stable (allTests L) :=
  HLScopeWide.all_stable (more_stable st)

theorem mem (L : List Test) : barrier Target ∈ allTests L := by
  simp [allTests,HLScopeWide.allTests,HLScopeWide.more,HLScopeHoles.suite,HLScopeHoles.extra,
    HLScopePhases.suite,HLScopePhases.extra,HLScopeBands.suite,HLScopeBands.extra,
    HLScopeMali.suite,HLScopeMali.extra,more]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeWide.Remaining (more L) x e
  reflected : ∀ i, ¬ Target (fun n => e (i+n))
  compact : ∀ i P X Q m r U C d j, r*d ≤ 2*U →
    ¬ Model (fun n => e (i+n)) P X Q m r U C d j
  cluster : ∀ i P R A r p q j, Protected A r p q →
    ¬ Cluster (fun n => e (i+n)) P R A r p q j
  twoRun : ∀ i P R s r p q j, ¬ TwoRun (fun n => e (i+n)) P R s r p q j

theorem reduce (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeWide.reduce (more_stable st) hp hu
  have t : Compared (allTests L) x e := h.prior.prior.prior.prior.prior.prior.first.compared
  have no := no_tail t (all_stable st) (mem L)
  exact ⟨x,e,h,no,fun i _ _ _ _ _ _ _ _ _ b c => no i (c.compact b),
    fun i _ _ _ _ _ _ _ b c => no i (c.target b),
    fun i _ _ _ _ _ _ _ c => no i c.target⟩

theorem noDivergentOrbit_iff (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeWide.noDivergentOrbit_iff (more_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms TwoRun.cluster
#print axioms TwoRun.target
#print axioms all_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLScopeMirror
