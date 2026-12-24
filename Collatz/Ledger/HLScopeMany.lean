import Collatz.Ledger.HLScopeLayers

/-! # Arbitrarily many internal tile patterns under a spacing bound -/

namespace CollatzConjecture.HLScopeTies

open HLPriority HLScopeFilter HLRestartPrice HLScopeTerminal
open HLScopeMirror (Model)
open HLScopeTile (caps transition)

variable {x e P X Q K : Seq} {m s r U C d j b : ℕ} {L : List Test}

/-- Relative to every eligible density bound b, each pulse spacing is
short (at most K(b)b) or long (at least d/K(b)). -/
def Separated (K P : Seq) (U d : ℕ) :=
  ∀ b, U ≤ b*d → Split P (K b) b d

theorem growth (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (le : U ≤ b*d) : Growth P b d := by
  refine ⟨c.src.inc.monotone,fun n => ?_⟩
  have l := c.src.inc.monotone (Nat.le_add_right (n+d) j)
  rw [Nat.add_assoc] at l
  have := c.cross.upper n
  have := (caps c hx u).2
  rw [Nat.mul_assoc]
  omega

theorem exclude (c : Model e P X Q m r U C d j)
    (h : ∀ {x b}, Marks x e → HasUnboundedOrbit (x 0) → U ≤ b*d → Split P (K b) b d) :
    Target K e := by
  refine ⟨_,_,_,_,_,c.row,?_⟩
  intro x b hx u le
  exact no_marks c.src (growth c hx u le) (c.pj.trans_le c.small) (h hx u le)
    (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega) (by omega) hx u

theorem target (c : Model e P X Q m r U C d j) (h : Separated K P U d) :
    Target K e :=
  exclude c (fun _ _ w => h _ w)

/-- The original two-spacing alphabet. -/
def Two (P : Seq) (s r : ℕ) := s < r ∧ ∀ n, P (n+1)=P n+s ∨ P (n+1)=P n+r

theorem minimum (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (t : Two P s r) : s*d ≤ U := by
  obtain ⟨i,_,q⟩ := transition c hx u
  have y := c.grid (Q (i+1+m))
  rw [c.cycle,q,Nat.mul_add] at y
  have v := c.grid (Q (i+1))
  have a (n : ℕ) : P (Q (i+1))+s*n ≤ P (Q (i+1)+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := t.2 (Q (i+1)+n)
      have := t.1
      rw [Nat.mul_succ,← Nat.add_assoc (Q (i+1)) n 1]
      omega
  have := c.size
  have := a d
  omega

theorem two (c : Model e P X Q m r U C d j) (t : Two P s r)
    (mono : Monotone K) (cap : d ≤ K s*r) : Target K e := by
  apply exclude c
  intro x b hx u l n
  have pd := c.pj.trans_le c.small
  have sb := Nat.le_of_mul_le_mul_right ((minimum c hx u t).trans l) pd
  have pos := Nat.pos_of_mul_pos_right (pd.trans_le cap)
  have k := mono sb
  rcases t.2 n with q|q
  · exact Or.inl (q.trans_le (Nat.add_le_add_left
      (sb.trans (Nat.le_mul_of_pos_left _ (pos.trans_le k))) _))
  right
  rw [q,Nat.mul_add]
  exact Nat.add_le_add_left (cap.trans (Nat.mul_le_mul_right r k)) _

def more (K : Seq) (L : List Test) := barrier (Target K) :: L

noncomputable def allTests (K : Seq) (L : List Test) := HLScopeTile.allTests (more K L)

theorem more_stable (K : Seq) (st : Stable L) : Stable (more K L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem all_stable (K : Seq) (st : Stable L) : Stable (allTests K L) :=
  HLScopeTile.all_stable (more_stable K st)

theorem mem (K : Seq) (L : List Test) : barrier (Target K) ∈ allTests K L := by
  simp [allTests,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeMirror.more,
    HLScopeWide.allTests,HLScopeWide.more,HLScopeHoles.suite,HLScopeHoles.extra,
    HLScopePhases.suite,HLScopePhases.extra,HLScopeBands.suite,HLScopeBands.extra,
    HLScopeMali.suite,HLScopeMali.extra,more]

structure Remaining (K : Seq) (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeTile.Remaining (more K L) x e
  terminal : ∀ i, ¬ Target K (fun n => e (i+n))
  separated : ∀ i P X Q m r U C d j, Separated K P U d →
    ¬ Model (fun n => e (i+n)) P X Q m r U C d j
  two : ∀ i P X Q m s r U C d j, Monotone K → Two P s r → d ≤ K s*r →
    ¬ Model (fun n => e (i+n)) P X Q m r U C d j

theorem reduce (K : Seq) (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K L x e := by
  obtain ⟨x,e,h⟩ := HLScopeTile.reduce (more_stable K st) hp hu
  have t : Compared (allTests K L) x e :=
    h.prior.prior.prior.prior.prior.prior.prior.prior.first.compared
  have no := no_tail t (all_stable K st) (mem K L)
  exact ⟨x,e,h,no,fun i _ _ _ _ _ _ _ _ _ b c => no i (target c b),
    fun i _ _ _ _ _ _ _ _ _ _ w v l c => no i (two c v w l)⟩

theorem noDivergentOrbit_iff (K : Seq) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeTile.noDivergentOrbit_iff (more_stable K st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce K st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms growth
#print axioms target
#print axioms minimum
#print axioms two
#print axioms all_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLScopeTies
