import Collatz.Ledger.HLScopeMirrorState

/-! # A fixed word of short spacings and a variable long run -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLPriority
open HLScopeWide (Pulse)

variable {x e P R A : Seq} {r p q j : ℕ}

/-- R marks the block boundaries, A gives the partial lengths in the short word. -/
structure Cluster (e P R A : Seq) (r p q j : ℕ) : Prop where
  src : Pulse e P
  pp : 0 < p
  pj : 0 < j
  small : j ≤ q
  start : R 0=0
  step : ∀ i, R (i+1)=R i+(p+q) ∨ R (i+1)=R i+(p+q+j)
  short : ∀ i k, k ≤ p → P (R i+k)=P (R i)+A k
  tight : ∀ k, k < p → A (k+1) < A k+r
  long : ∀ i k, R i+p+k ≤ R (i+1) → P (R i+p+k)=P (R i+p)+r*k

def stage (R : Seq) (p : ℕ) (n : ℕ) := R (n/p)+n%p
def lost (P : Seq) (r n : ℕ) := r*n-P n

theorem stage_eq (R : Seq) {k : ℕ} (h : k < p) (i : ℕ) : stage R p (p*i+k)=R i+k := by
  unfold stage
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.add_comm (p*i) k,
    Nat.add_mul_div_left _ _ (by omega : 0<p),Nat.div_eq_of_lt h,zero_add]

private theorem cells (b : 0 < p) (n : ℕ) : ∃ i k, k < p ∧ n=p*i+k :=
  ⟨n/p,n%p,Nat.mod_lt _ b,(Nat.div_add_mod n p).symm⟩

theorem Cluster.inc (c : Cluster e P R A r p q j) : StrictMono R := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.pp
  have := c.step i
  omega

theorem Cluster.empty (c : Cluster e P R A r p q j) : A 0=0 := by
  have h := c.short 0 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h
  omega

theorem Cluster.pr (c : Cluster e P R A r p q j) : 0 < r := by
  have := c.tight 0 c.pp
  have := c.empty
  omega

theorem Cluster.cap (c : Cluster e P R A r p q j) : A p ≤ r*p := by
  have b (k) (h : k ≤ p) : A k ≤ r*k := by
    induction k with
    | zero => simp [c.empty]
    | succ k ih =>
      have := c.tight k h
      have := ih (by omega)
      rw [Nat.mul_succ]
      omega
  exact b p le_rfl

theorem Cluster.cell (c : Cluster e P R A r p q j) (n : ℕ) :
    P (n+1) ≤ P n+r := by
  obtain ⟨i,a,b⟩ := cover c.inc c.start n
  rcases lt_or_ge n (R i+p) with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_assoc,c.short _ (k+1) (by omega),c.short _ k (by omega)]
    have := c.tight k (by omega)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,c.long _ (k+1) (by omega),c.long _ k b.le,Nat.mul_succ]
  omega

theorem Cluster.grid (c : Cluster e P R A r p q j) (n : ℕ) :
    P n+lost P r n=r*n := by
  have b : P n ≤ r*n := by
    induction n with
    | zero => simp [c.src.zero]
    | succ n ih =>
      have := c.cell n
      rw [Nat.mul_succ]
      omega
  exact Nat.add_sub_of_le b

theorem Cluster.mono (c : Cluster e P R A r p q j) : Monotone (lost P r) := by
  apply monotone_nat_of_le_succ
  intro n
  have := c.grid n
  have h := c.grid (n+1)
  rw [Nat.mul_succ] at h
  have := c.cell n
  omega

theorem Cluster.flat (c : Cluster e P R A r p q j) {i n : ℕ}
    (l : R i+p ≤ n) (v : n ≤ R (i+1)) : lost P r n=lost P r (R i+p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have g := c.grid (R i+p+k)
  rw [Nat.mul_add,c.long i _ v] at g
  have := c.grid (R i+p)
  omega

theorem Cluster.exit (c : Cluster e P R A r p q j) (i : ℕ) :
    lost P r (R (i+1))=lost P r (R i+p) := by
  have := c.step i
  exact c.flat (by omega) le_rfl

theorem Cluster.cycle (c : Cluster e P R A r p q j) (n : ℕ) :
    lost P r (stage R p (n+p))=lost P r (stage R p n)+(r*p-A p) := by
  obtain ⟨i,k,h,rfl⟩ := cells c.pp n
  rw [show p*i+k+p=p*(i+1)+k by ring,stage_eq R h,stage_eq R h]
  have g (i t : ℕ) (v : t ≤ p) :
      lost P r (R i+t)+A t=lost P r (R i)+r*t := by
    have w := c.grid (R i+t)
    rw [Nat.mul_add,c.short _ _ v] at w
    have := c.grid (R i)
    omega
  have := g i k h.le
  have := g (i+1) k h.le
  have := g i p le_rfl
  have := c.exit i
  have := c.cap
  omega

theorem Cluster.phase (c : Cluster e P R A r p q j) (n : ℕ) :
    stage R p n < stage R p (n+1) ∧
    ∀ t, stage R p n < t → t ≤ stage R p (n+1) →
      lost P r t=lost P r (stage R p (n+1)) := by
  obtain ⟨i,k,h,rfl⟩ := cells c.pp n
  rw [stage_eq R h,Nat.add_assoc]
  rcases lt_or_eq_of_le (show k+1 ≤ p by omega) with v|v
  · rw [stage_eq R v]
    exact ⟨by omega,fun t a b => congrArg (lost P r) (by omega)⟩
  rw [v,show p*i+p=p*(i+1)+0 by ring,stage_eq R c.pp,Nat.add_zero]
  have := c.step i
  refine ⟨by omega,fun t a b => ?_⟩
  exact (c.flat (i:=i) (by omega) b).trans (c.exit i).symm

theorem Cluster.jump (c : Cluster e P R A r p q j) (n : ℕ) :
    lost P r (stage R p n) < lost P r (stage R p (n+1)) := by
  rw [← (c.phase n).2 _ (Nat.lt_succ_self _) (c.phase n).1]
  obtain ⟨i,k,h,rfl⟩ := cells c.pp n
  rw [stage_eq R h]
  have b := c.grid (R i+k+1)
  rw [Nat.mul_succ,Nat.add_assoc (R i),c.short _ _ h] at b
  have a := c.grid (R i+k)
  rw [c.short _ _ h.le] at a
  have := c.tight k h
  rw [← Nat.add_assoc (R i) k 1] at b
  simp only [Nat.succ_eq_add_one] at b ⊢
  omega

theorem Cluster.down (c : Cluster e P R A r p q j) (n : ℕ) :
    stage R p (n+p)=stage R p n+(p+q+j) →
    stage R p (n+1+p)=stage R p (n+1)+(p+q) →
    stage R p (n+p)+j < stage R p (n+1+p) := by
  obtain ⟨i,k,h,rfl⟩ := cells c.pp n
  have t (i k : ℕ) (v : k < p) : stage R p (p*i+k+p)=R (i+1)+k := by
    rw [show p*i+k+p=p*(i+1)+k by ring,stage_eq R v]
  rw [t _ _ h,stage_eq R h,Nat.add_assoc (p*i) k 1]
  rcases lt_or_eq_of_le (show k+1 ≤ p by omega) with v|v
  · rw [t _ _ v,stage_eq R v]
    have := c.pj
    omega
  rw [v,show p*i+p=p*(i+1)+0 by ring,t _ _ c.pp]
  have := c.step (i+1)
  have := c.small
  omega

theorem Cluster.model (c : Cluster e P R A r p q j) :
    Model e P (lost P r) (stage R p) p r (A p+r*q) (r*p-A p) (p+q) j := by
  have pq := c.pj.trans_le c.small
  refine ⟨c.pp,c.pr,Nat.add_pos_right _ (Nat.mul_pos c.pr pq),c.pj,
    c.small.trans (by omega),?_,c.src,c.grid,c.mono,?_,
    strictMono_nat_of_lt_succ (fun n => (c.phase n).1),
    fun n => (c.phase n).2,c.jump,c.cycle,?_,c.down⟩
  · have := c.cap
    rw [Nat.mul_add]
    omega
  · simp [stage,c.start]
  intro n
  obtain ⟨i,k,h,rfl⟩ := cells c.pp n
  rw [show p*i+k+p=p*(i+1)+k by ring,stage_eq R h,stage_eq R h]
  have := c.step i
  omega

#print axioms Cluster.phase
#print axioms Cluster.down
#print axioms Cluster.model

end CollatzConjecture.HLScopeMirror
