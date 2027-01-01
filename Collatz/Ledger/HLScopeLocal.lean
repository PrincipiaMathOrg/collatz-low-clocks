import Collatz.Ledger.HLScopeDial

/-! # Computing an unbounded locally readable residue from reflected jumps -/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLScopeFactors
open HLScopeMirror (Model)
open HLScopeWide (extra Pulse)
open Finset

variable {x e P X Q : Seq} {m r U C d j n i k a b : ℕ}

def strip (X Q : Seq) (m a : ℕ) := ∑ t ∈ range m, X (Q (a+t))

theorem next_strip (c : Model e P X Q m r U C d j) (a : ℕ) :
    strip X Q m (a+1)=strip X Q m a+C := by
  have h := sum_range_succ (fun i => X (Q (a+i))) m
  rw [sum_range_succ',Nat.add_zero,c.cycle] at h
  have s : ∑ i ∈ range m, X (Q (a+(i+1)))=strip X Q m (a+1) := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [show a+(i+1)=a+1+i by omega]
  rw [s] at h
  unfold strip at *
  omega

theorem all_strip (c : Model e P X Q m r U C d j) (a : ℕ) :
    strip X Q m a=strip X Q m 0+C*a := by
  induction a with
  | zero => simp
  | succ a ih => rw [next_strip c,ih,Nat.mul_succ,Nat.add_assoc]

theorem cyclic (c : Model e P X Q m r U C d j)
    (h : ∀ t, t < m → extra X Q (a+t)=extra X Q (b+t)) :
    C*a+m*X (Q b)=C*b+m*X (Q a) := by
  have cross (t : ℕ) (p : t ≤ m) :
      X (Q (a+t))+X (Q b)=X (Q (b+t))+X (Q a) := by
    induction t with
    | zero => exact Nat.add_comm _ _
    | succ t ih =>
      have := ih (by omega)
      have := c.jump (a+t)
      have := c.jump (b+t)
      have y := h t p
      unfold extra at y
      rw [← Nat.add_assoc,← Nat.add_assoc b t 1]
      omega
  have w : ∑ i ∈ range m, (X (Q (a+i))+X (Q b)) =
      ∑ i ∈ range m, (X (Q (b+i))+X (Q a)) :=
    sum_congr rfl (fun i y => cross i (mem_range.mp y).le)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at w
  change strip X Q m a+m*X (Q b)=strip X Q m b+m*X (Q a) at w
  rw [all_strip c a,all_strip c b] at w
  omega

private theorem between (a : Pulse e P) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (l : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,l using Nat.le_induction with
  | base => rw [date,a.two,h]; omega
  | succ i p ih => rw [date,a.one n i p b,ih (by omega)]; omega

theorem pulse (a : Pulse e P) (n : ℕ) : date e (P n)=P n+n := by
  induction n with
  | zero => simp [a.zero,date]
  | succ n ih => exact between a ih _ (a.inc (Nat.lt_succ_self n)) le_rfl

theorem origin (c : Model e P X Q m r U C d j) : X (Q 0)=0 := by
  have z := c.grid 0
  rw [c.start]
  omega

theorem budget (c : Model e P X Q m r U C d j) : C ≤ m*r := by
  have step (i : ℕ) : X (Q i) ≤ i*r := by
    induction i with
    | zero => simp [origin c]
    | succ i ih =>
      obtain ⟨b,t,_⟩ := c.short i
      unfold extra at t
      rw [Nat.succ_mul]
      omega
  have z := c.cycle 0
  rw [Nat.zero_add,origin c] at z
  have := step m
  omega

theorem height_event (c : Model e P X Q m r U C d j) (a : ℕ) :
    height e m (m*r-C) (P (Q a))=(C:ℤ)*Q a-m*X (Q a) := by
  have g : (P (Q a):ℤ)+X (Q a)=(r:ℤ)*Q a := by exact_mod_cast c.grid (Q a)
  unfold height
  rw [pulse c.src,Int.natCast_sub (budget c)]
  push_cast
  linear_combination (m:ℤ)*g

theorem event_residue (c : Model e P X Q m r U C d j)
    (h : ∀ t, t < m → extra X Q (a+t)=extra X Q (b+t)) :
    (C:ℤ) ∣ height e m (m*r-C) (P (Q a))-height e m (m*r-C) (P (Q b)) := by
  have y : (C:ℤ)*a+m*X (Q b)=(C:ℤ)*b+m*X (Q a) := by exact_mod_cast cyclic c h
  rw [height_event c,height_event c]
  refine ⟨(Q a:ℤ)-Q b-a+b,?_⟩
  linear_combination y

theorem location (c : Model e P X Q m r U C d j) :
    Local e m (m*r-C) C (r*(d+j)*(m+1)+r) := by
  refine ⟨0,fun i k _ _ h => ?_⟩
  have zero : P (Q 0)=0 := by rw [c.start,c.src.zero]
  obtain ⟨a,v⟩ := next_exists (event_inc c) zero i
  obtain ⟨b,w⟩ := next_exists (event_inc c) zero k
  obtain ⟨l,s⟩ := track c h v w le_rfl
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show i ≤ P (Q a) from v.1)
  have g := waiting c v
  have p : t ≤ r*(d+j)*(m+1)+r :=
    (show t ≤ r*(d+j) by omega).trans ((Nat.le_mul_of_pos_right _
      (show 0 < m+1 by omega)).trans (Nat.le_add_right _ _))
  have z : date e (i+t)+date e k=date e (k+t)+date e i :=
    (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (axis_eq h t p)
  have eq' : P (Q b)=k+t := by omega
  rw [← eq,← eq'] at z
  have y : (date e (P (Q a)):ℤ)+date e k=date e (P (Q b))+(date e i:ℤ) :=
    by exact_mod_cast z
  have x : (P (Q a):ℤ)+k=P (Q b)+(i:ℤ) := by exact_mod_cast l
  have r0 : height e m (m*r-C) i-height e m (m*r-C) k =
      height e m (m*r-C) (P (Q a))-height e m (m*r-C) (P (Q b)) := by
    unfold height
    linear_combination ((m*r-C:ℕ):ℤ)*y - ((m:ℤ)+((m*r-C:ℕ):ℤ))*x
  rw [r0]
  exact event_residue c s

theorem high (c : Model e P X Q m r U C d j) (h : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : High e m (m*r-C) := by
  have q := (HLScopeTile.caps c h u).1
  have t (i) : i+m*i ≤ Q (m*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ]
      have := c.spans (m*i)
      have := c.pj
      omega
  intro a
  let i := a.toNat
  refine ⟨P (Q (m*i)),?_⟩
  have y : (i:ℤ)+m*i ≤ (Q (m*i):ℤ) := by exact_mod_cast t i
  have z : X (Q (m*i))=C*i := by
    simpa [origin c] using c.lap 0 i
  rw [height_event c,z]
  push_cast
  have p : a ≤ (C:ℤ)*i := by
    have q : i ≤ C*i := Nat.le_mul_of_pos_left _ c.pc
    omega
  linarith only [p,mul_le_mul_of_nonneg_left y (Int.natCast_nonneg C)]

theorem clock (c : Model e P X Q m r U C d j) (h : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : Clock e m (m*r-C) C :=
  ⟨high c h u,_,location c⟩

#print axioms cyclic
#print axioms height_event
#print axioms location
#print axioms high
#print axioms clock

end CollatzConjecture.HLScopeClock
