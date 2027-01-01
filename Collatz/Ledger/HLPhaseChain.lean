import Collatz.Ledger.HLPhaseClock

/-!
# A single sequence of pairs for all comparison horizons

At each step transport the incoming unit minimum directly on ones.
Otherwise start afresh with a unit minimum at the next phase and
construct an odd competitor at today's exact price.
-/

namespace CollatzConjecture.HLPhaseFlux

open Function Erdos1135.Tao HLPhaseBudget

variable {a i x y k t e : ℕ} {b : ℤ} {v : ℝ} {n d X Z : Seq}

theorem parent (o : Odd x) (z : Visit a (b+1) x v)
    (h : HasUnboundedOrbit a)
    (u : (e=1 ∧ x%3=2) ∨ (e=2 ∧ x%3=1)) (t : ℕ) (lo : e ≤ t) :
    ∃ y, Odd y ∧ Visit a b y (2^t*v/3) ∧ ∀ k, C y (k+1)=t+C x k := by
  let y := (2^e*x-1)/3
  have eq : 3*y+1=2^e*x := by
    unfold y
    rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num <;> omega
  have odd : Odd y := by
    rw [Nat.odd_iff]
    rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at eq <;> omega
  have v₀ := (Visit.affine h odd (by omega : 0 < e) eq
    (v:=2^e*v/3) (w:=v) (by ring)).mp z
  obtain ⟨g,hit⟩ := two_pow_mul_odd_cancel (syracuse_odd _) o
    ((two_pow_syracuseExponent_mul_syracuse y).trans eq)
  obtain ⟨w,q,p,r⟩ := raise h odd v₀ (t-e)
  rw [show (2:ℝ)^t*v/3=2^(t-e)*(2^e*v/3) by
    rw [←mul_div_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel lo]]
  refine ⟨w,q,p,fun k => ?_⟩
  rw [r,C,g,hit]
  omega

noncomputable def incoming (n d : Seq) : Seq
  | 0 => n 0
  | i+1 => if d i=1 then syracuse (incoming n d i) else n (i+1)

theorem arrives (r : Row a b n d) (i : ℕ) : At a b n i (incoming n d i) 0 := by
  induction i with
  | zero => exact r.arrival _
  | succ i ih =>
    rw [incoming]
    split
    · exact (ih.unit_step r (by assumption)).1
    exact r.arrival _

structure Chain (a : ℕ) (b : ℤ) (n d X Z : Seq) : Prop where
  unit : ∀ i, At a b n i (X i) 0
  other : ∀ i, Odd (Z i) ∧ Visit a (b+i) (Z i) (K (n i))
  flat : ∀ i, d i=1 → Z i=X i
  pass : ∀ i k, C (Z i) (k+1)=d i+C (X (i+1)) k

theorem exit_at (r : Row a b n d) (i : ℕ) :
    ∃ y, (Odd y ∧ Visit a (b+i) y (K (n i))) ∧ (d i=1 → y=incoming n d i) ∧
      ∀ k, C y (k+1)=d i+C (incoming n d (i+1)) k := by
  have w := arrives r i
  by_cases p : d i=1
  · have e : syracuseExponent (incoming n d i)=1 :=
      le_antisymm (by have := w.allow r; omega) (syracuseExponent_pos_of_odd w.1.odd)
    refine ⟨_,⟨w.1.odd,w.1.phase,by simpa using w.2⟩,fun _ => rfl,fun k => ?_⟩
    rw [C,e,incoming,ite_eq_left p,p]
  have q := r.point (i+1)
  have b₀ : Visit a ((b+i)+1) (n (i+1)) (K (n (i+1))) := by
    rw [add_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add]
    exact ⟨q.phase,rfl⟩
  have u : ∃ e ≤ d i, (e=1 ∧ n (i+1)%3=2) ∨ (e=2 ∧ n (i+1)%3=1) := by
    have := q.unit
    have := r.pos i
    by_cases c : n (i+1)%3=2
    · exact ⟨1,by omega,Or.inl ⟨rfl,c⟩⟩
    exact ⟨2,by omega,Or.inr ⟨rfl,by omega⟩⟩
  obtain ⟨e,s,t⟩ := u
  obtain ⟨y,o,v,f⟩ := parent q.odd b₀ r.escape t (d i) s
  rw [show (2:ℝ)^d i*K (n (i+1))/3=K (n i) by rw [r.step]; field_simp] at v
  refine ⟨y,⟨o,v⟩,fun u => (p u).elim,fun k => ?_⟩
  rw [incoming,ite_eq_right p]
  exact f _

theorem exists_chain (r : Row a b n d) : ∃ X Z, Chain a b n d X Z := by
  choose Z h u w using exit_at r
  exact ⟨incoming n d,Z,arrives r,h,u,w⟩

#print axioms parent
#print axioms arrives
#print axioms exit_at
#print axioms exists_chain

end CollatzConjecture.HLPhaseFlux
