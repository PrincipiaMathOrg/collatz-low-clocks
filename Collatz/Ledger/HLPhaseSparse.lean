import Collatz.Ledger.HLPhaseBudget

/-!
# Sparse nonunit transitions in the minimum score family
-/

namespace CollatzConjecture.HLPhaseBudget

open Finset Function Erdos1135.Tao

def Flat (d : Seq) (i t : ℕ) := ∀ j, i ≤ j → j < i+t → d j=1

def Sparse (d : Seq) := ∀ i, 1<d i → Flat d (i+1) 16

variable {a i j x y s k e t : ℕ} {b : ℤ} {n d : Seq}

theorem Row.cost_flat (r : Row a b n d) (h : Sparse d)
    (k : ℕ) (g : Flat d i t) :
    cost n i k ≤ 1+6*(2/3:ℝ)^t := by
  induction k generalizing i t with
  | zero =>
    simp only [cost,range_zero,sum_empty,mul_zero]
    positivity
  | succ k ih =>
    have eq := r.cost_step i k
    by_cases q : d i = 1
    · rw [q,pow_one] at eq
      cases t with
      | zero =>
        have prev := ih (i:=i+1) (t:=0) (by intro j l w; omega)
        rw [pow_zero] at prev ⊢
        linarith only [prev,eq]
      | succ t =>
        have prev := ih (i:=i+1) (t:=t) (by
          intro j l w
          apply g j <;> omega)
        rw [pow_succ]
        linarith only [prev,eq]
    have pos : 1<d i := by have := r.pos i; omega
    have z : t=0 := by
      by_contra ne
      exact q (g i le_rfl (by omega))
    have prev : cost n (i+1) k ≤ 17/16 :=
      (ih (h i pos)).trans (by norm_num)
    have m := mul_le_mul_of_nonneg_left prev (by positivity : (0:ℝ) ≤ 2^d i)
    have cap : (2:ℝ)^d i ≤ 16 := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (r.four i)
      norm_num at this
      exact this
    rw [z,pow_zero]
    linarith only [m,cap,eq]

theorem Row.after (r : Row a b n d) (h : Sparse d) (q : 1<d i) (k : ℕ) :
    cost n (i+1) k ≤ 17/16 :=
  (r.cost_flat h k (h i q)).trans (by norm_num)

theorem residue {m : ℕ} (ox : Odd x) (prev : x%3=2) (oy : Odd y) (uy : ¬3∣y)
    (gt : 1 < m) (cap : m ≤ leastOddUnitParentExponent y)
    (lo : 16*(2^m*y) ≤ 16*(3*x+1)+5*2^m)
    (hi : 16*(3*x+1) ≤ 16*(2^m*y)+17*2^m) :
    (m=2 ∧ 4*y=3*x+1) ∨ (m=4 ∧ 4*(4*y+3)=3*x+1) := by
  have mx := cap.trans (leastOddUnitParentExponent_bounds uy).2
  rw [Nat.odd_iff] at ox oy
  have residues : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by
    have : y%9<9 := Nat.mod_lt _ (by decide)
    interval_cases v : y%9 <;> omega
  unfold leastOddUnitParentExponent at cap
  interval_cases m <;> norm_num at lo hi ⊢ <;> split_ifs at cap <;> omega

theorem At.options (p : At a b n i x 0) (r : Row a b n d) (h : Sparse d)
    (prev : x%3=2) (q : 1<d i) :
    (d i=2 ∧ 4*n (i+1)=3*x+1) ∨
    (d i=4 ∧ 4*(4*n (i+1)+3)=3*x+1) := by
  have v := r.point (i+1)
  obtain ⟨lo,hi⟩ := r.defect p (r.after h q)
  apply residue p.1.odd prev v.odd v.unit q (r.cap i)
  · have w : 16*((2:ℝ)^d i*n (i+1)) ≤ 16*(3*(x:ℝ)+1)+5*2^d i := by
      linarith only [lo]
    exact_mod_cast w
  have w : 16*(3*(x:ℝ)+1) ≤ 16*((2:ℝ)^d i*n (i+1))+17*2^d i := by
    linarith only [hi]
  exact_mod_cast w

#print axioms Row.cost_flat
#print axioms Row.after
#print axioms residue
#print axioms At.options

theorem At.div (p : At a b n i x 0) (r : Row a b n d) (g : Flat d i t) :
    2^(t+1) ∣ x+1 := by
  induction t generalizing i x with
  | zero =>
    have o := Nat.odd_iff.mp p.1.odd
    rw [pow_one]
    omega
  | succ t ih =>
    obtain ⟨v,eq,_⟩ := p.unit_step r (g i le_rfl (by omega))
    have u := ih v (by intro j l w; apply g j <;> omega)
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [show 3*(x+1)=2*(syracuse x+1) by omega, pow_succ']
    exact Nat.mul_dvd_mul_left _ u

theorem Row.later (r : Row a b n d) (i : ℕ) : ∃ k, 1 < d (i+k) := by
  by_contra! h
  have g : Flat d i (n i) := by
    intro j lo _
    have hi := h (j-i)
    rw [show i+(j-i)=j by omega] at hi
    have := r.pos j
    omega
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega) ((r.arrival i).div r g)))
    (Nat.lt_two_pow_self (n:=n i+1))

/-- A visitor close to −5 has to pay for every repetition of 1,2. -/
theorem At.shadow (p : At a b n i x s) (r : Row a b n d)
    (g : Flat d i (2*k)) (w : 2^(3*k+1) ∣ x+5) : k ≤ s := by
  induction k generalizing i x s with
  | zero => omega
  | succ k ih =>
    obtain ⟨q,c⟩ := w
    rw [show 3*(k+1)+1=4+3*k by omega,pow_add, mul_assoc] at c
    let u := 2^(3*k)*q
    change x+5=16*u at c
    have f₁ := g i le_rfl (by omega)
    have f₂ := g (i+1) (by omega) (by omega)
    have p₁ : At a b n (i+1) (24*u-7) s := p.move r (e:=1)
      (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
    have o₂ : Odd (18*u-5) := by rw [Nat.odd_iff]; omega
    have c₂ : 2^2*(18*u-5)=3*(24*u-7)+1 := by norm_num; omega
    have e₂ := (two_pow_mul_odd_cancel (syracuse_odd _) o₂
      ((two_pow_syracuseExponent_mul_syracuse _).trans c₂.symm)).1
    have m := p₁.allow r
    have p₂ : At a b n (i+1+1) (18*u-5) (s-1) := p₁.move r (e:=2) o₂ c₂ (by omega)
    have v := ih p₂ (by intro j l w; apply g j <;> omega) (by
      refine ⟨9*q,?_⟩
      rw [show 18*u-5+5=18*u by omega, pow_succ]
      unfold u
      ring)
    omega

#print axioms At.div
#print axioms Row.later
#print axioms At.shadow

set_option maxHeartbeats 450000 in
theorem At.burst (p : At a b n i x 0) (r : Row a b n d) (h : Sparse d)
    (prev : x%3=2) (q : 1<d i) (z : At a b n i (4*x+3) 2) : False := by
  have g := h i q
  have dvd : 2^17 ∣ n (i+1)+1 := (r.arrival (i+1)).div r g
  have part : 2^16 ∣ n (i+1)+1 := (pow_dvd_pow 2 (by decide : 16 ≤ 17)).trans dvd
  clear dvd
  obtain ⟨w,eq,div⟩ : ∃ w : ℕ, 4*w=3*x+1 ∧ 2^16 ∣ w+1 := by
    rcases p.options r h prev q with ⟨_,eq⟩|⟨_,eq⟩
    · exact ⟨n (i+1),eq,part⟩
    refine ⟨4*n (i+1)+3,eq,?_⟩
    rw [show 4*n (i+1)+3+1 = 4*(n (i+1)+1) by ring]
    exact dvd_mul_of_dvd_right part _
  clear part
  have par : 2 ∣ w+1 := (pow_dvd_pow 2 (by decide : 1 ≤ 16) |>.trans div)
  have one := g (i+1) le_rfl (by omega)
  have two := g (i+2) (by omega) (by omega)
  have z₁ : At a b n (i+1) (8*w+3) (d i+1) := z.move r (e:=1)
    (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
  have z₂ : At a b n (i+2) (12*w+5) (d i+1) := z₁.move r (e:=1)
    (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
  have z₃ : At a b n (i+3) (9*w+4) (d i) := z₂.move r (e:=2)
    (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
  have c := z₃.shadow r (k:=5) (by intro j l u; apply g j <;> omega)
    (by
      rw [show 3 * 5 + 1 = 16 by decide, show 9*w+4+5 = 9*(w+1) by ring]
      exact dvd_mul_of_dvd_right div _)
  have := r.four i
  omega

theorem At.reject (p : At a b n i x 0) (r : Row a b n d) (h : Sparse d)
    (prev : x%3=2) (z : At a b n i (4*x+3) 2) (q : 1<d (i+k)) : False := by
  induction k generalizing i x with
  | zero => exact p.burst r h prev q z
  | succ k ih =>
    by_cases u : d i=1
    · obtain ⟨v,eq,w⟩ := p.unit_step r u
      have z' : At a b n (i+1) (4*syracuse x+3) 2 := z.move r (e:=1)
        (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
      exact ih v w z' (by rw [show i+1+k=i+(k+1) by omega]; exact q)
    exact p.burst r h prev (by have := r.pos i; omega) z

theorem At.tight (p : At a b n i x 0) (r : Row a b n d) (h : Sparse d)
    (prev : x%3=2) (q : 1<d i) : d i=2 ∧ 4*n (i+1)=3*x+1 := by
  rcases p.options r h prev q with win|⟨u,eq⟩
  · exact win
  exfalso
  have z : At a b n (i+1) (4*n (i+1)+3) 2 := p.move r (e:=2)
    (by rw [Nat.odd_iff]; omega) eq (by omega)
  have one := h i q (i+1) le_rfl (by omega)
  obtain ⟨v,l,w⟩ := (r.arrival _).unit_step r one
  have z' : At a b n (i+2) (4*syracuse (n (i+1))+3) 2 := z.move r (e:=1)
    (by rw [Nat.odd_iff]; omega) (by norm_num; omega) (by omega)
  obtain ⟨k,u⟩ := r.later (i+2)
  exact v.reject r h w z' u

#print axioms At.burst
#print axioms At.reject
#print axioms At.tight

def Ready (a : ℕ) (b : ℤ) (n d : Seq) (i x : ℕ) :=
  At a b n i x 0 ∧ (1 < d i → x%3=2)

theorem Ready.advance (p : Ready a b n d i x) (r : Row a b n d) (h : Sparse d) :
    Ready a b n d (i+1) (syracuse x) ∧ syracuseExponent x=d i ∧ d i ≤ 2 := by
  by_cases u : d i=1
  · obtain ⟨v,w,q⟩ := p.1.unit_step r u
    have up := p.1.allow r
    have lo := syracuseExponent_pos_of_odd p.1.1.odd
    exact ⟨⟨v,fun _ => q⟩,by omega,by omega⟩
  have gt : 1 < d i := by have := r.pos i; omega
  obtain ⟨v,eq⟩ := p.1.tight r h (p.2 gt) gt
  have eq' : 2^2*n (i+1)=3*x+1 := eq
  obtain ⟨e,q⟩ := two_pow_mul_odd_cancel (syracuse_odd x) (r.point (i+1)).odd
    ((two_pow_syracuseExponent_mul_syracuse x).trans eq'.symm)
  have one := h i gt (i+1) le_rfl (by omega)
  rw [q]
  exact ⟨⟨r.arrival _,by omega⟩,by omega,by omega⟩

/-- A single integral ray attains all minima from phase one onward. -/
theorem Row.trace (r : Row a b n d) (h : Sparse d) :
    ∃ x, ∀ k : ℕ, At a b n (1+k) (syracuse^[k] x) 0 ∧
      syracuseExponent (syracuse^[k] x) = d (1+k) ∧ d (1+k) ≤ 2 := by
  obtain ⟨x,p⟩ : ∃ x, Ready a b n d 1 x := by
    by_cases q : d 0=1
    · obtain ⟨v,_,u⟩ := (r.arrival _).unit_step r q
      exact ⟨_,v,fun _ => u⟩
    have one : d 1=1 := h 0 (by have := r.pos 0; omega) 1 le_rfl (by omega)
    exact ⟨_,r.arrival _,by omega⟩
  refine ⟨x,fun k => ?_⟩
  have rd : Ready a b n d (1+k) (syracuse^[k] x) := by
    induction k with
    | zero => exact p
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (ih.advance r h).1
  exact ⟨rd.1,(rd.advance r h).2⟩

/-- Every actual visitor entering at phase one eventually realizes this same ray. -/
theorem Row.agrees (r : Row a b n d) (h : Sparse d)
    (p : Point a (b+↑(1:ℕ)) y) :
    ∃ t : ℕ, ∀ k : ℕ, t ≤ k → At a b n (1+k) (syracuse^[k] y) 0 ∧
      syracuseExponent (syracuse^[k] y) = d (1+k) ∧ d (1+k) ≤ 2 := by
  obtain ⟨x,q⟩ := r.trace h
  have z : Point a (b+↑(1:ℕ)) x := (q 0).1.1
  obtain ⟨j,v⟩ := exists_syracuse_common_hit_of_same_oddOffset p.odd z.odd p.phase z.phase
  refine ⟨j,fun k m => ?_⟩
  have eq : syracuse^[k] y=syracuse^[k] x := by
    rw [← Nat.sub_add_cancel m,iterate_add_apply,iterate_add_apply,v]
  rw [eq]
  exact q k

#print axioms Ready.advance
#print axioms Row.trace
#print axioms Row.agrees

theorem Row.shift (r : Row a b n d) (t : ℕ) :
    Row a (b+t) (fun i => n (t+i)) (fun i => d (t+i)) := by
  refine ⟨r.escape,fun i => ?_,fun i y u => ?_,fun i => r.pos _,fun i => r.cap (t+i),
    fun i => r.step (t+i)⟩
  · simpa only [Nat.cast_add,←add_assoc] using r.point (t+i)
  exact r.least (t+i) y (by simpa only [Nat.cast_add,←add_assoc] using u)

/-- A nonbinary tail in the actual component forces arbitrarily late clusters
in the minimum phase exponents, independently of the choice of minima. -/
theorem Row.clusters (r : Row a 0 n d) (o : Odd a) (u : ¬3 ∣ a)
    (big : ∀ m, ∃ j, m ≤ j ∧ 2 < syracuseExponent (syracuse^[j] a)) (t : ℕ) :
    ∃ i j, t ≤ i ∧ i < j ∧ j ≤ i+16 ∧ 1 < d i ∧ 1 < d j := by
  by_contra no
  have h : Sparse (fun i => d (t+i)) := by
    intro i w j l hi
    dsimp
    have := r.pos (t+j)
    by_contra m
    exact no ⟨t+i,t+j,by omega,by omega,by omega,w,by omega⟩
  have p : Point a ((0:ℤ)+↑(0:ℕ)) a :=
    ⟨o,u,0,0,rfl,by simp⟩
  have q : Point a ((0:ℤ)+t+↑(1:ℕ)) (syracuse^[t+1] a) := by
    simpa only [Nat.zero_add,Nat.cast_add,←add_assoc] using p.iter (t+1)
  obtain ⟨m,eq⟩ := (r.shift t).agrees h q
  obtain ⟨j,lo,z⟩ := big (m+(t+1))
  obtain ⟨_,s,v⟩ := eq (j-(t+1)) (by omega)
  rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)] at s
  omega

#print axioms Row.shift
#print axioms Row.clusters

end CollatzConjecture.HLPhaseBudget
