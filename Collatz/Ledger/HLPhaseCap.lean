import Collatz.Ledger.HLPhaseBudget

/-!
# Odd visitors giving better predecessors in a minimum phase row

Hart's observation at residue seven uses 4y+1. At residue five we
can use 2y+1 because the first actual gap larger than one has to be
exactly two for every minimum in the residue 2 modulo 3.
-/

namespace CollatzConjecture.HLPhaseBudget

open Function Erdos1135.Tao

/-- No unit restriction at auxiliary visits. -/
def Visit (a : ℕ) (b : ℤ) (x : ℕ) (v : ℝ) := ShortcutOddOffset a x b ∧ K x = v

variable {a i x y t e : ℕ} {b : ℤ} {v w : ℝ} {n d : Seq}

theorem Visit.affine (h : HasUnboundedOrbit a) (o : Odd x) (e₀ : 0 < e)
    (eq : 3*x+1 = 2^e*y) (q : 2^e*w = 3*v) :
    Visit a (b+1) y w ↔ Visit a b x v := by
  obtain ⟨hit,c⟩ := shortcut_odd_return_of_affine o e₀ eq
  have pa := shortcutOddOffset_iff_of_iterate (a:=a) (n:=x) (b:=b) e
  rw [hit,c,Nat.cast_one] at pa
  unfold Visit
  rw [pa]
  refine and_congr_right fun p => ?_
  have r := shortcutLimitScore_iterate_eq_gain_mul o.pos (p.hasUnboundedOrbit h) e
  rw [hit,c,pow_one] at r
  change K y = (3/(2:ℝ)^e)*K x at r
  rw [r]
  constructor
  · intro u
    field_simp at u
    linarith only [q,u]
  intro u
  rw [u]
  field_simp
  linarith only [q]

/-- Affine sibling with a two-step longer clock. -/
theorem Visit.quad (h : HasUnboundedOrbit a) (o : Odd x) :
    Visit a b (4*x+1) (4*v) ↔ Visit a b x v := by
  have t := Visit.affine (b:=b) (v:=v) (w:=3*v/2) (y:=(3*x+1)/2)
    h o (e:=1) (by decide) (by rw [Nat.odd_iff] at o; norm_num; omega) (by norm_num; ring)
  have t' := Visit.affine (b:=b) (v:=4*v) (w:=3*v/2) (y:=(3*x+1)/2)
    (x:=4*x+1) h (by rw [Nat.odd_iff]; omega) (e:=3) (by decide)
    (by rw [Nat.odd_iff] at o; norm_num; omega) (by norm_num; ring)
  exact t'.symm.trans t

/-- At a unit run the alternative to a double visitor is a cheaper
odd representative of the very same phase. -/
inductive Choice (a : ℕ) (b : ℤ) (x : ℕ) (v : ℝ) : Prop
  | twice (gap : ∃ k : ℕ, syracuseExponent (syracuse^[k] x)=2 ∧
      ∀ j, j < k → syracuseExponent (syracuse^[j] x)=1)
      (hit : Visit a b (2*x+1) (2*v))
  | quarter (y : ℕ) (o : Odd y) (eq : x=4*y+1) (hit : Visit a b y (v/4))
  | half (y : ℕ) (o : Odd y) (eq : x=2*y+1) (hit : Visit a b y (v/2))

theorem Visit.large (p : Visit a b x v) (h : HasUnboundedOrbit a) (o : Odd x)
    (gt : 2 < syracuseExponent x) : Choice a b x v := by
  have dv : 8 ∣ 3*x+1 := by
    rw [← two_pow_syracuseExponent_mul_syracuse x]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ syracuseExponent x from gt)) _
  obtain ⟨y,m,rfl⟩ : ∃ y, Odd y ∧ x=4*y+1 :=
    ⟨(x-1)/4,by rw [Nat.odd_iff]; omega,by omega⟩
  refine .quarter y m rfl ((Visit.quad h m).mp ?_)
  rw [show (4:ℝ)*(v/4)=v by ring]
  exact p

theorem Visit.two (p : Visit a b x v) (h : HasUnboundedOrbit a) (o : Odd x)
    (g : syracuseExponent x=2) : Choice a b x v := by
  have eq := two_pow_syracuseExponent_mul_syracuse x
  rw [g] at eq
  have u := (Visit.affine h o (e:=2) (by decide) eq.symm
    (w:=3*v/4) (by norm_num; ring)).mpr p
  have m := (Visit.quad h (syracuse_odd _)).mpr u
  refine .twice ⟨0,g,fun _ l => by omega⟩ ?_
  apply (Visit.affine h (e:=1) (by rw [Nat.odd_iff]; omega) (by decide)
    (y:=4*syracuse x+1) (by norm_num at eq ⊢; omega)
    (w:=4*(3*v/4)) (by norm_num; ring)).mp
  exact m

#print axioms Visit.affine
#print axioms Visit.quad
#print axioms Visit.large
#print axioms Visit.two

theorem Visit.one (h : HasUnboundedOrbit a)
    (g : syracuseExponent x=1)
    (m : Choice a (b+1) (syracuse x) (3*v/2)) : Choice a b x v := by
  have eq := two_pow_syracuseExponent_mul_syracuse x
  rw [g,pow_one] at eq
  have oy := Nat.odd_iff.mp (syracuse_odd x)
  have o' : Odd ((x-1)/2) := by rw [Nat.odd_iff]; omega
  cases m with
  | twice gap hit =>
    obtain ⟨k,u,z⟩ := gap
    refine .twice ⟨k+1,by rw [iterate_succ_apply]; exact u,?_⟩ ?_
    · rintro (_|j) l
      · exact g
      rw [iterate_succ_apply]
      exact z _ (by omega)
    exact (Visit.affine (x:=2*x+1) (y:=2*syracuse x+1) (e:=1)
      (v:=2*v) (w:=2*(3*v/2)) h (by rw [Nat.odd_iff]; omega)
      (by decide) (by norm_num; omega) (by norm_num; ring)).mp hit
  | quarter y _ l hit =>
    refine .half _ o' (by omega) ?_
    exact (Visit.affine h o' (e:=2) (y:=y) (w:=3*v/2/4)
      (v:=v/2) (by decide) (by norm_num; omega) (by norm_num; ring)).mp hit
  | half y _ l hit =>
    refine .half _ o' (by omega) ?_
    exact (Visit.affine h o' (e:=1) (y:=y) (w:=3*v/2/2)
      (v:=v/2) (by decide) (by norm_num; omega) (by norm_num; ring)).mp hit

theorem Visit.choice (p : Visit a b x v) (h : HasUnboundedOrbit a) (o : Odd x) :
    Choice a b x v := by
  suffices ∀ k : ℕ, ¬ 2^k ∣ x+1 → Choice a b x v by
    exact this (x+1) fun z => (not_lt_of_ge (Nat.le_of_dvd (by omega) z))
      (Nat.lt_two_pow_self (n:=x+1))
  intro k
  induction k generalizing x v b with
  | zero => simp
  | succ k ih =>
    intro z
    by_cases u : syracuseExponent x=1
    · apply Visit.one h u
      have eq := two_pow_syracuseExponent_mul_syracuse x
      rw [u,pow_one] at eq
      have r := (Visit.affine h o (e:=1) (y:=syracuse x) (v:=v) (w:=3*v/2)
        (by decide) (by simpa using eq.symm) (by norm_num; ring)).mpr p
      apply ih r (syracuse_odd _)
      intro m
      apply z
      apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
      rw [show 3*(x+1)=2*(syracuse x+1) by omega,pow_succ']
      exact Nat.mul_dvd_mul_left _ m
    by_cases w : syracuseExponent x=2
    · exact p.two h o w
    exact p.large h o (by have := syracuseExponent_pos_of_odd o; omega)

theorem At.twice (p : At a b n i x 0) (r : Row a b n d) (q : x%3=2) :
    (∃ k : ℕ, syracuseExponent (syracuse^[k] x)=2 ∧
      ∀ j, j < k → syracuseExponent (syracuse^[j] x)=1) ∧
    At a b n i (2*x+1) 1 := by
  have vx : Visit a (b+i) x (K (n i)) := ⟨p.1.phase,by simpa using p.2⟩
  have pos := (r.point i).score r.escape
  cases vx.choice r.escape p.1.odd with
  | twice gap hit =>
    exact ⟨gap,⟨by rw [Nat.odd_iff]; omega,by omega,hit.1⟩,by simpa using hit.2⟩
  | quarter y o z hit =>
    have v := r.least i y ⟨o,by omega,hit.1⟩
    rw [hit.2] at v
    linarith
  | half y o z hit =>
    have v := r.least i y ⟨o,by omega,hit.1⟩
    rw [hit.2] at v
    linarith

#print axioms Visit.one
#print axioms Visit.choice
#print axioms At.twice

/-- Any unit predecessor of an auxiliary visitor bounds the phase
exponent. Equality gives an actual minimum at the predecessor. -/
theorem At.parent (p : At a b n (i+1) y t) (r : Row a b n d)
    (o : Odd x) (u : ¬ 3 ∣ x) (e₀ : 0 < e) (q : 3*x+1=2^e*y) :
    d i ≤ e+t ∧ (d i=e+t → At a b n i x 0) := by
  have s : Visit a ((b+i)+1) y (2^t*K (n (i+1))) := by
    rw [add_assoc,←Nat.cast_one (R:=ℤ),←Nat.cast_add]
    exact ⟨p.1.phase,p.2⟩
  have v := (Visit.affine r.escape o e₀ q (v:=2^(e+t)*K (n (i+1))/3)
    (w:=2^t*K (n (i+1))) (by rw [pow_add]; ring)).mp s
  have pt : Point a (b+i) x := ⟨o,u,v.1⟩
  have pos := (r.point (i+1)).score r.escape
  have eq : (2:ℝ)^d i * K (n (i+1)) = 3*K (n i) := by
    rw [r.step i]
    field_simp
  constructor
  · apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    apply le_of_mul_le_mul_right _ pos
    rw [eq]
    linarith only [r.least i x pt,v.2]
  intro m
  refine ⟨pt,?_⟩
  rw [v.2,← m,eq,pow_zero]
  ring

theorem At.cheap (p : At a b n (i+1) y 0) (r : Row a b n d) :
    d i ≤ leastOddUnitParentExponent y := by
  obtain ⟨z,o,u,w,q⟩ := exists_syracuse_odd_unit_parent_least_exponent p.1.odd p.1.unit
  have v := two_pow_syracuseExponent_mul_syracuse z
  rw [w,q] at v
  exact (p.parent r o u (leastOddUnitParentExponent_bounds p.1.unit).1 v.symm).1

theorem At.five (p : At a b n (i+1) y 0) (r : Row a b n d) (res : y%9=5) :
    d i ≤ 2 ∧ (d i=2 → At a b n i ((4*y+1)/3) 0) := by
  have l := (p.twice r (by omega)).2
  exact l.parent r (e:=1) (x:=(4*y+1)/3) (by rw [Nat.odd_iff]; omega)
    (by omega) (by decide) (by norm_num; omega)

theorem At.seven (p : At a b n (i+1) y 0) (r : Row a b n d) (res : y%9=7) :
    d i ≤ 3 ∧ (d i=3 → At a b n i ((8*y+1)/3) 0) := by
  have v : Visit a (b+↑(i+1)) y (K (n (i+1))) := ⟨p.1.phase,by simpa using p.2⟩
  have w := (Visit.quad r.escape p.1.odd).mpr v
  have q : At a b n (i+1) (4*y+1) 2 :=
    ⟨⟨by rw [Nat.odd_iff]; omega,by omega,w.1⟩,by norm_num; exact w.2⟩
  exact q.parent r (e:=1) (x:=(8*y+1)/3) (by rw [Nat.odd_iff]; omega)
    (by omega) (by decide) (by norm_num; omega)

theorem At.cap (p : At a b n (i+1) y 0) (r : Row a b n d) :
    d i ≤ 3 ∧ (d i=3 → y%9=7) := by
  have v := p.cheap r
  have u := p.1.unit
  have c := p.five r
  have q := p.seven r
  unfold leastOddUnitParentExponent at v
  have : y%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases w : y%9 <;> simp at v <;> omega

theorem Row.three (r : Row a b n d) (i : ℕ) : d i ≤ 3 :=
  ((r.arrival _).cap r).1

#print axioms At.parent
#print axioms At.cheap
#print axioms At.five
#print axioms At.seven
#print axioms At.cap
#print axioms Row.three

/-- An exact expenditure of the maximum phase budget has to
land at residue seven. -/
theorem At.exhaust (p : At a b n i x t) (r : Row a b n d)
    (e : syracuseExponent x=t+3) :
    d i=3 ∧ At a b n (i+1) (syracuse x) 0 ∧ syracuse x%9=7 := by
  have h : d i=3 := by
    have := r.three i
    have := p.allow r
    omega
  have q : At a b n (i+1) (syracuse x) 0 :=
    p.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse x) (by omega)
  exact ⟨h,q,(q.cap r).2 h⟩

/-- The actual gap at every unit minimum is at most two, even for a
phase jump of three. -/
theorem At.binary (p : At a b n i x 0) (r : Row a b n d) :
    syracuseExponent x ≤ 2 := by
  by_contra no
  have e : syracuseExponent x=3 := by
    have := r.three i
    have := p.allow r
    omega
  have y := (p.exhaust r e).2.2
  have v := two_pow_syracuseExponent_mul_syracuse x
  rw [e] at v
  norm_num at v
  omega

#print axioms At.exhaust
#print axioms At.binary

end CollatzConjecture.HLPhaseBudget
