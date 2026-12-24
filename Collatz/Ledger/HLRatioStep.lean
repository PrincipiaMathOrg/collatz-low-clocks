import Collatz.Ledger.HLRatioChoice

/-!
# The only breaks in the sequence of least relative positions

The normalized opening of an odd gap has length exactly 1/(3K).
The endpoint of the next minimum must fall in this interval.
-/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget

variable {a x y i j k t n : ℕ} {b c : ℤ}

/-- A nonactual transition at adjacent odd offsets. -/
def Jump (x y : ℕ) : Prop :=
  ∃ q c : ℕ, 0 < q ∧ 0 < c ∧ c < 2^q ∧ Odd c ∧ ¬3 ∣ c ∧
    y=3*2^q*x+c ∧ K y=3*2^q*K x

theorem Best.cap (p : Best a b x) (u : HasUnboundedOrbit a) :
    syracuseExponent x = leastOddUnitParentExponent (syracuse x) ∧
    syracuseExponent x ≤ 4 := by
  obtain ⟨z,q,w,v⟩ := pull p.point.next
  have f := step p.point u
  have g := step q u
  rw [w] at g
  have h : 1/(3*K z) ≤ 1/(3*K x) := by linarith only [f,g,p.least z q]
  have px := p.point.score u
  have pz := q.score u
  have l : K x ≤ K z := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    linarith
  have w₁ := congrArg K w
  unfold K at w₁
  rw [shortcutLimitScore_syracuse_eq q.odd (q.phase.hasUnboundedOrbit u),
    shortcutLimitScore_syracuse_eq p.point.odd (p.point.phase.hasUnboundedOrbit u)] at w₁
  have d : syracuseExponent x ≤ syracuseExponent z := by
    by_contra! bad
    have lt := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)) bad
    have eq : (2:ℝ)^syracuseExponent x*K z=2^syracuseExponent z*K x := by
      field_simp at w₁
      unfold K
      linarith
    have t := (mul_lt_mul_of_pos_right lt px).trans_le
      (mul_le_mul_of_nonneg_left l (by positivity))
    exact t.ne eq.symm
  have l' := leastOddUnitParentExponent_le_of_syracuse_eq p.point.odd p.point.unit rfl
  have := (leastOddUnitParentExponent_bounds (syracuse_phase_unit x)).2
  omega

theorem window (p : Best a b x) (q : Best a (b+1) y) (u : HasUnboundedOrbit a) :
    pos x < pos y ∧ pos y ≤ pos (syracuse x) := by
  obtain ⟨z,r,w,_⟩ := pull q.point
  have t := gain r u
  rw [w] at t
  exact ⟨(p.least _ r).trans_lt t,q.least _ p.point.next⟩

theorem scaled (p : Best a b x) (q : Best a (b+1) y) (u : HasUnboundedOrbit a)
    (w : 2^i*K y=3*2^j*K x) :
    3*2^j*x < 2^i*y ∧ 2^i*y ≤ (3*x+1)*2^j := by
  obtain ⟨a₀,a₁⟩ := window p q u
  have px := p.point.score u
  have py := q.point.score u
  have prod : 3*2^j*K x*pos y=2^i*y := by
    rw [← w,pos]
    field_simp
  have lo := mul_lt_mul_of_pos_left a₀ (show 0<3*2^j*K x by positivity)
  have hi := mul_le_mul_of_nonneg_left a₁ (show 0≤3*2^j*K x by positivity)
  have h₀ : 3*2^j*K x*pos x=3*2^j*x := by rw [pos]; field_simp
  have h₁ : 3*2^j*K x*pos (syracuse x)=(3*x+1:ℝ)*2^j := by
    rw [show pos (syracuse x)=pos x + 1/(3*K x) by linarith only [step p.point u]]
    rw [mul_add,h₀]
    field_simp
  rw [h₀,prod] at lo
  rw [prod,h₁] at hi
  exact_mod_cast And.intro lo hi

theorem actual (p : Best a b x) (q : Best a (b+1) y) (u : HasUnboundedOrbit a)
    (w : 2^i*K y=3*K x) : syracuse x=y := by
  have h := scaled p q u (i:=i) (j:=0) (by simpa using w)
  simp only [pow_zero,mul_one] at h
  have eq : 2^i*y = 3*x+1 := by omega
  exact (two_pow_mul_odd_cancel (syracuse_odd x) q.point.odd
    ((two_pow_syracuseExponent_mul_syracuse x).trans eq.symm)).2

theorem jump (p : Best a b x) (q : Best a (b+1) y) (u : HasUnboundedOrbit a)
    (w : K y = 3*2^(k+1)*K x) : Jump x y := by
  have h := scaled p q u (i:=0) (j:=k+1) (by simpa using w)
  simp only [pow_zero,one_mul] at h
  let c := y-3*2^(k+1)*x
  have eq : y=3*2^(k+1)*x+c := by unfold c; omega
  have odd := Nat.odd_iff.mp q.point.odd
  have un := q.point.unit
  have ev : 3*2^(k+1)*x=2*(3*2^k*x) := by ring
  have dv : 3*2^(k+1)*x=3*(2^(k+1)*x) := by ring
  have m : (3*x+1)*2^(k+1)=3*2^(k+1)*x+2^(k+1) := by ring
  have t := pow_succ (2:ℕ) k
  refine ⟨k+1,c,by omega,by unfold c; omega,by omega,?_,by omega,eq,w⟩
  rw [Nat.odd_iff]
  omega

theorem rule (p : Best a b x) (q : Best a (b+1) y) (u : HasUnboundedOrbit a) :
    syracuse x=y ∨ Jump x y := by
  have f : 2^syracuseExponent x*K (syracuse x)=3*K x := by
    unfold K
    rw [shortcutLimitScore_syracuse_eq p.point.odd (p.point.phase.hasUnboundedOrbit u)]
    field_simp
  rcases lattice p.point.next q.point u with ⟨k,t⟩|⟨k,t⟩
  · rcases le_or_gt k (syracuseExponent x) with l|l
    · left
      apply actual (i:=syracuseExponent x-k) p q u
      rw [t,←mul_assoc,←pow_add,Nat.sub_add_cancel l,f]
    obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le l
    right
    apply jump (k:=j) p q u
    rw [t,v,show (syracuseExponent x).succ+j=syracuseExponent x+(j+1) by omega,
      pow_add,mul_comm (2^syracuseExponent x:ℝ),mul_assoc,f]
    ring
  left
  apply actual (i:=syracuseExponent x+k) p q u
  rw [pow_add,mul_assoc,←t,f]

#print axioms Best.cap
#print axioms window
#print axioms scaled
#print axioms actual
#print axioms jump
#print axioms rule

theorem Jump.large (h : Jump x y) : 6*x<y := by
  obtain ⟨q,c,l,w,_,_,_,eq,_⟩ := h
  have p := Nat.mul_le_mul_right x (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<2) l))
  norm_num at p
  omega

theorem Jump.not_actual (h : Jump x y) (o : Odd x) : syracuse x ≠ y := by
  have a := two_pow_syracuseExponent_mul_syracuse x
  have b : syracuse x ≤ 2^syracuseExponent x*syracuse x :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have := h.large
  have := o.pos
  omega

#print axioms Jump.large
#print axioms Jump.not_actual

end CollatzConjecture.HLRatio
