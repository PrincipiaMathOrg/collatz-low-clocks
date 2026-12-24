import Collatz.Community.Ledger.B09TwoReturns

/-! For an odd argument congruent to one modulo four, factor out the
largest power of four from its difference from one. The remaining
parity chooses between a shorter comparison of the same kind and an
adjacent pair. This works without bounds on the length of the run. -/
namespace CollatzConjecture.B09OddReturn
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem cycle_two (r m : ℕ) : P (4^r*m+2) ↔ P (3^r*m+2) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have a : P (4*(4^r*m)+2) ↔ P (3*(4^r*m)+2) := by
      rw [show 4*(4^r*m)+2=2*(2*(4^r*m)+1) by omega, double_label inv]
      exact odd_label inv (by omega) (by omega)
    rw [pow_succ', Nat.mul_assoc 4,a,
        show 3*(4^r*m)=4^r*(3*m) by ring,ih,pow_succ,Nat.mul_assoc]

theorem split (d t : ℕ) (pos : 0<d) :
    Q P (4^d*t+1) ↔ (P (3^d*t+1) ↔ P (3*(3^d*t)+2)) := by
  unfold Q
  rw [cycle inv]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 9*(4^(r+1)*t+1)-1=2*(2*(4^r*(9*t)+2)) by
        rw [pow_succ];ring_nf;omega,
      double_label inv,double_label inv,cycle_two inv,
      show 3^r*(9*t)+2=3*(3^(r+1)*t)+2 by ring]

/-- Every positive, even valuation of u-1 returns to the original
comparison at a strictly smaller argument, with a factor of at least two. -/
theorem even_order (d t : ℕ) (pos : 0<d) (odd : t%2=1) :
    ∃ w, 2*w=3^d*t+1 ∧ 2*w<4^d*t+1 ∧ (Q P (4^d*t+1) ↔ Q P w) := by
  have mo : (3^d*t)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,odd]; simp
  obtain ⟨w,hw⟩ : ∃ w, 2*w=3^d*t+1 := ⟨(3^d*t+1)/2,by omega⟩
  have gt : 3^d*t<4^d*t := by
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  refine ⟨w,hw,by omega,?_⟩
  rw [split inv d t pos, ← hw, double_label inv]
  unfold Q
  rw [odd_label inv (x:=3*(3^d*t)+2) (y:=9*w-1) (by omega) (by omega)]

/-- Every odd valuation at least three gives an adjacent comparison. -/
theorem odd_order (d t : ℕ) (pos : 0<d) :
    Q P (4^d*(2*t)+1) ↔ A P (3^(d+1)*t+1) := by
  rw [split inv d (2*t) pos,
      show 3^d*(2*t)=2*(3^d*t) by ring,
      odd_label inv (x:=2*(3^d*t)+1) (y:=3*(3^d*t)+2) (by omega) (by omega),
      show 3*(2*(3^d*t))+2=2*(3*(3^d*t)+1) by omega,
      double_label inv]
  unfold A
  rw [pow_succ',Nat.mul_assoc]
  exact iff_comm

/-- Any one of the two available arguments may be used in the comparison. -/
theorem from_N {a u : ℕ} (h : 3*a+1=2*u) (odd : a%2=1) :
    N P a ↔ Q P u := by
  unfold N Q
  rw [odd_label inv (x:=a) (y:=u) odd h.symm,
      odd_label inv (x:=9*a+2) (y:=9*u-1) (by omega) (by omega)]

theorem at_depth {j b q g : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g) :
    Q P (b9 j) ↔ Q P g := by
  rw [pow_succ, show 3^b*3*q=3*(3^b*q) by ring] at run
  obtain ⟨v,eq,odd⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 :=
    ⟨3^b*q/4,by clear * - run;omega, by clear * - run;omega⟩
  exact (two inv paid scale eq).trans (from_N inv (by clear * - run eq;omega) odd)

/-- At b≥5 either comparison suffices. Their arguments have opposite parity. -/
theorem both_large {j k q g x : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^(k+3)*q) (run : 3^(k+4)*q+1=8*g)
    (lower : g+1=9*x) (large : 2≤k) (odd : q%2=1)
    (hit : Q P g ∨ Q P x) : Q P (b9 j) := by
  rcases hit with h|h
  · exact (at_depth inv paid scale run).mpr h
  rw [show k+4=k+1+3 by omega,pow_add,
      show 3^(k+1)*3^3*q=27*(3^(k+1)*q) by ring] at run
  obtain ⟨a,eq,oa⟩ : ∃ a, 3^(k+1)*q=4*a+1 ∧ a%2=1 :=
    ⟨3^(k+1)*q/4,by clear * - run; omega,by clear * - run;omega⟩
  apply both inv paid scale large odd eq
  exact Or.inl ((from_N inv (by clear * - run lower eq; omega : 3*a+1=2*x) oa).mpr h)

/-- Depth two also has both arms available. -/
theorem both_two {j q g x : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^2*q) (run : 27*q+1=8*g)
    (lower : g+1=9*x) (hit : Q P g ∨ Q P x) : Q P (b9 j) := by
  rcases hit with h|h
  · exact (at_depth inv paid scale run).mpr h
  obtain ⟨a,eq,oa⟩ : ∃ a, q=4*a+1 ∧ a%2=1 := ⟨q/4,by clear * - run;omega,by clear * - run;omega⟩
  have pair := (from_N inv (by clear * - run lower eq; omega : 3*a+1=2*x) oa).mpr h
  clear h lower run
  have first : P q ↔ P a := by
    rw [eq]
    exact (cycle inv 1 a).trans (shortcutLabel_three_mul_add_one inv oa).symm
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=2^2*q-1 by clear * - scale;omega,
      show 2+(48339+59049*j)=2^2*q by clear * - scale;omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul inv,show 3^2*q-1=2^2*(9*a+2) by clear * - eq;omega,
      shortcutLabel_two_pow_mul inv,first]
  exact pair.symm

#print axioms even_order
#print axioms odd_order
#print axioms at_depth
#print axioms both_large
#print axioms both_two
end CollatzConjecture.B09OddReturn
