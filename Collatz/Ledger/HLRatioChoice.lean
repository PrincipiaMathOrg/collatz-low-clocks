import Collatz.Ledger.HLRatioFloor
import Collatz.Ledger.HLRestartCrowd

/-!
# Existence and uniqueness of a least relative position

A hypothetical unattained infimum propagates without loss to
every later phase, contradicting the late uniform bound.
-/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget Finset

variable {a x y i j k n : ℕ} {b c : ℤ}

theorem pull (p : Point a (b+1) y) :
    ∃ x, Point a b x ∧ syracuse x = y ∧ syracuseExponent x = leastOddUnitParentExponent y := by
  obtain ⟨x,o,v,w,e⟩ := exists_syracuse_odd_unit_parent_least_exponent p.odd p.unit
  refine ⟨x,⟨o,v,?_⟩,w,e⟩
  apply (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).mp
  obtain ⟨u,q⟩ := shortcut_syracuse_return o
  rw [u,q,Nat.cast_one,w]
  exact p.phase

theorem arbitrarily_large (p : Point a b x) (no : ¬ ∃ y, Best a b y) (B : ℕ) :
    ∃ z, Point a b z ∧ B < z ∧ pos z < pos x := by
  classical
  let S := (range (x+B+1)).filter (Point a b)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
  obtain ⟨y,h,t⟩ := Finset.exists_min_image S pos ⟨x,hx⟩
  have none : ¬ ∀ z, Point a b z → pos y ≤ pos z :=
    fun u => no ⟨y,(mem_filter.mp h).2,u⟩
  push Not at none
  obtain ⟨z,q,l⟩ := none
  refine ⟨z,q,?_,l.trans_le (t _ hx)⟩
  by_contra! d
  exact l.not_ge (t z (mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩))

theorem advance (p : Point a b x) (u : HasUnboundedOrbit a)
    (no : ¬ ∃ y, Best a b y) : ∃ z, Point a (b+1) z ∧ pos z < pos x := by
  obtain ⟨y,q,_,l⟩ := arbitrarily_large p no 0
  have diff : 0 < pos x - pos y := sub_pos.mpr l
  obtain ⟨N,w⟩ := exists_nat_gt (1 / (pos x-pos y))
  obtain ⟨z,g,d,t⟩ := arbitrarily_large q no N
  have k : (N:ℝ) < K z := (Nat.cast_lt.mpr d).trans_le
    (shortcutLimitScore_ge_start g.odd.pos (g.phase.hasUnboundedOrbit u))
  have c := g.score u
  have a : 1 / (3 * K z) < pos x - pos y := by
    apply (div_lt_iff₀ (by positivity : 0 < 3*K z)).mpr
    have := (div_lt_iff₀ diff).mp (w.trans k)
    nlinarith
  exact ⟨syracuse z,g.next,by linarith only [a,t,step g u]⟩

theorem advance_none (u : HasUnboundedOrbit a) (no : ¬ ∃ y, Best a b y) :
    ¬ ∃ y, Best a (b+1) y := by
  rintro ⟨y,v⟩
  obtain ⟨x,p,rfl,_⟩ := pull v.point
  obtain ⟨z,q,l⟩ := advance p u no
  exact (l.trans (gain p u)).not_ge (v.least _ q)

theorem exists_best (p : Point a b x) (u : HasUnboundedOrbit a) :
    ∃ y, Best a b y := by
  by_contra no
  have down (k : ℕ) : (¬ ∃ y, Best a (b+k) y) ∧
      ∃ z, Point a (b+k) z ∧ pos z ≤ pos x := by
    induction k with
    | zero => simpa using And.intro no (show ∃ z, Point a b z ∧ pos z ≤ pos x from ⟨x,p,le_rfl⟩)
    | succ k ih =>
      obtain ⟨v,z,w,l⟩ := ih
      obtain ⟨y,q,t⟩ := advance w u v
      rw [Nat.cast_succ,←add_assoc]
      exact ⟨advance_none u v,y,q,t.le.trans l⟩
  obtain ⟨d,h⟩ := late u (lt_one p u)
  obtain ⟨z,q,l⟩ := (down (d-b).toNat).2
  exact l.not_gt (h (by omega) q)

#print axioms pull
#print axioms arbitrarily_large
#print axioms advance
#print axioms advance_none
#print axioms exists_best

open HLRestartCrowd (clock ticks)

theorem lattice (p : Point a b x) (q : Point a b y) (u : HasUnboundedOrbit a) :
    (∃ k : ℕ, K y = 2^k*K x) ∨ (∃ k : ℕ, K x = 2^k*K y) := by
  obtain ⟨m,h⟩ := exists_syracuse_common_hit_of_same_oddOffset p.odd q.odd p.phase q.phase
  obtain ⟨_,tx,nx,_⟩ := ticks p.odd m
  obtain ⟨_,ty,ny,_⟩ := ticks q.odd m
  have f := shortcutLimitScore_iterate_eq_gain_mul p.odd.pos
    (p.phase.hasUnboundedOrbit u) (clock x m)
  have g := shortcutLimitScore_iterate_eq_gain_mul q.odd.pos
    (q.phase.hasUnboundedOrbit u) (clock y m)
  rw [tx,nx,h] at f
  rw [ty,ny] at g
  have w := g.symm.trans f
  rcases le_total (clock x m) (clock y m) with l|l
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
    rw [hk,pow_add] at w
    field_simp at w
    exact Or.inl ⟨k,by unfold K; linarith⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
  rw [hk,pow_add] at w
  field_simp at w
  exact Or.inr ⟨k,by unfold K; linarith⟩

theorem same (p : Point a b x) (q : Point a b y) (u : HasUnboundedOrbit a)
    (eq : pos x=pos y) (m : K y=2^k*K x) : x=y := by
  have z := (div_eq_div_iff (p.score u).ne' (q.score u).ne').mp eq
  rw [m,←mul_assoc] at z
  have w : x*2^k=y := by exact_mod_cast mul_right_cancel₀ (p.score u).ne' z
  have := Nat.odd_iff.mp q.odd
  cases k with
  | zero => simpa using w
  | succ k => rw [pow_succ,←mul_assoc] at w; omega

theorem unique (p : Best a b x) (q : Best a b y) (u : HasUnboundedOrbit a) : x=y := by
  have eq := le_antisymm (p.least _ q.point) (q.least _ p.point)
  rcases lattice p.point q.point u with ⟨k,m⟩|⟨k,m⟩
  · exact same p.point q.point u eq m
  exact (same q.point p.point u eq.symm m).symm

#print axioms lattice
#print axioms same
#print axioms unique

end CollatzConjecture.HLRatio
