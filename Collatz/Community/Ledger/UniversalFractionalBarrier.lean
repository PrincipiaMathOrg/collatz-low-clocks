import Mathlib

/-! An infinite family of legal local odd Collatz edge pairs exhibiting a
fractional sign crossing. These are two local path fragments, not a closed
cycle and not an assertion that the two starts occur in one orbit. The
squared inequalities encode comparison with sqrt(2) without real analysis. -/

namespace CollatzConjecture.UniversalCycleSearch

def pellPair : ℕ → ℕ × ℕ
  | 0 => (355,251)
  | n+1 => (17*(pellPair n).1+24*(pellPair n).2,
      12*(pellPair n).1+17*(pellPair n).2)

def pellX (n : ℕ) : ℕ := (pellPair n).1
def pellY (n : ℕ) : ℕ := (pellPair n).2
def oneGapNext (x : ℕ) : ℕ := (3*x+1)/2

@[simp] theorem pellX_zero : pellX 0=355 := rfl
@[simp] theorem pellY_zero : pellY 0=251 := rfl
@[simp] theorem pellX_succ (n : ℕ) : pellX (n+1)=17*pellX n+24*pellY n := rfl
@[simp] theorem pellY_succ (n : ℕ) : pellY (n+1)=12*pellX n+17*pellY n := rfl

theorem pell_norm (n : ℕ) : (pellX n)^2=2*(pellY n)^2+23 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pellX_succ,pellY_succ]
    nlinarith only [ih]

theorem pell_mod_four (n : ℕ) : pellX n%4=3 ∧ pellY n%4=3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pellX_succ,pellY_succ]
    obtain ⟨hx,hy⟩ := ih
    constructor <;> omega

theorem pell_mod_three (n : ℕ) :
    (pellX n%3=1 ∧ pellY n%3=2) ∨ (pellX n%3=2 ∧ pellY n%3=1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pellX_succ,pellY_succ]
    rcases ih with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · right
      constructor <;> omega
    · left
      constructor <;> omega

theorem pell_lower_bounds (n : ℕ) : n+355≤pellX n ∧ n+251≤pellY n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pellX_succ,pellY_succ]
    obtain ⟨hx,hy⟩ := ih
    constructor <;> omega

theorem pell_separation (n : ℕ) : pellX n+147≤2*pellY n := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [pellX_succ,pellY_succ]
    obtain ⟨hx,hy⟩ := pell_lower_bounds n
    omega

/-- A start congruent to three modulo four has a genuine odd-to-odd edge
with exact dyadic gap one, whose successor is also a unit modulo three. -/
theorem one_gap_edge {x : ℕ} (hx : x%4=3) :
    2*oneGapNext x=3*x+1 ∧ Odd (oneGapNext x) ∧ oneGapNext x%3=2 := by
  have hr := Nat.mod_add_div x 4
  have hx' : x=4*(x/4)+3 := by omega
  have hs : oneGapNext x=6*(x/4)+5 := by
    unfold oneGapNext
    omega
  constructor
  · omega
  · constructor
    · apply Nat.odd_iff.mpr
      omega
    · omega

/-- The successor squared norm has the opposite sign, with a uniform
positive integer margin. -/
theorem pell_successor_square_gap (n : ℕ) :
    (oneGapNext (pellX n))^2+169≤2*(oneGapNext (pellY n))^2 := by
  obtain ⟨hx4,hy4⟩ := pell_mod_four n
  have hx := (one_gap_edge hx4).1
  have hy := (one_gap_edge hy4).1
  have hxs := congrArg (fun a : ℕ => a^2) hx
  have hys := congrArg (fun a : ℕ => a^2) hy
  have hp := pell_norm n
  have hs := pell_separation n
  nlinarith only [hxs,hys,hp,hs]

private theorem coprime_three_of_mod_ne_zero {x : ℕ} (hx : x%3≠0) :
    Nat.Coprime x 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  exact hx (Nat.mod_eq_zero_of_dvd h)

/-- Only local edge and arithmetic data is asserted. There is no orbit-closing
or same-orbit field in this structure. -/
structure LocalFractionalCrossing (x y xp yp : ℕ) : Prop where
  x_mod_four : x%4=3
  y_mod_four : y%4=3
  x_odd : Odd x
  y_odd : Odd y
  xp_odd : Odd xp
  yp_odd : Odd yp
  x_three_unit : Nat.Coprime x 3
  y_three_unit : Nat.Coprime y 3
  xp_three_unit : Nat.Coprime xp 3
  yp_three_unit : Nat.Coprime yp 3
  x_edge : 2*xp=3*x+1
  y_edge : 2*yp=3*y+1
  norm : x^2=2*y^2+23
  before_sign : 2*y^2<x^2
  after_sign : xp^2<2*yp^2
  successor_margin : xp^2+169≤2*yp^2

theorem pell_local_crossing (n : ℕ) :
    LocalFractionalCrossing (pellX n) (pellY n)
      (oneGapNext (pellX n)) (oneGapNext (pellY n)) := by
  obtain ⟨hx4,hy4⟩ := pell_mod_four n
  obtain ⟨hxe,hxo,hxm⟩ := one_gap_edge hx4
  obtain ⟨hye,hyo,hym⟩ := one_gap_edge hy4
  have hx3 : pellX n%3≠0 := by rcases pell_mod_three n with h | h <;> omega
  have hy3 : pellY n%3≠0 := by rcases pell_mod_three n with h | h <;> omega
  have hnorm := pell_norm n
  have hgap := pell_successor_square_gap n
  refine ⟨hx4,hy4,?_,?_,hxo,hyo,
    coprime_three_of_mod_ne_zero hx3,coprime_three_of_mod_ne_zero hy3,
    coprime_three_of_mod_ne_zero (by omega),
    coprime_three_of_mod_ne_zero (by omega),
    hxe,hye,hnorm,?_,?_,hgap⟩
  · exact Nat.odd_iff.mpr (by omega)
  · exact Nat.odd_iff.mpr (by omega)
  · omega
  · omega

/-- Arbitrarily large legal local edge pairs satisfy the cycle-relevant
oddness and three-unit conditions while reversing the fractional sqrt(2)
comparison. This is a local obstruction to a spacing argument, not a cycle. -/
theorem arbitrarily_large_local_crossings (B : ℕ) :
    ∃ x y xp yp : ℕ, B≤x ∧ B≤y ∧ B≤xp ∧ B≤yp ∧
      LocalFractionalCrossing x y xp yp := by
  refine ⟨pellX B,pellY B,oneGapNext (pellX B),oneGapNext (pellY B),?_,?_,?_,?_,
    pell_local_crossing B⟩
  all_goals
    obtain ⟨hx,hy⟩ := pell_lower_bounds B
    obtain ⟨hx4,hy4⟩ := pell_mod_four B
    have hxe := (one_gap_edge hx4).1
    have hye := (one_gap_edge hy4).1
    omega

#print axioms pell_norm
#print axioms pell_local_crossing
#print axioms arbitrarily_large_local_crossings

end CollatzConjecture.UniversalCycleSearch
