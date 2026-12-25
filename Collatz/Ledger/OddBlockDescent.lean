import Collatz.Reduction

/-!
# A smaller unbounded ordinary orbit from the odd blocks 12 and 112

An exponent e denotes an odd step with exactly e halvings after tripling and adding one.
No periodicity of the concatenation is required. This removes a family at a least
unbounded positive start. No claim about arbitrary invariant predicates is used.
-/

namespace CollatzConjecture.OddBlockDescent

def One (x y : ℕ) : Prop := x % 2 = 1 ∧ 2*y = 3*x+1 ∧ y % 2 = 1
def Two (x y : ℕ) : Prop := x % 2 = 1 ∧ 4*y = 3*x+1 ∧ y % 2 = 1

def A (x y : ℕ) : Prop := ∃ t, One x t ∧ Two t y
def B (x y : ℕ) : Prop := ∃ t u, One x t ∧ One t u ∧ Two u y
def C (x y : ℕ) : Prop := ∃ t u, Two x t ∧ One t u ∧ One u y

def Block (x y : ℕ) : Prop := A x y ∨ B x y
def Path (m : ℕ) : Prop := ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ j, Block (x j) (x (j+1))
def Reaches (x y : ℕ) : Prop := ∃ k : ℕ, collatzStep^[k] x = y
def HasBound (x : ℕ) : Prop := ∃ M, ∀ k : ℕ, collatzStep^[k] x ≤ M

theorem Reaches.trans {x y z} (h : Reaches x y) (g : Reaches y z) : Reaches x z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  exact ⟨l+k, by rw [Function.iterate_add_apply, hk, hl]⟩

theorem One.reaches {x y} (h : One x y) : Reaches x y := by
  obtain ⟨hx, eq, _⟩ := h
  have a : collatzStep x = 2*y := by simp [collatzStep, Nat.even_iff, hx, eq]
  exact ⟨2, by
    change collatzStep (collatzStep x) = y
    rw [a]
    simp [collatzStep]⟩

theorem Two.reaches {x y} (h : Two x y) : Reaches x y := by
  obtain ⟨hx, eq, _⟩ := h
  have a : collatzStep x = 4*y := by simp [collatzStep, Nat.even_iff, hx, eq]
  have b : collatzStep (4*y) = 2*y := by
    unfold collatzStep
    rw [ite_eq_left (show Even (4*y) from Nat.even_iff.mpr (by omega))]
    omega
  exact ⟨3, by
    change collatzStep (collatzStep (collatzStep x)) = y
    rw [a, b]
    simp [collatzStep]⟩

theorem A.iff_eq {x y} : A x y ↔ x % 2 = 1 ∧ 8*y = 9*x+5 ∧ y % 2 = 1 := by
  constructor
  · rintro ⟨t, ⟨a, b, _⟩, ⟨_, c, d⟩⟩
    exact ⟨a, by omega, d⟩
  · rintro ⟨a,b,c⟩
    refine ⟨(3*x+1)/2, ?_, ?_⟩ <;> simp only [One, Two] <;> omega

theorem B.iff_eq {x y} : B x y ↔ x % 2 = 1 ∧ 16*y = 27*x+19 ∧ y % 2 = 1 := by
  constructor
  · rintro ⟨t, u, ⟨a, b, _⟩, ⟨_, c, _⟩, ⟨_, d, e⟩⟩
    exact ⟨a, by omega, e⟩
  · rintro ⟨a,b,c⟩
    refine ⟨(3*x+1)/2, (9*x+5)/4, ?_, ?_, ?_⟩ <;> simp only [One, Two] <;> omega

theorem C.iff_eq {x y} : C x y ↔ x % 2 = 1 ∧ 16*y = 27*x+29 ∧ y % 2 = 1 := by
  constructor
  · rintro ⟨t, u, ⟨a, b, _⟩, ⟨_, c, _⟩, ⟨_, d, e⟩⟩
    exact ⟨a, by omega, e⟩
  · rintro ⟨a,b,c⟩
    refine ⟨(3*x+1)/4, (9*x+7)/8, ?_, ?_, ?_⟩ <;> simp only [One, Two] <;> omega

def L (x : ℕ) := (13*x-25)/18
def Link (x : ℕ) : Prop := L x % 2 = 1 ∧ 18*L x+25 = 13*x

theorem boundary {u x v} (h : Block u x) (g : Block x v) : Link x := by
  have a : x % 9 = 4 := by
    rcases h with h|h
    · obtain ⟨_,e,_⟩ := A.iff_eq.mp h
      omega
    · obtain ⟨_,e,_⟩ := B.iff_eq.mp h
      omega
  have b : x % 4 = 3 := by
    rcases g with ⟨_,⟨_,e,d⟩,_⟩|⟨_,_,⟨_,e,d⟩,_⟩ <;> omega
  have c : x % 36 = 31 := by omega
  unfold Link L
  omega

theorem transfer {x y} (hx : Link x) (hy : Link y) (h : Block x y) :
    A (L x) (L y) ∨ C (L x) (L y) := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  rcases h with h|h
  · obtain ⟨_,e,_⟩ := A.iff_eq.mp h
    exact .inl (A.iff_eq.mpr ⟨a, by omega, c⟩)
  · obtain ⟨_,e,_⟩ := B.iff_eq.mp h
    exact .inr (C.iff_eq.mpr ⟨a, by omega, c⟩)

theorem grows {x y} (h : A x y ∨ C x y) : x < y ∧ Reaches x y := by
  rcases h with h|h
  · obtain ⟨_,e,_⟩ := A.iff_eq.mp h
    obtain ⟨_, a, b⟩ := h
    exact ⟨by omega, a.reaches.trans b.reaches⟩
  · obtain ⟨_,e,_⟩ := C.iff_eq.mp h
    obtain ⟨_,_, a, b, c⟩ := h
    exact ⟨by omega, a.reaches.trans (b.reaches.trans c.reaches)⟩

/-- The first B may overshoot the price m. Undo just its last output exponent. -/
theorem enter {m x} (h : Block m x) (hx : Link x) :
    ∃ z, 0 < z ∧ z < m ∧ Reaches z (L x) := by
  obtain ⟨a,b⟩ := hx
  rcases h with h|h
  · obtain ⟨_,e,_⟩ := A.iff_eq.mp h
    exact ⟨L x, by omega, by omega, 0, rfl⟩
  · obtain ⟨_,e,_⟩ := B.iff_eq.mp h
    let z := (2*L x-1)/3
    have hz : One z (L x) := by unfold One z; omega
    have f := hz.2.1
    exact ⟨z, by omega, by omega, hz.reaches⟩

theorem unbounded_of_chain {z : ℕ} {y : ℕ → ℕ} (a : Reaches z (y 0))
    (h : ∀ j, y j < y (j+1) ∧ Reaches (y j) (y (j+1))) : ¬ HasBound z := by
  have f (j : ℕ) : j ≤ y j ∧ Reaches z (y j) := by
    induction j with
    | zero => exact ⟨Nat.zero_le _, a⟩
    | succ i ih => exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt ih.1 (h i).1),
        ih.2.trans (h i).2⟩
  rintro ⟨M,b⟩
  obtain ⟨p,k,q⟩ := f (M+1)
  have r := b k
  omega

/-- Every infinite concatenation would propagate divergence to a strictly cheaper start. -/
theorem smaller_unbounded {m} (h : Path m) : ∃ z, 0 < z ∧ z < m ∧ ¬ HasBound z := by
  obtain ⟨x, rfl, g⟩ := h
  have s (i : ℕ) := boundary (g i) (g (i+1))
  obtain ⟨z, pos, lt, a⟩ := enter (g 0) (s 0)
  refine ⟨z, pos, lt, unbounded_of_chain (y := fun i => L (x (i+1))) a ?_⟩
  intro i
  exact grows (transfer (s i) (s (i+1)) (g (i+1)))

theorem must_exit {m : ℕ} (below : ∀ z, 0 < z → z < m → HasBound z) : ¬ Path m := by
  intro h
  obtain ⟨z,p,l,b⟩ := smaller_unbounded h
  exact b (below z p l)

/-- The remaining starts suffice for the official boundedness step. -/
theorem noDivergentOrbit_iff :
    NoDivergentOrbit ↔ ∀ m, 0 < m → ¬ Path m → HasBound m := by
  constructor
  · exact fun h m p _ => h m p
  intro h m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p
    exact h m p (must_exit fun z a b => ih z b a)

#print axioms Reaches.trans
#print axioms One.reaches
#print axioms Two.reaches
#print axioms A.iff_eq
#print axioms B.iff_eq
#print axioms C.iff_eq
#print axioms boundary
#print axioms transfer
#print axioms grows
#print axioms enter
#print axioms unbounded_of_chain
#print axioms smaller_unbounded
#print axioms must_exit
#print axioms noDivergentOrbit_iff

end CollatzConjecture.OddBlockDescent
