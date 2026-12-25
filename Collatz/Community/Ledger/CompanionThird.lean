import Collatz.Reduction

/-!
# A smaller divergent start from the parity blocks 110 and 101110

In shortcut parity notation (1 = odd step `(3x+1)/2`, 0 = halving), block `U` is `110`
(`x % 8 = 3`, `x ↦ (9x+5)/8`) and block `V` is `101110` (`x % 64 = 9`, `x ↦ (81x+103)/64`).
At every block boundary after the first, `L x = (x-16)/3` is an integer whose orbit follows the
companion blocks `101` and `110011` and lands on `L` of the next boundary. So a start whose
parity word is an infinite concatenation of `U` and `V` blocks has the smaller start `L x₁`,
whose orbit is unbounded whenever the original one is. Exact computation in n-e77423f6f4.
-/

namespace CollatzConjecture.CompanionThird

def HasBound (x : ℕ) : Prop := ∃ M, ∀ k : ℕ, collatzStep^[k] x ≤ M
def Reaches (x y : ℕ) : Prop := ∃ k : ℕ, collatzStep^[k] x = y

lemma cs (n : ℕ) : collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1 := by
  unfold collatzStep
  by_cases h : n % 2 = 0
  · have : Even n := Nat.even_iff.mpr h
    simp [this, h]
  · have : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp [this, h]

/-- A run of explicit values along the orbit gives the iterate and a uniform bound. -/
lemma run {x n C : ℕ} (v : ℕ → ℕ) (h0 : v 0 = x)
    (hs : ∀ i, i < n → collatzStep (v i) = v (i+1)) (hb : ∀ i, i ≤ n → v i ≤ C) :
    collatzStep^[n] x = v n ∧ ∀ i, i ≤ n → collatzStep^[i] x ≤ C := by
  have e : ∀ i, i ≤ n → collatzStep^[i] x = v i := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hs i (by omega)]
  exact ⟨e n le_rfl, fun i hi => (e i hi) ▸ hb i hi⟩

/-- Input block `110`. -/
def U (x y : ℕ) : Prop := x % 8 = 3 ∧ 8 * y = 9 * x + 5
/-- Input block `101110`. -/
def V (x y : ℕ) : Prop := x % 64 = 9 ∧ 64 * y = 81 * x + 103
/-- Companion block `101`. -/
def U' (x y : ℕ) : Prop := x % 8 = 1 ∧ 8 * y = 9 * x + 7
/-- Companion block `110011`. -/
def V' (x y : ℕ) : Prop := x % 64 = 19 ∧ 64 * y = 81 * x + 125

def Block (x y : ℕ) : Prop := U x y ∨ V x y
def Path (m : ℕ) : Prop := ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ j, Block (x j) (x (j+1))

/-- A block step of `n` Collatz steps with every intermediate value at most `C`. -/
def Step (C x y : ℕ) : Prop :=
  ∃ n, 0 < n ∧ collatzStep^[n] x = y ∧ ∀ i, i ≤ n → collatzStep^[i] x ≤ C

theorem U.step {x y : ℕ} (h : U x y) : Step (6 * x + 7) x y := by
  obtain ⟨a, b⟩ := h
  let v : ℕ → ℕ := fun i => match i with
    | 0 => x | 1 => 3*x+1 | 2 => (3*x+1)/2 | 3 => 3*((3*x+1)/2)+1
    | 4 => (3*((3*x+1)/2)+1)/2 | _ => y
  obtain ⟨r1, r2⟩ := run (n := 5) (C := 6*x+7) v rfl
    (by intro i hi; interval_cases i <;> simp only [v] <;> rw [cs] <;> split_ifs <;> omega)
    (by intro i hi; interval_cases i <;> simp only [v] <;> omega)
  exact ⟨5, by omega, r1, r2⟩

theorem V.step {x y : ℕ} (h : V x y) : Step (6 * x + 7) x y := by
  obtain ⟨a, b⟩ := h
  let v : ℕ → ℕ := fun i => match i with
    | 0 => x | 1 => 3*x+1 | 2 => (3*x+1)/2 | 3 => (3*x+1)/4
    | 4 => 3*((3*x+1)/4)+1 | 5 => (9*x+7)/8 | 6 => 3*((9*x+7)/8)+1
    | 7 => (27*x+29)/16 | 8 => 3*((27*x+29)/16)+1 | 9 => (81*x+103)/32 | _ => y
  obtain ⟨r1, r2⟩ := run (n := 10) (C := 6*x+7) v rfl
    (by intro i hi; interval_cases i <;> simp only [v] <;> rw [cs] <;> split_ifs <;> omega)
    (by intro i hi; interval_cases i <;> simp only [v] <;> omega)
  exact ⟨10, by omega, r1, r2⟩

theorem U'.reaches {x y : ℕ} (h : U' x y) : Reaches x y := by
  obtain ⟨a, b⟩ := h
  let v : ℕ → ℕ := fun i => match i with
    | 0 => x | 1 => 3*x+1 | 2 => (3*x+1)/2 | 3 => (3*x+1)/4
    | 4 => 3*((3*x+1)/4)+1 | _ => y
  obtain ⟨r1, -⟩ := run (n := 5) (C := 3*x+1+y) v rfl
    (by intro i hi; interval_cases i <;> simp only [v] <;> rw [cs] <;> split_ifs <;> omega)
    (by intro i hi; interval_cases i <;> simp only [v] <;> omega)
  exact ⟨5, r1⟩

theorem V'.reaches {x y : ℕ} (h : V' x y) : Reaches x y := by
  obtain ⟨a, b⟩ := h
  let v : ℕ → ℕ := fun i => match i with
    | 0 => x | 1 => 3*x+1 | 2 => (3*x+1)/2 | 3 => 3*((3*x+1)/2)+1
    | 4 => (9*x+5)/4 | 5 => (9*x+5)/8 | 6 => (9*x+5)/16
    | 7 => 3*((9*x+5)/16)+1 | 8 => (27*x+31)/32 | 9 => 3*((27*x+31)/32)+1 | _ => y
  obtain ⟨r1, -⟩ := run (n := 10) (C := 10*x+10) v rfl
    (by intro i hi; interval_cases i <;> simp only [v] <;> rw [cs] <;> split_ifs <;> omega)
    (by intro i hi; interval_cases i <;> simp only [v] <;> omega)
  exact ⟨10, r1⟩

theorem Step.mono {C C' x y : ℕ} (h : Step C x y) (hc : C ≤ C') : Step C' x y := by
  obtain ⟨n, hn, e, b⟩ := h
  exact ⟨n, hn, e, fun i hi => le_trans (b i hi) hc⟩

theorem Block.step {x y : ℕ} (h : Block x y) : Step (6 * x + 7) x y := by
  rcases h with h | h
  · exact h.step
  · exact h.step

/-- A chain of block steps with one common bound keeps every iterate under that bound. -/
theorem bounded_of_steps {x : ℕ → ℕ} {C : ℕ} (h : ∀ j, Step C (x j) (x (j+1))) :
    ∀ k j, collatzStep^[k] (x j) ≤ C := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j
    obtain ⟨n, hn, e, b⟩ := h j
    by_cases hk : k ≤ n
    · exact b k hk
    · have hk' : k = (k - n) + n := by omega
      rw [hk', Function.iterate_add_apply, e]
      exact ih (k - n) (by omega) (j+1)

theorem Reaches.trans {x y z : ℕ} (h : Reaches x y) (g : Reaches y z) : Reaches x z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

/-- The companion map. -/
def L (x : ℕ) : ℕ := (x - 16) / 3

theorem Block.mod3 {x y : ℕ} (h : Block x y) : y % 3 = 1 := by
  rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

/-- At a boundary (an image that starts another block), the companion follows `101` or `110011`. -/
theorem transfer {x y : ℕ} (hx : x % 3 = 1) (h : Block x y) :
    U' (L x) (L y) ∨ V' (L x) (L y) := by
  have hy := h.mod3
  unfold L
  rcases h with ⟨a, e⟩ | ⟨a, e⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩

theorem transfer_reaches {x y : ℕ} (hx : x % 3 = 1) (h : Block x y) : Reaches (L x) (L y) := by
  rcases transfer hx h with g | g
  · exact g.reaches
  · exact g.reaches

/-- If a start has a `U`/`V` path, the smaller start `L x₁` bounds it. -/
theorem bounded_of_companion {m : ℕ} {x : ℕ → ℕ} (h0 : x 0 = m) (g : ∀ j, Block (x j) (x (j+1)))
    (hz : HasBound (L (x 1))) : HasBound m := by
  obtain ⟨M, hM⟩ := hz
  have reach : ∀ j, Reaches (L (x 1)) (L (x (j+1))) := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih => exact ih.trans (transfer_reaches (g j).mod3 (g (j+1)))
  have small : ∀ j, x (j+1) ≤ 3 * M + 18 := by
    intro j
    obtain ⟨k, hk⟩ := reach j
    have h1 := hM k
    rw [hk] at h1
    have h2 := (g j).mod3
    have h3 : 16 ≤ x (j+1) := by
      rcases g (j+1) with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
    unfold L at h1
    omega
  have steps : ∀ j, Step (6 * (3 * M + 18) + 7) (x (j+1)) (x (j+1+1)) := by
    intro j
    exact (g (j+1)).step.mono (by have := small j; omega)
  have hb := bounded_of_steps (x := fun j => x (j+1)) steps
  obtain ⟨n, hn, e, b⟩ := (g 0).step
  refine ⟨6 * m + 7 + (6 * (3 * M + 18) + 7), fun k => ?_⟩
  by_cases hk : k ≤ n
  · have := b k hk
    rw [h0] at this
    omega
  · have hk' : k = (k - n) + n := by omega
    rw [hk', Function.iterate_add_apply, ← h0, e]
    exact le_trans (hb (k - n) 0) (by omega)

/-- The entry point: `L x₁` is positive and strictly below the start. -/
theorem entry {m : ℕ} {x : ℕ → ℕ} (h0 : x 0 = m) (g : ∀ j, Block (x j) (x (j+1))) :
    0 < L (x 1) ∧ L (x 1) < m := by
  subst h0
  have h2 : x 1 % 3 = 1 := (g 0).mod3
  have g0 : Block (x 0) (x 1) := g 0
  have g1 : Block (x 1) (x 2) := g 1
  unfold L
  rcases g0 with ⟨a, e⟩ | ⟨a, e⟩ <;> rcases g1 with ⟨b, f⟩ | ⟨b, f⟩ <;> constructor <;> omega

/-- A least start with an unbounded orbit has no parity word in `{110, 101110}^ω`. -/
theorem must_exit {m : ℕ} (below : ∀ z, 0 < z → z < m → HasBound z) (h : Path m) :
    HasBound m := by
  obtain ⟨x, h0, g⟩ := h
  obtain ⟨p, l⟩ := entry h0 g
  exact bounded_of_companion h0 g (below _ p l)

/-- Boundedness only has to be shown for the starts without such a path. -/
theorem noDivergentOrbit_iff :
    NoDivergentOrbit ↔ ∀ m, 0 < m → ¬ Path m → HasBound m := by
  constructor
  · exact fun h m p _ => h m p
  intro h m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p
    by_cases hp : Path m
    · exact must_exit (fun z a b => ih z b a) hp
    · exact h m p hp

end CollatzConjecture.CompanionThird
