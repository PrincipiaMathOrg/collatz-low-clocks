import Mathlib

/-!
# cap_x monotonicity in `o` (omin binary search)

Abstract finite arithmetic for the Gap46 DIO10 `cap_x` driver.
The cap sequence starts at `caps[j] = o` and iterates
`x ↦ floor(271x/100) + 79` up to index 46; the auxiliary sequence
iterates `u ↦ floor((271u+99)/100) + 2i`.  Both steps are monotone,
hence every iterate is monotone in the starting value, and a finite
maximum of monotone terms is monotone.  This pins the monotonicity
assumption used by the `omin` binary search.  Arithmetic only:
no census values are asserted and no Collatz claim is made.
-/

namespace CapXMonotonicity

/-- Cap step: `floor(271x/100) + 79` (natural division is floor). -/
def stepA (x : ℕ) : ℕ := 271 * x / 100 + 79

/-- Auxiliary step: `floor((271u+99)/100) + 2i`. -/
def stepB (i u : ℕ) : ℕ := (271 * u + 99) / 100 + 2 * i

theorem stepA_mono : Monotone stepA := by
  intro x y hxy
  unfold stepA
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 271 hxy)) 79

theorem stepB_mono (i : ℕ) : Monotone (stepB i) := by
  intro x y hxy
  unfold stepB
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 271 hxy) 99)) (2 * i)

/-- Iterating a monotone step preserves monotonicity in the start value. -/
theorem iterate_mono {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    Monotone fun o => f^[n] o := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
      intro x y hxy
      simp only [Function.iterate_add_apply, Function.iterate_one]
      exact ih (hf hxy)

theorem stepA_iterate_mono (n : ℕ) : Monotone fun o => stepA^[n] o :=
  iterate_mono stepA_mono n

theorem stepB_iterate_mono (i n : ℕ) : Monotone fun o => (stepB i)^[n] o :=
  iterate_mono (stepB_mono i) n

/-- `caps[46]` when `caps[j] = o`: iterate `stepA` exactly `46 - j` times. -/
def cap46 (j o : ℕ) : ℕ := stepA^[46 - j] o

theorem cap46_mono (j : ℕ) : Monotone (cap46 j) :=
  stepA_iterate_mono (46 - j)

/-- One auxiliary term `82 + floor(271 * u_m / 100)`, where `u_m` is the
`m`-fold `stepB i` iterate of a starting value `g o` that is itself
monotone in `o` (e.g. `g = id`, or a constant independent start). -/
def auxTerm (i m : ℕ) (g : ℕ → ℕ) (o : ℕ) : ℕ :=
  82 + 271 * (stepB i)^[m] (g o) / 100

theorem auxTerm_mono (i m : ℕ) {g : ℕ → ℕ} (hg : Monotone g) :
    Monotone (auxTerm i m g) := by
  intro x y hxy
  unfold auxTerm
  exact Nat.add_le_add_left
    (Nat.div_le_div_right
      (Nat.mul_le_mul_left 271 (stepB_iterate_mono i m (hg hxy)))) 82

/-- Finite maximum of a list of naturals, as a fold. -/
def listMax : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (listMax l)

/-- The `cap_x`-shaped value: `max caps[46] (max over m < N of aux terms)`,
with auxiliary start `g o` monotone in `o`. -/
def capX (j i N : ℕ) (g : ℕ → ℕ) (o : ℕ) : ℕ :=
  max (cap46 j o) (listMax ((List.range N).map fun m => auxTerm i m g o))

theorem listMax_map_mono {ι : Type} (l : List ι) {f : ι → ℕ → ℕ}
    (hf : ∀ a, Monotone (f a)) :
    Monotone fun o => listMax (l.map fun a => f a o) := by
  induction l with
  | nil => intro x y _; exact Nat.zero_le _
  | cons a l ih =>
      intro x y hxy
      simp only [List.map_cons, listMax]
      exact max_le_max (hf a hxy) (ih hxy)

/-- Main result: `capX j i N g` is nondecreasing in `o` for every
`j` (in particular each fixed `j ∈ [0,45]`), every `i`, `N`, and every
monotone auxiliary start `g`. -/
theorem capX_mono (j i N : ℕ) {g : ℕ → ℕ} (hg : Monotone g) :
    Monotone (capX j i N g) := by
  intro x y hxy
  unfold capX
  exact max_le_max (cap46_mono j hxy)
    (listMax_map_mono (List.range N) (fun m => auxTerm_mono i m hg) hxy)

/-- Specialisation with auxiliary start `u₀ = o`. -/
theorem capX_mono_id (j i N : ℕ) : Monotone (capX j i N id) :=
  capX_mono j i N monotone_id

/-- Specialisation with auxiliary start independent of `o`. -/
theorem capX_mono_const (j i N u₀ : ℕ) :
    Monotone (capX j i N (fun _ => u₀)) :=
  capX_mono j i N (monotone_const)

#print axioms capX_mono
#print axioms capX_mono_id

end CapXMonotonicity
