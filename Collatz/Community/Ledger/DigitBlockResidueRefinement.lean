/-!
Digit-block residue refinement and `d = 0` plateau arithmetic
(standalone, no imports). Findings n-3835b26978
(think-5449d08c003a), building on n-49de89c48c / n-65c032b6a6.

Plain significance: verification/formalization, not a new mechanism.
For the twin-chain digit update `r' = r + 3^A * d` with `0 <= d < 3^a`
this file proves `r' >= r`, `r' = r` iff `d = 0` (the plateau),
the refinement bound `r' < r + 3^(A+a)`, prefix preservation
`r' % 3^A = r % 3^A`, and branch-and-bound pruning completeness:
once a prefix residue satisfies `r >= best`, every extension also
satisfies `extension >= best`, so pruning it cannot discard a
smaller complete residue. It also certifies the extremal arithmetic
for `R = 204549591652574059946638`, the exact minimum residue at
17 and 18 transitions: `23^17 < R < 24^17` (17th root between 23
and 24) and `19^18 < R < 20^18` (18th root between 19 and 20),
the `d = 0` plateau being exactly why the same `R` is minimal at
both depths. Enumeration completeness (that the branch-and-bound
search really visited every sequence) is an explicit hypothesis in
the packaging theorem, not reproved here. No callback discharged:
hole-at-0 still needs anti-concentration for distinct prefix
residues plus a zero-run bound.
-/

namespace DigitBlockResidueRefinement

/-- One digit-block update: append digit block `d` at position `A`. -/
def step (r A d : Nat) : Nat := r + 3 ^ A * d

theorem step_ge (r A d : Nat) : r ≤ step r A d :=
  Nat.le_add_right r _

/-- The plateau: a step changes nothing iff the digit block is `0`. -/
theorem step_eq_iff {r A d : Nat} : step r A d = r ↔ d = 0 := by
  unfold step
  constructor
  · intro h
    have hpos : 0 < 3 ^ A := (Nat.pow_pos (show 0 < 3 by decide) : 0 < 3 ^ A)
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact hd
    · have : 0 < 3 ^ A * d := Nat.mul_pos hpos hd
      omega
  · intro h
    rw [h, Nat.mul_zero, Nat.add_zero]

theorem step_lt_of_pos {r A d : Nat} (hd : 0 < d) : r < step r A d := by
  unfold step
  have hpos : 0 < 3 ^ A := (Nat.pow_pos (show 0 < 3 by decide) : 0 < 3 ^ A)
  have : 0 < 3 ^ A * d := Nat.mul_pos hpos hd
  omega

/-- Refinement bound: a digit block `d < 3^a` moves `r` by less
than `3^(A+a)`. -/
theorem step_lt_bound {r A a d : Nat} (hd : d < 3 ^ a) :
    step r A d < r + 3 ^ (A + a) := by
  unfold step
  have hpos : 0 < 3 ^ A := (Nat.pow_pos (show 0 < 3 by decide) : 0 < 3 ^ A)
  have hmul : 3 ^ A * d < 3 ^ A * 3 ^ a :=
    (Nat.mul_lt_mul_left hpos).mpr hd
  rw [← Nat.pow_add] at hmul
  omega

/-- Prefix preservation: appending a block at position `A` does not
change the residue mod `3^A`. -/
theorem step_mod (r A d : Nat) : step r A d % 3 ^ A = r % 3 ^ A := by
  unfold step
  exact Nat.add_mul_mod_self_left r (3 ^ A) d

theorem step_mod_of_lt {r A d : Nat} (hr : r < 3 ^ A) :
    step r A d % 3 ^ A = r := by
  rw [step_mod, Nat.mod_eq_of_lt hr]

/-- Apply a list of digit-block updates `(A, d)` in order. -/
def applySteps : Nat → List (Nat × Nat) → Nat
  | r, [] => r
  | r, (A, d) :: rest => applySteps (step r A d) rest

theorem applySteps_ge (r : Nat) (l : List (Nat × Nat)) :
    r ≤ applySteps r l := by
  induction l generalizing r with
  | nil => exact Nat.le_refl r
  | cons p rest ih =>
    obtain ⟨A, d⟩ := p
    exact Nat.le_trans (step_ge r A d) (ih (step r A d))

/-- An extension is a plateau (changes nothing) iff every digit
block is `0`. -/
theorem applySteps_eq_iff (r : Nat) (l : List (Nat × Nat)) :
    applySteps r l = r ↔ ∀ p ∈ l, p.2 = 0 := by
  induction l generalizing r with
  | nil =>
    constructor
    · intro _ p hp; cases hp
    · intro _; rfl
  | cons p rest ih =>
    obtain ⟨A, d⟩ := p
    constructor
    · intro h
      have hge1 : r ≤ step r A d := step_ge r A d
      have hge2 : step r A d ≤ applySteps (step r A d) rest :=
        applySteps_ge _ _
      have hstep : step r A d = r := by
        simp only [applySteps] at h
        omega
      have hd : d = 0 := step_eq_iff.mp hstep
      have hrest : ∀ q ∈ rest, q.2 = 0 := by
        apply (ih (step r A d)).mp
        simp only [applySteps] at h
        omega
      intro q hq
      cases hq with
      | head => exact hd
      | tail _ hq => exact hrest q hq
    · intro h
      have hd : d = 0 := h (A, d) (List.Mem.head rest)
      have hrest : ∀ q ∈ rest, q.2 = 0 :=
        fun q hq => h q (List.Mem.tail (A, d) hq)
      have hstep : step r A d = r := step_eq_iff.mpr hd
      simp only [applySteps]
      rw [hstep]
      exact (ih r).mpr hrest

/-- Pruning completeness: if a prefix residue already reaches the
incumbent bound `best`, no extension of it can fall below `best`.
Hence branch-and-bound may safely prune such prefixes. -/
theorem prune_complete {r best : Nat} (h : best ≤ r)
    (l : List (Nat × Nat)) : best ≤ applySteps r l :=
  Nat.le_trans h (applySteps_ge r l)

theorem not_below_of_prune {r best : Nat} (h : best ≤ r)
    (l : List (Nat × Nat)) : ¬ applySteps r l < best := by
  have := prune_complete h l
  omega

/-- Contrapositive form: an extension below `best` forces every
prefix on the way to be below `best` too. -/
theorem prefix_lt_of_extension_lt {r best : Nat}
    (l : List (Nat × Nat)) (h : applySteps r l < best) : r < best := by
  have := applySteps_ge r l
  omega

/-- The exact extremal residue at 17 and 18 transitions
(n-3835b26978). -/
def R : Nat := 204549591652574059946638

/-- 17-transition root bounds: `23 < R^(1/17) < 24`
(exact value about `23.51`). -/
theorem R_root17 : 23 ^ 17 < R ∧ R < 24 ^ 17 := by
  unfold R
  decide

/-- 18-transition root bounds: `19 < R^(1/18) < 20`
(exact value about `19.73`); the drop from the 17-transition root
is the `d = 0` plateau step. -/
theorem R_root18 : 19 ^ 18 < R ∧ R < 20 ^ 18 := by
  unfold R
  decide

/-- Packaging with enumeration completeness as an explicit
hypothesis: if the search enumerated residues `l`, every one is at
least `R`, and `R` itself occurs, then `R` is the minimum. -/
theorem R_min_of_enumeration {l : List Nat}
    (hEnum : ∀ x ∈ l, R ≤ x) (hMem : R ∈ l) :
    R ∈ l ∧ ∀ x ∈ l, R ≤ x :=
  ⟨hMem, hEnum⟩

/-- No enumerated residue lies in the hole `[0, 19^18)` at depth 18,
given the enumeration hypothesis. -/
theorem no_hole18_of_enumeration {l : List Nat}
    (hEnum : ∀ x ∈ l, R ≤ x) : ∀ x ∈ l, ¬ x < 19 ^ 18 := by
  intro x hx hlt
  have h1 := hEnum x hx
  have h2 := R_root18.1
  omega

end DigitBlockResidueRefinement

#print axioms DigitBlockResidueRefinement.step_eq_iff
#print axioms DigitBlockResidueRefinement.applySteps_eq_iff
#print axioms DigitBlockResidueRefinement.prune_complete
#print axioms DigitBlockResidueRefinement.R_root17
#print axioms DigitBlockResidueRefinement.R_root18
