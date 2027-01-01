set_option maxRecDepth 10000
/- Descent bridge for shortcut-invariant predicates.

Catalogue assembly (MixedCatalogueBridge and friends) pays every
residue class outright.  The other assembly shape in the current
Unified/Guarded work is transport: a parameter is not paid
directly, but its comparison `Q` is reduced to the comparison at
a strictly smaller parameter -- a cheaper issuer, a Below merge,
or a helper already handled -- and the unpaid residue is chased
down a well-founded measure until it reaches a paid base.  This
file is that interface, standalone:

* `q_of_measure_descent`: if every parameter `u` of a family `f`
  is either `Paid` (arrival / merged / helper, as in
  MixedCatalogueBridge) or reduces to some `v` with
  `mu v < mu u` whose comparison implies `u`'s, then `Q` holds
  for every parameter.  No base case needs to be named: at
  minimal measure the reduction alternative is impossible, so
  those parameters must be paid.
* `q_of_descent`: the same with the parameter itself as measure.
* Guarded (`B = 82 + 576 * u`) and affine Unified-style row
  (`B = base + step * n`) specializations.
* `q_of_finite_and_tail` and its Guarded/affine forms: a finite
  initial segment checked directly (the fixed-`j` slices and
  finite merger checks are inputs of this shape) plus a paid
  tail assemble to the whole family; the split point is explicit.

Explicit `(hinv : ∀ n, P n ↔ P (T n))` binder per theorem, no
`variable (inv ...)`.  This is an assembly/interface lemma only:
it exhibits no payment, no reduction, and no measure for any
concrete parameter, pays no residue class, does not prove
Guarded 40/40 or Unified 40/40, discharges neither callback,
and does not prove Collatz.  Mixed-mode catalogue assembly is
MixedCatalogueBridge (n-4a3c87496e); refinement, overlap
counting, and the coprime dyadic/ternary interface are
RefinementBridge, OverlapBridge, and CrtBridge. -/

namespace DescentBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`:
arrival (both arms reach 1), merged (arms meet at equal clock),
helper (some `H` whose orbit meets both arms). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Meeting values agree. -/
theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := (p_iter hinv a x).symm
  have hy : P y ↔ P (iter c y) := (p_iter hinv c y).symm
  rw [h] at hx
  exact hx.trans hy.symm

/-- Any one payment mode gives the comparison. -/
theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat}
    (h : Paid B) : Q P B := by
  unfold Q
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ |
    ⟨H, a, c, b, d, ha, hb⟩
  · exact (p_agree_of_meet hinv (x := B) (y := 1)
        (a := a) (c := 0) ha).trans
      (p_agree_of_meet hinv (x := 9 * B - 1) (y := 1)
        (a := b) (c := 0) hb).symm
  · exact p_agree_of_meet hinv hk
  · exact (p_agree_of_meet hinv ha).trans
      (p_agree_of_meet hinv hb).symm

/-- Measure descent assembly.  Every parameter is paid outright
or reduces to a parameter of strictly smaller measure whose
comparison implies its own; then every parameter's comparison
holds.  Parameters of minimal measure cannot reduce, so the
hypothesis forces them to be paid -- the base case is implicit. -/
theorem q_of_measure_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f mu : Nat → Nat}
    (h : ∀ u : Nat, Paid (f u) ∨
      ∃ v : Nat, mu v < mu u ∧ (Q P (f v) → Q P (f u))) :
    ∀ u : Nat, Q P (f u) := by
  have key : ∀ k u : Nat, mu u ≤ k → Q P (f u) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rcases h u with hp | ⟨v, hv, _⟩
      · exact q_of_paid hinv hp
      · omega
    | succ k ih =>
      intro u hu
      rcases h u with hp | ⟨v, hv, hstep⟩
      · exact q_of_paid hinv hp
      · exact hstep (ih v (by omega))
  intro u
  exact key (mu u) u (Nat.le_refl _)

/-- Descent assembly with the parameter itself as the measure:
every parameter is paid or reduces to a strictly smaller
parameter whose comparison implies its own. -/
theorem q_of_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat}
    (h : ∀ u : Nat, Paid (f u) ∨
      ∃ v : Nat, v < u ∧ (Q P (f v) → Q P (f u))) :
    ∀ u : Nat, Q P (f u) :=
  q_of_measure_descent hinv (mu := fun u => u) h

/-- Guarded form: descent on the Guarded parameter `u`,
`B = 82 + 576 * u`. -/
theorem q_guarded_of_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (h : ∀ u : Nat, Paid (82 + 576 * u) ∨
      ∃ v : Nat, v < u ∧
        (Q P (82 + 576 * v) → Q P (82 + 576 * u))) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_descent hinv h

/-- Affine-row form (Unified-style): descent on the row
parameter `n`, `B = base + step * n`. -/
theorem q_affine_of_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step : Nat}
    (h : ∀ n : Nat, Paid (base + step * n) ∨
      ∃ m : Nat, m < n ∧
        (Q P (base + step * m) → Q P (base + step * n))) :
    ∀ n : Nat, Q P (base + step * n) :=
  q_of_descent hinv h

/-- Guarded measure-descent form, for reductions that lower a
price/height measure rather than the parameter itself. -/
theorem q_guarded_of_measure_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {mu : Nat → Nat}
    (h : ∀ u : Nat, Paid (82 + 576 * u) ∨
      ∃ v : Nat, mu v < mu u ∧
        (Q P (82 + 576 * v) → Q P (82 + 576 * u))) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_measure_descent hinv h

/-- Finite initial segment plus paid tail: parameters below the
explicit split `N` paid by direct check, parameters from `N`
on paid by catalogue, assemble to the whole family. -/
theorem q_of_finite_and_tail {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat} {N : Nat}
    (hfin : ∀ u : Nat, u < N → Paid (f u))
    (htail : ∀ u : Nat, N ≤ u → Paid (f u)) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  by_cases hu : u < N
  · exact q_of_paid hinv (hfin u hu)
  · exact q_of_paid hinv (htail u (by omega))

/-- Guarded finite-plus-tail form. -/
theorem q_guarded_of_finite_and_tail {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {N : Nat}
    (hfin : ∀ u : Nat, u < N → Paid (82 + 576 * u))
    (htail : ∀ u : Nat, N ≤ u → Paid (82 + 576 * u)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_finite_and_tail hinv hfin htail

/-- Affine-row finite-plus-tail form. -/
theorem q_affine_of_finite_and_tail {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step N : Nat}
    (hfin : ∀ n : Nat, n < N → Paid (base + step * n))
    (htail : ∀ n : Nat, N ≤ n → Paid (base + step * n)) :
    ∀ n : Nat, Q P (base + step * n) :=
  q_of_finite_and_tail hinv hfin htail

/-- Descent where the reduction lands on a paid parameter
directly (one-step transport to the catalogue): if every
parameter is paid or reduces in comparison to a paid parameter
of smaller measure, the whole family holds.  This is the
one-step corollary of `q_of_measure_descent`; iterated
transport is the general form above. -/
theorem q_of_descent_to_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f mu : Nat → Nat}
    (h : ∀ u : Nat, Paid (f u) ∨
      ∃ v : Nat, mu v < mu u ∧ Paid (f v) ∧
        (Q P (f v) → Q P (f u))) :
    ∀ u : Nat, Q P (f u) := by
  apply q_of_measure_descent hinv
  intro u
  rcases h u with hp | ⟨v, hv, _, hstep⟩
  · exact Or.inl hp
  · exact Or.inr ⟨v, hv, hstep⟩

end DescentBridge
