set_option maxRecDepth 10000
/- Common-rank bridge for shortcut-invariant predicates.

The campaign needs both remaining callbacks at one common rank:
one invariant predicate `P`, one comparison `Q P B := P B ↔
P (9 * B - 1)`, discharged simultaneously for two buyer families
(the Guarded family `B = 82 + 576 * u` and an affine Unified-style
row `B = base + step * n`, standing in for the second callback
family).  The earlier bridges assemble one family at a time:
MixedCatalogueBridge pays residue classes of a single family,
DescentBridge chases reductions inside a single family.  This
file is the two-family interface, standalone:

* `BothQ P f g`: the comparison for every parameter of both
  families, at the same `P` and the same invariance hypothesis.
* `q_both_of_paid`: both families paid outright (arrival /
  merged / helper, as in MixedCatalogueBridge) give `BothQ`.
* `q_both_of_joint_descent`: reductions may switch families.
  Each parameter of either family is paid, or reduces -- within
  its own family or across to the other family -- to a parameter
  of strictly smaller measure (one measure per family, compared
  across families) whose comparison implies its own.  A single
  induction on the measure bound discharges both families at
  once; minimal-measure parameters cannot reduce, so they must
  be paid, and no base case needs naming.
* `q_both_of_residue_paid`: Guarded residue catalogue modulo `M`
  plus affine-row residue catalogue modulo `N` assemble to
  `BothQ`; `q_guarded40_and_affine_of_classes` is the 40-class
  Guarded specialization.
* `q_both_of_list_covers`: finite mixed-modulus list covers for
  both families assemble to `BothQ`.
* `q_both_of_catalogue_and_cross_descent`: one family paid by
  residue catalogue, the other paid or reducing either to a
  smaller parameter of itself or across into the catalogued
  family (cross reductions need no measure decrease, since the
  catalogued family is already discharged outright).
* Projections and symmetry of `BothQ`.

Explicit `(hinv : ∀ n, P n ↔ P (T n))` binder per theorem, no
`variable (inv ...)`.  This is an assembly/interface lemma only:
it exhibits no payment, catalogue, measure, or reduction for any
concrete parameter, pays no residue class, does not prove
Guarded 40/40 or Unified 40/40, discharges neither callback,
and does not prove Collatz.  Single-family mixed-mode assembly
is MixedCatalogueBridge (n-4a3c87496e); single-family descent is
DescentBridge (n-cc4b753858); refinement, overlap counting, and
the coprime dyadic/ternary interface are RefinementBridge,
OverlapBridge, and CrtBridge. -/

namespace CommonRankBridge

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

/-- Both callbacks at one common rank: the comparison for every
parameter of family `f` and every parameter of family `g`, for
the same invariant predicate `P`. -/
def BothQ (P : Nat → Prop) (f g : Nat → Nat) : Prop :=
  (∀ u : Nat, Q P (f u)) ∧ (∀ v : Nat, Q P (g v))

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

/-- Both families paid outright give both comparisons at the
common rank. -/
theorem q_both_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f g : Nat → Nat}
    (hf : ∀ u : Nat, Paid (f u))
    (hg : ∀ v : Nat, Paid (g v)) :
    BothQ P f g :=
  ⟨fun u => q_of_paid hinv (hf u),
   fun v => q_of_paid hinv (hg v)⟩

/-- Joint descent across two families.  Each parameter of either
family is paid, or reduces -- within its family or across to the
other family -- to a parameter of strictly smaller measure
whose comparison implies its own.  One induction on the measure
bound discharges both families simultaneously; parameters of
minimal measure cannot reduce, so the hypothesis forces them
paid and no base case needs naming. -/
theorem q_both_of_joint_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f g muf mug : Nat → Nat}
    (hf : ∀ u : Nat, Paid (f u) ∨
      (∃ v : Nat, muf v < muf u ∧ (Q P (f v) → Q P (f u))) ∨
      (∃ v : Nat, mug v < muf u ∧ (Q P (g v) → Q P (f u))))
    (hg : ∀ v : Nat, Paid (g v) ∨
      (∃ u : Nat, mug u < mug v ∧ (Q P (g u) → Q P (g v))) ∨
      (∃ u : Nat, muf u < mug v ∧ (Q P (f u) → Q P (g v)))) :
    BothQ P f g := by
  have key : ∀ k : Nat,
      (∀ u : Nat, muf u ≤ k → Q P (f u)) ∧
      (∀ v : Nat, mug v ≤ k → Q P (g v)) := by
    intro k
    induction k with
    | zero =>
      constructor
      · intro u hu
        rcases hf u with hp | ⟨v, hv, _⟩ | ⟨v, hv, _⟩
        · exact q_of_paid hinv hp
        · omega
        · omega
      · intro v hv
        rcases hg v with hp | ⟨u, hu, _⟩ | ⟨u, hu, _⟩
        · exact q_of_paid hinv hp
        · omega
        · omega
    | succ k ih =>
      constructor
      · intro u hu
        rcases hf u with hp | ⟨v, hv, hstep⟩ | ⟨v, hv, hstep⟩
        · exact q_of_paid hinv hp
        · exact hstep (ih.1 v (by omega))
        · exact hstep (ih.2 v (by omega))
      · intro v hv
        rcases hg v with hp | ⟨u, hu, hstep⟩ | ⟨u, hu, hstep⟩
        · exact q_of_paid hinv hp
        · exact hstep (ih.2 u (by omega))
        · exact hstep (ih.1 u (by omega))
  exact ⟨fun u => (key (muf u)).1 u (Nat.le_refl _),
         fun v => (key (mug v)).2 v (Nat.le_refl _)⟩

/-- Joint descent with each parameter itself as its family's
measure: reductions, including cross-family ones, go to a
strictly smaller parameter index. -/
theorem q_both_of_joint_descent_param {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f g : Nat → Nat}
    (hf : ∀ u : Nat, Paid (f u) ∨
      (∃ v : Nat, v < u ∧ (Q P (f v) → Q P (f u))) ∨
      (∃ v : Nat, v < u ∧ (Q P (g v) → Q P (f u))))
    (hg : ∀ v : Nat, Paid (g v) ∨
      (∃ u : Nat, u < v ∧ (Q P (g u) → Q P (g v))) ∨
      (∃ u : Nat, u < v ∧ (Q P (f u) → Q P (g v)))) :
    BothQ P f g :=
  q_both_of_joint_descent hinv
    (muf := fun u => u) (mug := fun v => v) hf hg

/-- Residue catalogues for both families: Guarded classes modulo
`M` and affine-row classes modulo `N`, each paid in any mode,
assemble to both comparisons at the common rank. -/
theorem q_both_of_residue_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M N base step : Nat}
    (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      Paid (82 + 576 * u))
    (hg : ∀ r : Nat, r < N → ∀ n : Nat, n % N = r →
      Paid (base + step * n)) :
    BothQ P (fun u => 82 + 576 * u) (fun n => base + step * n) :=
  q_both_of_paid hinv
    (fun u => hf (u % M) (Nat.mod_lt u hM) u rfl)
    (fun n => hg (n % N) (Nat.mod_lt n hN) n rfl)

/-- Guarded 40 specialization: the 40 Guarded classes modulo 40
plus an affine-row catalogue modulo `N` assemble to both
comparisons.  (Paying those classes is exactly the remaining
work.) -/
theorem q_guarded40_and_affine_of_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {N base step : Nat}
    (hN : 0 < N)
    (hf : ∀ r : Nat, r < 40 → ∀ u : Nat, u % 40 = r →
      Paid (82 + 576 * u))
    (hg : ∀ r : Nat, r < N → ∀ n : Nat, n % N = r →
      Paid (base + step * n)) :
    BothQ P (fun u => 82 + 576 * u) (fun n => base + step * n) :=
  q_both_of_residue_paid hinv (by omega) hN hf hg

/-- Finite mixed-modulus list covers for both families assemble
to both comparisons at the common rank. -/
theorem q_both_of_list_covers {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step : Nat}
    {classesF classesG : List (Nat × Nat)}
    (hfpaid : ∀ c ∈ classesF, ∀ u : Nat, u % c.2 = c.1 →
      Paid (82 + 576 * u))
    (hfcover : ∀ u : Nat, ∃ c ∈ classesF, u % c.2 = c.1)
    (hgpaid : ∀ c ∈ classesG, ∀ n : Nat, n % c.2 = c.1 →
      Paid (base + step * n))
    (hgcover : ∀ n : Nat, ∃ c ∈ classesG, n % c.2 = c.1) :
    BothQ P (fun u => 82 + 576 * u) (fun n => base + step * n) := by
  constructor
  · intro u
    obtain ⟨c, hc, hu⟩ := hfcover u
    exact q_of_paid hinv (hfpaid c hc u hu)
  · intro n
    obtain ⟨c, hc, hn⟩ := hgcover n
    exact q_of_paid hinv (hgpaid c hc n hn)

/-- One family paid by residue catalogue, the other by descent
that may cross into the catalogued family.  Cross reductions
need no measure decrease: the catalogued family's comparisons
already hold outright, so only within-family reductions must
lower the measure. -/
theorem q_both_of_catalogue_and_cross_descent {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M base step : Nat}
    {mu : Nat → Nat} (hM : 0 < M)
    (hf : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      Paid (82 + 576 * u))
    (hg : ∀ n : Nat, Paid (base + step * n) ∨
      (∃ m : Nat, mu m < mu n ∧
        (Q P (base + step * m) → Q P (base + step * n))) ∨
      (∃ u : Nat,
        Q P (82 + 576 * u) → Q P (base + step * n))) :
    BothQ P (fun u => 82 + 576 * u) (fun n => base + step * n) := by
  have hfq : ∀ u : Nat, Q P (82 + 576 * u) := fun u =>
    q_of_paid hinv (hf (u % M) (Nat.mod_lt u hM) u rfl)
  refine ⟨hfq, ?_⟩
  have key : ∀ k n : Nat, mu n ≤ k → Q P (base + step * n) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      rcases hg n with hp | ⟨m, hm, _⟩ | ⟨u, hstep⟩
      · exact q_of_paid hinv hp
      · omega
      · exact hstep (hfq u)
    | succ k ih =>
      intro n hn
      rcases hg n with hp | ⟨m, hm, hstep⟩ | ⟨u, hstep⟩
      · exact q_of_paid hinv hp
      · exact hstep (ih m (by omega))
      · exact hstep (hfq u)
  intro n
  exact key (mu n) n (Nat.le_refl _)

/-- The first family's comparisons project out of `BothQ`. -/
theorem bothQ_fst {P : Nat → Prop} {f g : Nat → Nat}
    (h : BothQ P f g) : ∀ u : Nat, Q P (f u) := h.1

/-- The second family's comparisons project out of `BothQ`. -/
theorem bothQ_snd {P : Nat → Prop} {f g : Nat → Nat}
    (h : BothQ P f g) : ∀ v : Nat, Q P (g v) := h.2

/-- `BothQ` is symmetric in the two families: the common rank
does not privilege either callback. -/
theorem bothQ_symm {P : Nat → Prop} {f g : Nat → Nat}
    (h : BothQ P f g) : BothQ P g f :=
  ⟨h.2, h.1⟩

end CommonRankBridge
