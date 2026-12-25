set_option maxRecDepth 10000
/- Mixed-catalogue bridge for shortcut-invariant predicates.

Catalogue assembly when different residue classes are paid by
different mechanisms, as in the current Unified/Guarded work:
dyadic classes by equal-clock merger of the two arms, ternary
classes by a Bottom helper meeting both arms, and fixed-parameter
slices by both arms arriving at 1.  `Paid B` is the disjunction of
those three payment modes (plus the unequal-clock meeting they
feed into).  If every residue class modulo some `M` -- or every
class in a finite mixed-modulus list covering all parameters --
is `Paid`, in whichever mode, then every shortcut-invariant
predicate `P` (explicit `hinv` binder, no `variable (inv ...)`)
agrees on `B` and `9 * B - 1` for every parameter, for the Guarded
family `B = 82 + 576 * u` and for affine Unified-style rows
`B = base + step * n`.

This is an assembly/interface lemma only.  It exhibits no payment
for any class, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and does
not prove Collatz.  Arrival-only assembly is CatalogueCoverBridge
and helper-only assembly is HelperCatalogueBridge; this file is
the mixed-mode assembly between them.  The fixed-`j` Guarded
slices (source table n-9e1770b73d) and the Unified merged/ternary
classes are the concrete inputs such a catalogue would assemble. -/

namespace MixedCatalogueBridge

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

/-- Mode constructors, so catalogue entries can be recorded in
whichever mode they were proved. -/
theorem paid_of_arrival {B a b : Nat}
    (ha : iter a B = 1) (hb : iter b (9 * B - 1) = 1) :
    Paid B :=
  Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem paid_of_merged {B k : Nat}
    (hk : iter k B = iter k (9 * B - 1)) : Paid B :=
  Or.inr (Or.inl ⟨k, hk⟩)

theorem paid_of_helper {B H a c b d : Nat}
    (ha : iter a B = iter c H)
    (hb : iter b (9 * B - 1) = iter d H) : Paid B :=
  Or.inr (Or.inr ⟨H, a, c, b, d, ha, hb⟩)

/-- Residue mixed catalogue, Guarded form. -/
theorem q_guarded_of_residue_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      Paid (82 + 576 * u)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  exact q_of_paid hinv
    (hclass (u % M) (Nat.mod_lt u hM) u rfl)

/-- Residue mixed catalogue, affine-row form (Unified-style). -/
theorem q_affine_of_residue_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M base step : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ n : Nat, n % M = r →
      Paid (base + step * n)) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  exact q_of_paid hinv
    (hclass (n % M) (Nat.mod_lt n hM) n rfl)

/-- Guarded 40 specialization: the 40 classes modulo 40, each
paid in any mode, assemble to the whole Guarded family.
(Paying those classes is exactly the remaining work.) -/
theorem q_guarded40_of_paid_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hclass : ∀ r : Nat, r < 40 → ∀ u : Nat, u % 40 = r →
      Paid (82 + 576 * u)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_residue_paid hinv (by omega) hclass

/-- Finite mixed-modulus mixed-mode catalogue: a list of residue
classes `(r, M)` (dyadic, ternary, or mixed), each `Paid` in
some mode, covering every parameter, assembles to `Q` for all
`u` in the Guarded family. -/
theorem q_guarded_of_paid_list_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {classes : List (Nat × Nat)}
    (hpaid : ∀ c ∈ classes, ∀ u : Nat, u % c.2 = c.1 →
      Paid (82 + 576 * u))
    (hcover : ∀ u : Nat, ∃ c ∈ classes, u % c.2 = c.1) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  obtain ⟨c, hc, hu⟩ := hcover u
  exact q_of_paid hinv (hpaid c hc u hu)

/-- Same finite list cover for an affine Unified-style row. -/
theorem q_affine_of_paid_list_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step : Nat}
    {classes : List (Nat × Nat)}
    (hpaid : ∀ c ∈ classes, ∀ n : Nat, n % c.2 = c.1 →
      Paid (base + step * n))
    (hcover : ∀ n : Nat, ∃ c ∈ classes, n % c.2 = c.1) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  obtain ⟨c, hc, hn⟩ := hcover n
  exact q_of_paid hinv (hpaid c hc n hn)

/-- Two-part mixed catalogue: a paid list cover plus a paid
residual predicate covering whatever the list misses. -/
theorem q_guarded_of_list_cover_and_residual {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {classes : List (Nat × Nat)} {Residual : Nat → Prop}
    (hpaid : ∀ c ∈ classes, ∀ u : Nat, u % c.2 = c.1 →
      Paid (82 + 576 * u))
    (hres : ∀ u : Nat, Residual u → Paid (82 + 576 * u))
    (hcover : ∀ u : Nat,
      (∃ c ∈ classes, u % c.2 = c.1) ∨ Residual u) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  rcases hcover u with ⟨c, hc, hu⟩ | hr
  · exact q_of_paid hinv (hpaid c hc u hu)
  · exact q_of_paid hinv (hres u hr)

end MixedCatalogueBridge

#print axioms MixedCatalogueBridge.q_of_paid
#print axioms MixedCatalogueBridge.q_guarded_of_paid_list_cover
#print axioms MixedCatalogueBridge.q_affine_of_paid_list_cover
