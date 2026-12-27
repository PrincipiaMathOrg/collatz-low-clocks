set_option maxRecDepth 10000
/- Catalogue-cover bridge for shortcut-invariant predicates.

Assembly interface behind residue-class catalogues for the Guarded
Height-1 family `B = 82 + 576 * u` (and affine Unified-style rows
`B = base + step * n`): if every residue class modulo some `M` is
paid -- here in the concrete form that both arms `B` and `9 * B - 1`
reach `1` under the shortcut step -- then every shortcut-invariant
predicate `P` (explicit `hinv` binder, no `variable (inv ...)`)
agrees on the two arms for every parameter.  Also: a finite list of
residue classes (mixed moduli, as in dyadic/ternary catalogues)
covering every parameter assembles the same way, and an
`M`-periodic comparison needs only its `M` representatives checked.

This is an assembly/interface lemma only.  It exhibits no helpers,
pays no residue class, does not prove Guarded 40/40 or Unified
40/40, discharges neither callback, and does not prove Collatz.
The arrival-to-agreement step abstracts the fixed-`j` Guarded slices
(source table n-9e1770b73d) and ArrivalParityBridge. -/

namespace CatalogueCoverBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Arms that both reach `1` agree on every shortcut-invariant
predicate. -/
theorem q_of_arrivals {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B a b : Nat}
    (hx : iter a B = 1) (hy : iter b (9 * B - 1) = 1) :
    Q P B := by
  unfold Q
  have h1 : P B ↔ P 1 := by
    have h := (p_iter hinv a B).symm
    rw [hx] at h; exact h
  have h2 : P (9 * B - 1) ↔ P 1 := by
    have h := (p_iter hinv b (9 * B - 1)).symm
    rw [hy] at h; exact h
  exact h1.trans h2.symm

/-- Residue cover, Guarded form: if for every residue `r < M` and
every `u ≡ r (mod M)` both arms of `B = 82 + 576 * u` reach `1`,
then `Q` holds for every `u`. -/
theorem q_guarded_of_residue_arrivals {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      ∃ a b : Nat,
        iter a (82 + 576 * u) = 1 ∧
        iter b (9 * (82 + 576 * u) - 1) = 1) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  obtain ⟨a, b, hx, hy⟩ :=
    hclass (u % M) (Nat.mod_lt u hM) u rfl
  exact q_of_arrivals hinv hx hy

/-- Residue cover, affine-row form (Unified-style rows
`B = base + step * n`). -/
theorem q_affine_of_residue_arrivals {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M base step : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ n : Nat, n % M = r →
      ∃ a b : Nat,
        iter a (base + step * n) = 1 ∧
        iter b (9 * (base + step * n) - 1) = 1) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  obtain ⟨a, b, hx, hy⟩ :=
    hclass (n % M) (Nat.mod_lt n hM) n rfl
  exact q_of_arrivals hinv hx hy

/-- Guarded 40 specialization: the 40 residue classes modulo 40
assemble to the whole Guarded family.  (Paying the 40 classes is
exactly the remaining work; this lemma does not pay any of them.) -/
theorem q_guarded40_of_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hclass : ∀ r : Nat, r < 40 → ∀ u : Nat, u % 40 = r →
      ∃ a b : Nat,
        iter a (82 + 576 * u) = 1 ∧
        iter b (9 * (82 + 576 * u) - 1) = 1) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_residue_arrivals hinv (by omega) hclass

/-- Finite mixed-modulus catalogue cover: a list of residue classes
`(r, M)` (dyadic, ternary, or mixed), each paid in the arrival
sense, covering every parameter `u`, assembles to `Q` for all `u`
in the Guarded family. -/
theorem q_guarded_of_list_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {classes : List (Nat × Nat)}
    (hpaid : ∀ c ∈ classes, ∀ u : Nat, u % c.2 = c.1 →
      ∃ a b : Nat,
        iter a (82 + 576 * u) = 1 ∧
        iter b (9 * (82 + 576 * u) - 1) = 1)
    (hcover : ∀ u : Nat, ∃ c ∈ classes, u % c.2 = c.1) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  obtain ⟨c, hc, hu⟩ := hcover u
  obtain ⟨a, b, hx, hy⟩ := hpaid c hc u hu
  exact q_of_arrivals hinv hx hy

/-- Two-part cover: `Q` on a set of parameters and on its complement
assembles to `Q` everywhere.  (The catalogue-plus-residual shape:
paid classes plus a separately handled residual.) -/
theorem q_of_two_part_cover {P : Nat → Prop} {A : Nat → Prop}
    (hA : ∀ u : Nat, A u → Q P (82 + 576 * u))
    (hnotA : ∀ u : Nat, ¬ A u → Q P (82 + 576 * u)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  by_cases h : A u
  · exact hA u h
  · exact hnotA u h

/-- Periodic reduction: an `M`-periodic comparison (in the parameter
`u`) needs only its `M` representatives `r < M` checked. -/
theorem q_of_periodic_representatives {P : Nat → Prop} {M : Nat}
    (hM : 0 < M)
    (hper : ∀ u : Nat,
      Q P (82 + 576 * (u + M)) ↔ Q P (82 + 576 * u))
    (hreps : ∀ r : Nat, r < M → Q P (82 + 576 * r)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  have key : ∀ q r : Nat, Q P (82 + 576 * (r + M * q)) ↔
      Q P (82 + 576 * r) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        have e : r + M * (q + 1) = (r + M * q) + M := by
          rw [Nat.mul_succ]; omega
        rw [e]
        exact (hper (r + M * q)).trans (ih r)
  have hdecomp : u = u % M + M * (u / M) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod u M).symm
  rw [hdecomp]
  exact (key (u / M) (u % M)).mpr
    (hreps (u % M) (Nat.mod_lt u hM))

end CatalogueCoverBridge
