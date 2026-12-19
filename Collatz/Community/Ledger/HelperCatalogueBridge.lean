set_option maxRecDepth 10000
/- Helper-catalogue bridge for shortcut-invariant predicates.

Assembly interface behind helper-mediated residue catalogues for the
Guarded Height-1 family `B = 82 + 576 * u` (and affine Unified-style
rows `B = base + step * n`): a class is paid by a helper `H` when
each arm `B` and `9 * B - 1` meets the helper's orbit (some iterate
of the arm equals some iterate of `H`).  If every residue class
modulo some `M` -- or every class in a finite mixed-modulus list
covering all parameters -- is paid by such a helper, then every
shortcut-invariant predicate `P` (explicit `hinv` binder, no
`variable (inv ...)`) agrees on the two arms for every parameter.
Also: a two-helper chain variant, and a merger-below corollary when
the common meeting value is below the buyer.

This is an assembly/interface lemma only.  It exhibits no helpers,
pays no residue class, does not prove Guarded 40/40 or Unified
40/40, discharges neither callback, and does not prove Collatz.
Single-buyer helper transport is QHelperConnectivity; arrival-only
catalogue assembly is CatalogueCoverBridge; this file is the
per-class helper catalogue assembly between them.  The fixed-`j`
Guarded slices (source table n-9e1770b73d) are the concrete inputs
such a catalogue would assemble. -/

namespace HelperCatalogueBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- A helper `H` pays the buyer `B`: each arm meets `H`'s orbit. -/
def HelperPays (B H : Nat) : Prop :=
  (∃ a c : Nat, iter a B = iter c H) ∧
  (∃ b d : Nat, iter b (9 * B - 1) = iter d H)

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Meeting values agree: if iterates of `x` and `y` coincide, every
shortcut-invariant predicate agrees on `x` and `y`. -/
theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := (p_iter hinv a x).symm
  have hy : P y ↔ P (iter c y) := (p_iter hinv c y).symm
  rw [h] at hx
  exact hx.trans hy.symm

/-- One helper paying one buyer gives the comparison. -/
theorem q_of_helper_pays {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B H : Nat}
    (h : HelperPays B H) : Q P B := by
  obtain ⟨⟨a, c, ha⟩, ⟨b, d, hb⟩⟩ := h
  unfold Q
  exact (p_agree_of_meet hinv ha).trans
    (p_agree_of_meet hinv hb).symm

/-- Common-value form: both arms and the helper reach one value. -/
theorem q_of_helper_common {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B H v a b c : Nat}
    (ha : iter a B = v) (hb : iter b (9 * B - 1) = v)
    (hc : iter c H = v) : Q P B :=
  q_of_helper_pays hinv
    ⟨⟨a, c, by rw [ha, hc]⟩, ⟨b, c, by rw [hb, hc]⟩⟩

/-- Merger-below form: a helper meeting both arms at a value below
the buyer also gives a common value below `B` reached by both arms. -/
theorem q_and_merge_below_of_helper {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B H v a b c : Nat}
    (ha : iter a B = v) (hb : iter b (9 * B - 1) = v)
    (hc : iter c H = v) (hv : v < B) :
    Q P B ∧ ∃ w : Nat, w < B ∧
      (∃ a' : Nat, iter a' B = w) ∧
      (∃ b' : Nat, iter b' (9 * B - 1) = w) :=
  ⟨q_of_helper_common hinv ha hb hc, v, hv, ⟨a, ha⟩, ⟨b, hb⟩⟩

/-- Two-helper chain: `B` meets `H₁`, `H₁` meets `H₂`, and
`9 * B - 1` meets `H₂`. -/
theorem q_of_two_helper_chain {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B H₁ H₂ : Nat}
    (h₁ : ∃ a c : Nat, iter a B = iter c H₁)
    (h₂ : ∃ a c : Nat, iter a H₁ = iter c H₂)
    (h₃ : ∃ b d : Nat, iter b (9 * B - 1) = iter d H₂) :
    Q P B := by
  obtain ⟨a, c, ha⟩ := h₁
  obtain ⟨a', c', ha'⟩ := h₂
  obtain ⟨b, d, hb⟩ := h₃
  unfold Q
  exact ((p_agree_of_meet hinv ha).trans
    (p_agree_of_meet hinv ha')).trans
    (p_agree_of_meet hinv hb).symm

/-- Residue helper catalogue, Guarded form: if for every residue
`r < M` and every `u ≡ r (mod M)` some helper pays
`B = 82 + 576 * u`, then `Q` holds for every `u`. -/
theorem q_guarded_of_residue_helpers {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      ∃ H : Nat, HelperPays (82 + 576 * u) H) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  obtain ⟨H, hH⟩ := hclass (u % M) (Nat.mod_lt u hM) u rfl
  exact q_of_helper_pays hinv hH

/-- Residue helper catalogue, affine-row form (Unified-style rows
`B = base + step * n`), with an affine helper `H = hbase + hstep * n`
allowed to depend on the class. -/
theorem q_affine_of_residue_helpers {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M base step : Nat} (hM : 0 < M)
    (hclass : ∀ r : Nat, r < M → ∀ n : Nat, n % M = r →
      ∃ hbase hstep : Nat,
        HelperPays (base + step * n) (hbase + hstep * n)) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  obtain ⟨hbase, hstep, hH⟩ :=
    hclass (n % M) (Nat.mod_lt n hM) n rfl
  exact q_of_helper_pays hinv hH

/-- Guarded 40 specialization: helpers paying the 40 residue
classes modulo 40 assemble to the whole Guarded family.  (Finding
those helpers is exactly the remaining work; this lemma exhibits
none of them.) -/
theorem q_guarded40_of_helper_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hclass : ∀ r : Nat, r < 40 → ∀ u : Nat, u % 40 = r →
      ∃ H : Nat, HelperPays (82 + 576 * u) H) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_residue_helpers hinv (by omega) hclass

/-- Finite mixed-modulus helper catalogue: a list of residue
classes `(r, M)` (dyadic, ternary, or mixed), each paid by a
helper, covering every parameter `u`, assembles to `Q` for all
`u` in the Guarded family. -/
theorem q_guarded_of_helper_list_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {classes : List (Nat × Nat)}
    (hpaid : ∀ c ∈ classes, ∀ u : Nat, u % c.2 = c.1 →
      ∃ H : Nat, HelperPays (82 + 576 * u) H)
    (hcover : ∀ u : Nat, ∃ c ∈ classes, u % c.2 = c.1) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  obtain ⟨c, hc, hu⟩ := hcover u
  obtain ⟨H, hH⟩ := hpaid c hc u hu
  exact q_of_helper_pays hinv hH

end HelperCatalogueBridge

#print axioms HelperCatalogueBridge.q_of_helper_pays
#print axioms HelperCatalogueBridge.q_guarded_of_helper_list_cover
#print axioms HelperCatalogueBridge.q_affine_of_residue_helpers
