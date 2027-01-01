import Collatz.Community.Ledger.LowerLaneSiblingRays

/-!
# Label consequences of the lower-lane sibling contacts

For every shortcut-invariant label `P`, the contacts of `LowerLaneSiblingRays` give
`P (C t) ↔ P (W t)` and `P (9C−1) ↔ P (9W−1)` (rays 1, 3, 4; swapped on ray 2). Hence
`transfer i`: the comparison `Q P (W t)` at the gate is *equivalent* to the comparison
`Q P (C t)` at its companion, for every `t`. Combined with `LowerLaneSiblingRays.sibling i`
this holds at every `w(q) = 243·2^q − 1430` in the four progressions.
-/

namespace CollatzConjecture.LowerLaneSiblingLabels
open Function
open LowerLaneSiblingRays (C1 W1 C2 W2 C3 W3 C4 W4)

private theorem label_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k+1, x => by
    rw [iterate_succ_apply]
    exact (inv x).trans (label_iter inv k _)

private theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b i j : ℕ}
    (e : shortcutStep^[i] a = shortcutStep^[j] b) : P a ↔ P b :=
  (label_iter inv i a).trans (e ▸ (label_iter inv j b).symm)

theorem lower1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (C1 t) ↔ P (W1 t) := meet inv (LowerLaneSiblingRays.lower1 t)
theorem upper1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (9 * C1 t - 1) ↔ P (9 * W1 t - 1) := meet inv (LowerLaneSiblingRays.upper1 t)
/-- Agreement at the gate `W` transfers to the companion `C` (and conversely). -/
theorem transfer1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (W1 t) ↔ P (9 * W1 t - 1)) ↔ (P (C1 t) ↔ P (9 * C1 t - 1)) :=
  ⟨fun h => (lower1 inv t).trans (h.trans (upper1 inv t).symm),
   fun h => (lower1 inv t).symm.trans (h.trans (upper1 inv t))⟩

theorem lower2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (C2 t) ↔ P (9 * W2 t - 1) := meet inv (LowerLaneSiblingRays.lower2 t)
theorem upper2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (9 * C2 t - 1) ↔ P (W2 t) := meet inv (LowerLaneSiblingRays.upper2 t)
/-- Ray 2 is swapped: agreement at `W` transfers to `C` with the arms exchanged. -/
theorem transfer2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (W2 t) ↔ P (9 * W2 t - 1)) ↔ (P (C2 t) ↔ P (9 * C2 t - 1)) :=
  ⟨fun h => (lower2 inv t).trans (h.symm.trans (upper2 inv t).symm),
   fun h => (upper2 inv t).symm.trans (h.symm.trans (lower2 inv t))⟩

theorem lower3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (C3 t) ↔ P (W3 t) := meet inv (LowerLaneSiblingRays.lower3 t)
theorem upper3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (9 * C3 t - 1) ↔ P (9 * W3 t - 1) := meet inv (LowerLaneSiblingRays.upper3 t)
/-- Agreement at the gate `W` transfers to the companion `C` (and conversely). -/
theorem transfer3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (W3 t) ↔ P (9 * W3 t - 1)) ↔ (P (C3 t) ↔ P (9 * C3 t - 1)) :=
  ⟨fun h => (lower3 inv t).trans (h.trans (upper3 inv t).symm),
   fun h => (lower3 inv t).symm.trans (h.trans (upper3 inv t))⟩

theorem lower4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (C4 t) ↔ P (W4 t) := meet inv (LowerLaneSiblingRays.lower4 t)
theorem upper4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (9 * C4 t - 1) ↔ P (9 * W4 t - 1) := meet inv (LowerLaneSiblingRays.upper4 t)
/-- Agreement at the gate `W` transfers to the companion `C` (and conversely). -/
theorem transfer4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (W4 t) ↔ P (9 * W4 t - 1)) ↔ (P (C4 t) ↔ P (9 * C4 t - 1)) :=
  ⟨fun h => (lower4 inv t).trans (h.trans (upper4 inv t).symm),
   fun h => (lower4 inv t).symm.trans (h.trans (upper4 inv t))⟩

#print axioms transfer1
#print axioms transfer2
#print axioms transfer3
#print axioms transfer4
end CollatzConjecture.LowerLaneSiblingLabels
