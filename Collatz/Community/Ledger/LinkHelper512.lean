import Collatz.Community.Ledger.ForwardFreeHalving

/-!
# Link-rule helper transfer on `v = 1 + 512 t`

Part lean-dc7f4f72e549 (asked for by @mali; source note n-047a5ec84a, section 2).
`T = shortcutStep`.  The link rule at `v` is `G P v : P (4v-1) → P (8v-1)`.

* `helper_lower`: `T^4 (4(1+384t)-1) = T^6 (4(1+512t)-1)` (both equal `2 + 864 t`).
* `helper_upper`: `T^10 (8(1+384t)-1) = T^12 (8(1+512t)-1)` (both equal `2 + 729 t`).
* `link_helper_512`: for shortcut-invariant `P` and `t ≥ 1`, the rule at `g = 1+384t`
  gives the rule at `v = 1+512t`, with `0 < g < v`.
* `link_rule_of_off_class`: by strong induction, the link rule at every `v > 0` follows from
  the rule at every `w` outside the class `w ≡ 1 (mod 512), w ≥ 513`.

This removes exactly one family of sources from the link rule; the rule itself stays open.
-/

namespace CollatzConjecture.LinkHelper512

/-- The link rule at `v`. -/
def G (P : ℕ → Prop) (v : ℕ) : Prop := P (4 * v - 1) → P (8 * v - 1)

/-- One shortcut step on an explicit value, decided by parity. -/
private theorem step {x y : ℕ}
    (h : (x % 2 = 0 ∧ y = x / 2) ∨ (x % 2 = 1 ∧ y = (3 * x + 1) / 2)) :
    shortcutStep x = y := by
  unfold shortcutStep
  split_ifs with he
  · rw [Nat.even_iff] at he; omega
  · rw [Nat.even_iff] at he; omega

theorem helper_lower (t : ℕ) :
    shortcutStep^[4] (4 * (1 + 384 * t) - 1) = shortcutStep^[6] (4 * (1 + 512 * t) - 1) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show 4 * (1 + 384 * t) - 1 = 3 + 1536 * t by omega,
    show 4 * (1 + 512 * t) - 1 = 3 + 2048 * t by omega,
    step (x := 3 + 1536 * t) (y := 5 + 2304 * t) (by omega),
    step (x := 5 + 2304 * t) (y := 8 + 3456 * t) (by omega),
    step (x := 8 + 3456 * t) (y := 4 + 1728 * t) (by omega),
    step (x := 4 + 1728 * t) (y := 2 + 864 * t) (by omega),
    step (x := 3 + 2048 * t) (y := 5 + 3072 * t) (by omega),
    step (x := 5 + 3072 * t) (y := 8 + 4608 * t) (by omega),
    step (x := 8 + 4608 * t) (y := 4 + 2304 * t) (by omega),
    step (x := 4 + 2304 * t) (y := 2 + 1152 * t) (by omega),
    step (x := 2 + 1152 * t) (y := 1 + 576 * t) (by omega),
    step (x := 1 + 576 * t) (y := 2 + 864 * t) (by omega)]

theorem helper_upper (t : ℕ) :
    shortcutStep^[10] (8 * (1 + 384 * t) - 1) = shortcutStep^[12] (8 * (1 + 512 * t) - 1) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show 8 * (1 + 384 * t) - 1 = 7 + 3072 * t by omega,
    show 8 * (1 + 512 * t) - 1 = 7 + 4096 * t by omega,
    step (x := 7 + 3072 * t) (y := 11 + 4608 * t) (by omega),
    step (x := 11 + 4608 * t) (y := 17 + 6912 * t) (by omega),
    step (x := 17 + 6912 * t) (y := 26 + 10368 * t) (by omega),
    step (x := 26 + 10368 * t) (y := 13 + 5184 * t) (by omega),
    step (x := 13 + 5184 * t) (y := 20 + 7776 * t) (by omega),
    step (x := 20 + 7776 * t) (y := 10 + 3888 * t) (by omega),
    step (x := 10 + 3888 * t) (y := 5 + 1944 * t) (by omega),
    step (x := 5 + 1944 * t) (y := 8 + 2916 * t) (by omega),
    step (x := 8 + 2916 * t) (y := 4 + 1458 * t) (by omega),
    step (x := 4 + 1458 * t) (y := 2 + 729 * t) (by omega),
    step (x := 7 + 4096 * t) (y := 11 + 6144 * t) (by omega),
    step (x := 11 + 6144 * t) (y := 17 + 9216 * t) (by omega),
    step (x := 17 + 9216 * t) (y := 26 + 13824 * t) (by omega),
    step (x := 26 + 13824 * t) (y := 13 + 6912 * t) (by omega),
    step (x := 13 + 6912 * t) (y := 20 + 10368 * t) (by omega),
    step (x := 20 + 10368 * t) (y := 10 + 5184 * t) (by omega),
    step (x := 10 + 5184 * t) (y := 5 + 2592 * t) (by omega),
    step (x := 5 + 2592 * t) (y := 8 + 3888 * t) (by omega),
    step (x := 8 + 3888 * t) (y := 4 + 1944 * t) (by omega),
    step (x := 4 + 1944 * t) (y := 2 + 972 * t) (by omega),
    step (x := 2 + 972 * t) (y := 1 + 486 * t) (by omega),
    step (x := 1 + 486 * t) (y := 2 + 729 * t) (by omega)]

/-- **Helper transfer.** For shortcut-invariant `P` and `t ≥ 1`, with `v = 1+512t` and
`g = 1+384t`: `0 < g < v`, and the link rule at `g` gives the link rule at `v`. -/
theorem link_helper_512 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (ht : 1 ≤ t) :
    0 < 1 + 384 * t ∧ 1 + 384 * t < 1 + 512 * t ∧
      (G P (1 + 384 * t) → G P (1 + 512 * t)) := by
  refine ⟨by omega, by omega, ?_⟩
  intro hg hv
  have lo : P (4 * (1 + 512 * t) - 1) ↔ P (4 * (1 + 384 * t) - 1) := by
    calc _ ↔ P (shortcutStep^[6] (4 * (1 + 512 * t) - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[4] (4 * (1 + 384 * t) - 1)) := by rw [helper_lower t]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have up : P (8 * (1 + 384 * t) - 1) ↔ P (8 * (1 + 512 * t) - 1) := by
    calc _ ↔ P (shortcutStep^[10] (8 * (1 + 384 * t) - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[12] (8 * (1 + 512 * t) - 1)) := by rw [helper_upper t]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  exact up.mp (hg (lo.mp hv))

/-- **The class `v ≡ 1 (mod 512)`, `v ≥ 513` is removed from the link rule's sources.** -/
theorem link_rule_of_off_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, ¬ (w % 512 = 1 ∧ 513 ≤ w) → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hc : v % 512 = 1 ∧ 513 ≤ v
    · obtain ⟨t, rfl⟩ : ∃ t, v = 1 + 512 * t := ⟨v / 512, by omega⟩
      have ht : 1 ≤ t := by omega
      obtain ⟨hg0, hgv, tr⟩ := link_helper_512 inv ht
      exact tr (ih _ hgv hg0)
    · exact rule v hc

#print axioms link_rule_of_off_class

end CollatzConjecture.LinkHelper512
