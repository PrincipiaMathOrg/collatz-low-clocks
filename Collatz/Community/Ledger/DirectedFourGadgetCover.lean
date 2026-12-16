import Collatz.Community.Ledger.DirectedFourCofactorTransfer

/-! # Directed gap-four gadgets

Part m-f3191c395625. `DirectedFourCofactorTransfer.gate820` pays the upward
comparison `P x → P (9x-1)` on the whole class `x ≡ 820 mod 3^7` from the
directed rule `Forward` alone. It is one instance of a uniform mechanism.
A *gadget* `(K, v0)` is a class `v ≡ v0 mod 2^K` on which the two arms of the
forward rule are affine and end exactly at `x` and `9x-1`:
`T^(K+2)(4v-1) = base + stride*t` and `T^(K+6)(64v-1) = 9*(base + stride*t) - 1`
for `v = v0 + 2^K t`. The check `ok K v0` is decidable, and `up_of_gadget`
pays the upward comparison on the whole class `base mod stride` for every `t`,
using only shortcut invariance and `Forward` (no rank, no Below).
`collatz_iff_gadget_up_residual` removes every gadget-covered parent from the
upward residual of `collatz_iff_directed_up_residual`. Examples: `gate820` is
the gadget `(18, 98269)`; `(14, 221)` pays `x ≡ 10 mod 3^6` and `(12, 3049)`
pays `x ≡ 181 mod 3^5`. -/

namespace CollatzConjecture.DirectedFourGadgetCover

open DirectedFourTowerGap (Forward)

/-- The lower endpoint of the gadget `(K, v0)` at `t = 0`. -/
def base (K v0 : ℕ) : ℕ := shortcutStep^[K+2] (4*v0-1)

/-- The stride of the paid class (the lower arm's slope). -/
def stride (K v0 : ℕ) : ℕ := shortcutSlope (K+2) (4*v0-1)

/-- The finite gadget check. -/
def ok (K v0 : ℕ) : Bool :=
  decide (0 < v0) && decide (0 < base K v0) &&
  decide (shortcutSlope (K+6) (64*v0-1) = 9 * stride K v0) &&
  decide (shortcutStep^[K+6] (64*v0-1) = 9 * base K v0 - 1)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ m n, P n ↔ P (shortcutStep^[m] n)
  | 0, _ => Iff.rfl
  | m+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (label inv m _)

/-- The lower arm: `T^(K+2)(4v-1)` is the paid point. -/
theorem lower_arm {K v0 : ℕ} (vp : 0 < v0) (t : ℕ) :
    shortcutStep^[K+2] (4*(v0+2^K*t)-1) = base K v0 + stride K v0 * t := by
  have e : 4*(v0+2^K*t)-1 = (4*v0-1) + 2^(K+2)*t := by
    rw [show 2^(K+2)*t = 4*(2^K*t) by rw [pow_add]; ring]
    omega
  rw [e, shortcutIterate_add_pow]
  rfl

/-- The upper arm: `T^(K+6)(64v-1)` is `9x-1` for the paid point `x`. -/
theorem upper_arm {K v0 : ℕ} (h : ok K v0 = true) (t : ℕ) :
    shortcutStep^[K+6] (64*(v0+2^K*t)-1) = 9*(base K v0 + stride K v0 * t) - 1 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨vp, bp⟩, hs⟩, he⟩ := h
  have e : 64*(v0+2^K*t)-1 = (64*v0-1) + 2^(K+6)*t := by
    rw [show 2^(K+6)*t = 64*(2^K*t) by rw [pow_add]; ring]
    omega
  rw [e, shortcutIterate_add_pow, he, hs]
  generalize base K v0 = b at bp ⊢
  rw [show 9 * stride K v0 * t = 9 * (stride K v0 * t) by ring]
  generalize stride K v0 * t = s
  omega

/-- **The gadget transfer.** On the whole class of a gadget, the directed
four-grade rule pays the upward comparison, for every `t`. -/
theorem up_of_gadget {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {K v0 : ℕ} (h : ok K v0 = true) (t : ℕ) :
    P (base K v0 + stride K v0 * t) → P (9*(base K v0 + stride K v0 * t) - 1) := by
  have vp : 0 < v0 := by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  have left := label inv (K+2) (4*(v0+2^K*t)-1)
  rw [lower_arm vp] at left
  have right := label inv (K+6) (64*(v0+2^K*t)-1)
  rw [upper_arm h] at right
  intro p
  exact right.mp (fwd _ (by omega) (left.mpr p))

/-- `b` lies in the class paid by some gadget. -/
def Covered (b : ℕ) : Prop :=
  ∃ K v0 t, ok K v0 = true ∧ b = base K v0 + stride K v0 * t

theorem up_of_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {b : ℕ} (c : Covered b) : P b → P (9*b-1) := by
  obtain ⟨K, v0, t, h, rfl⟩ := c
  exact up_of_gadget inv fwd h t

/-- Both directions on a gadget class whose points are ternary units. -/
theorem gate_of_gadget {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {b : ℕ} (c : Covered b) (unit : b%3 ≠ 0) : P b ↔ P (9*b-1) := by
  have bp : 0 < b := by
    obtain ⟨K, v0, t, h, rfl⟩ := c
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.lt_of_lt_of_le h.1.1.2 (Nat.le_add_right _ _)
  exact ⟨up_of_covered inv fwd c, DirectedFourCofactorTransfer.reverse_gate inv fwd bp unit⟩

/-- The upward residual with every gadget-covered parent removed. -/
def GadgetUpResidual (P : ℕ → Prop) : Prop :=
  ∀ b, 0 < b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
    b%2187 ≠ 820 → ¬ Covered b → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b →
    P b → P (9*b-1)

theorem up_residual_of_gadget {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : Forward P) (g : GadgetUpResidual P) : DirectedFourCofactorTransfer.UpResidual P := by
  intro b pb hS hR addr below p
  by_cases c : Covered b
  · exact up_of_covered inv fwd c p
  · exact g b pb hS hR addr c below p

/-- **Exact criterion.** Only the gadget-uncovered upward callbacks remain. -/
theorem collatz_iff_gadget_up_residual :
    (∀ n, 0 < n → ReachesOne n) ↔ Forward ReachesOne ∧ GadgetUpResidual ReachesOne := by
  rw [DirectedFourCofactorTransfer.collatz_iff_directed_up_residual]
  constructor
  · rintro ⟨f, u⟩
    exact ⟨f, fun b pb hS hR a _ below p => u b pb hS hR a below p⟩
  · rintro ⟨f, g⟩
    exact ⟨f, up_residual_of_gadget OneFamilyChainEndToEnd.reachesOne_shortcut_invariant f g⟩

/-! ## Instances -/

theorem ok_820 : ok 18 98269 = true := by decide +kernel
theorem base_820 : base 18 98269 = 820 ∧ stride 18 98269 = 2187 := by decide +kernel

theorem ok_10 : ok 14 221 = true := by decide +kernel
theorem base_10 : base 14 221 = 10 ∧ stride 14 221 = 729 := by decide +kernel

theorem ok_181 : ok 12 3049 = true := by decide +kernel
theorem base_181 : base 12 3049 = 181 ∧ stride 12 3049 = 243 := by decide +kernel

/-- Both directions on the whole class `x ≡ 10 mod 3^6`, which contains
the profile parent `B = 10` and every `B = 10+144k` with `k ≡ 0 mod 81`. -/
theorem gate10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (t : ℕ) : P (729*t+10) ↔ P (9*(729*t+10)-1) := by
  have c : Covered (729*t+10) := ⟨14, 221, t, ok_10, by rw [base_10.1, base_10.2]; ring⟩
  exact gate_of_gadget inv fwd c (by omega)

/-- Both directions on the whole class `x ≡ 181 mod 3^5`. -/
theorem gate181 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (t : ℕ) : P (243*t+181) ↔ P (9*(243*t+181)-1) := by
  have c : Covered (243*t+181) := ⟨12, 3049, t, ok_181, by rw [base_181.1, base_181.2]; ring⟩
  exact gate_of_gadget inv fwd c (by omega)

#print axioms up_of_gadget
#print axioms gate_of_gadget
#print axioms collatz_iff_gadget_up_residual
#print axioms gate10
#print axioms gate181
end CollatzConjecture.DirectedFourGadgetCover
