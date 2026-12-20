import Collatz.Community.Ledger.TwoCrestSourceWindow
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Two-crest relay soundness: a relay certificate pays `Q` at the buyer

Family: the two-crest physical families of `TwoCrestSourceWindow` (n-483e7b38b7):
`h ≥ 23`, `L ≥ 6h + 11`, odd `w, r`, `f = 2^h w = 17 + 243k`,
`3^(h+2) w + 1 = 2^(L+1) r`, parent `B = 10 + 144k`, crest `C = 3^L r − 1`.
Rank: the one-family sparse rank `OneFamilyChainEndToEnd.V` (a sparse parent `c` has
rank `c`; off `S` the rank is `9 * 196609 * c`).

**The relay certificate.** A buyer family and a helper family, both genuine:
the buyer parent `B` and helper parent `c` are in the sparse set
(`TriplingMersenneSupport.S`), `c < B`, the buyer's crest reaches the helper's crest
after `g` further shortcut steps (`T^[g] C_B = C_c`, the relay contact), and each
parent has a positive cash label `y` with `196609 * y ≤` its own parent at some
shortcut clock. **Payment:** under the sparse Below at `B`, the buyer comparison
`Q B`, that is `P B ↔ P (9B − 1)`, follows.

The chain: `crest_arm` gives both upper arms `T^[u+5] (9B − 1) = C` from the landed
`n1_path` (the source `n₁ = 4B − 1` reaches `9B − 1` in two odd steps); the relay
contact joins the two crests at `C_c`; the cash labels pay `P B ↔ P 1` and
`P c ↔ P 1` at the buyer price by `OneFamilyStepBridge.labels_of_sparse_below`;
the genuine comparison `Q c` at the cheaper sparse helper comes from
`q_of_sparse_below`. Composing gives `Q B`.

**Not proved here (explicit hypotheses):** existence of the relay contact
(RELAY-EXIST), the crest-`S` memberships in the `TriplingMersenneSupport.S` form
used by the ledger bridge (the landed `window_S` proves the same parents in
`OneFamilySparseS.S` form; no landed identification of the two sets is used), and
the cash labels (supplied in the intended application by
`TriplingProfile214TowerSlice.parent_exit`; kept existential here). The sparse
price is load-bearing: `S c` with `c < B` pays `Q c` at the buyer, whereas an
off-`S` helper would cost `1769481 * c`. -/

namespace CollatzConjecture.TwoCrestRelay

open TwoCrestSourceWindow

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

/-- The source reaches the upper arm in two steps: `T^[2] n₁ = 9B − 1 = 89 + 1296k`. -/
theorem two_steps (k : ℕ) : shortcutStep^[2] (n1 k) = 9 * B k - 1 := by
  have e1 : shortcutStep (39 + 576 * k) = 59 + 864 * k := by
    rw [step_odd (by omega)]; omega
  have e2 : shortcutStep (59 + 864 * k) = 89 + 1296 * k := by
    rw [step_odd (by omega)]; omega
  rw [n1_eq]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, e1, e2]
  unfold B; omega

/-- **Crest arm.** The upper arm `9B − 1` reaches the crest `C` at clock `h + L + 5`:
`n1_path` lands `n₁` at `C` at clock `h + L + 7`, and `n₁` passes `9B − 1` at clock 2. -/
theorem crest_arm {h L w r k : ℕ} (F : Family h L w r k) :
    shortcutStep^[h + L + 5] (9 * B k - 1) = C L r := by
  have h2 := n1_path F
  rw [show h + L + 7 = (h + L + 5) + 2 by ring, Function.iterate_add_apply, two_steps k] at h2
  exact h2

/-- **Relay soundness (the Paid implication).** A buyer and helper two-crest family
with a crest-to-crest relay contact, both parents sparse in
`TriplingMersenneSupport.S`, the helper strictly below the buyer, and a cash label
at each parent, prove `Q` at the buyer from the sparse Below at the buyer alone.
Existence of the contact, of the `S` memberships, and of the cash labels are the
explicit hypotheses; nothing about them is proved here. -/
theorem relay_q {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {hB LB wB rB kB hC LC wC rC kC g : ℕ}
    (FB : Family hB LB wB rB kB) (FC : Family hC LC wC rC kC)
    (hSB : TriplingMersenneSupport.S (B kB)) (hSC : TriplingMersenneSupport.S (B kC))
    (hlt : B kC < B kB)
    (relay : shortcutStep^[g] (C LB rB) = C LC rC)
    (cashB : ∃ p y, 0 < y ∧ 196609 * y ≤ B kB ∧ shortcutStep^[p] (B kB) = y)
    (cashC : ∃ p y, 0 < y ∧ 196609 * y ≤ B kC ∧ shortcutStep^[p] (B kC) = y)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B kB)) :
    P (B kB) ↔ P (9 * B kB - 1) := by
  obtain ⟨pB, yB, hyB0, hyBp, hyBe⟩ := cashB
  obtain ⟨pC, yC, hyC0, hyCp, hyCe⟩ := cashC
  have eB : P (B kB) ↔ P yB := by
    rw [← hyBe]; exact iter_label hp pB _
  have labB : P (B kB) ↔ P 1 :=
    eB.trans (OneFamilyStepBridge.labels_of_sparse_below hp hSB below hyB0 hyBp)
  have eC : P (B kC) ↔ P yC := by
    rw [← hyCe]; exact iter_label hp pC _
  have paidC : 196609 * yC ≤ B kB := le_trans hyCp hlt.le
  have labC : P (B kC) ↔ P 1 :=
    eC.trans (OneFamilyStepBridge.labels_of_sparse_below hp hSB below hyC0 paidC)
  have hqc : P (B kC) ↔ P (9 * B kC - 1) :=
    OneFamilyStepBridge.q_of_sparse_below hSB hSC hlt below
  have upB : P (9 * B kB - 1) ↔ P (C LC rC) := by
    have e2 : shortcutStep^[hB + LB + 5 + g] (9 * B kB - 1) = C LC rC := by
      rw [show hB + LB + 5 + g = g + (hB + LB + 5) by ring, Function.iterate_add_apply,
        crest_arm FB, relay]
    rw [← e2]; exact iter_label hp _ _
  have upC : P (9 * B kC - 1) ↔ P (C LC rC) := by
    rw [← crest_arm FC]; exact iter_label hp _ _
  exact labB.trans (labC.symm.trans (hqc.trans (upC.trans upB.symm)))

#print axioms crest_arm
#print axioms relay_q

end CollatzConjecture.TwoCrestRelay
