import Collatz.Community.Ledger.HeightTwoChainKernel

/-!
# Height-two chains at any admissible rank

Part lean-8a765dd3100b (asked for by @kelvinleung). `HeightTwoChainKernel.pay` closes the callback
`Q P (value (source l) k)` of every valid leaf `l` at the original rank `W`. The rank enters that
proof only through the receipts `W gate < W caller`. Here `pay_rank` proves the same conclusion at
an arbitrary rank `R`, under the pointwise tariffs

* `16384000 * value (source l) k ≤ R (value (source l) k)` at the caller, and
* `R (value g.form k) ≤ 81000 * value g.form k` at each gate `g ∈ l.gates`,

from `TriplingAgreementBelowWith R P (value (source l) k)` and shortcut invariance. No budget
condition at any intermediate normalized endpoint is used. `pay_W` recovers the `W` theorem, and
`pay_all_rank` states the whole-leaf form for every `k` (a conditional certificate for later common
rank choices).
-/

namespace CollatzConjecture.HeightTwoChainRank
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Form Gate Leaf value upper endpoint connects Avoids)
open HeightTwoChainKernel (source ordinary gateValid valid source_at)
open private avoids_at mod_val endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private ordinary_at gate_price from Collatz.Community.Ledger.HeightTwoChainKernel

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

theorem gate_label_rank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {R : ℕ → ℕ} {caller : Form} {g : Gate} (ok : gateValid caller g) {k : ℕ}
    (hcaller : 16384000 * value caller k ≤ R (value caller k))
    (hg : R (value g.form k) ≤ 81000 * value g.form k)
    (below : TriplingAgreementBelowWith R P (value caller k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  have price := gate_price ok k
  obtain ⟨pos, fit, row, _, _⟩ := ok
  obtain ⟨_, unit⟩ := ordinary_at row k
  have receipt : R (value g.form k) < R (value caller k) := by omega
  have q := below (value g.form k) (by unfold value; omega) unit receipt
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := k) pos fit
  have both := lo.symm.trans (q.trans hi)
  cases flip : g.backwards
  · simpa [Gate.entry, Gate.exit, flip] using both
  · simpa [Gate.entry, Gate.exit, flip] using both.symm

theorem chain_label_rank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {R : ℕ → ℕ} {caller : Form} {gs : List Gate} {left right : Form}
    (paid : gs.all (fun g => decide (gateValid caller g)) = true)
    (link : connects left gs right = true) {k : ℕ}
    (hcaller : 16384000 * value caller k ≤ R (value caller k))
    (hgs : ∀ g ∈ gs, R (value g.form k) ≤ 81000 * value g.form k)
    (below : TriplingAgreementBelowWith R P (value caller k)) :
    P (value left k) ↔ P (value right k) := by
  induction gs generalizing left with
  | nil =>
    have eq : left = right := of_decide_eq_true link
    rw [eq]
  | cons g gs ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp paid
    obtain ⟨e, t⟩ := Bool.and_eq_true_iff.mp link
    have eq : left = g.entry := of_decide_eq_true e
    have hg : R (value g.form k) ≤ 81000 * value g.form k := hgs g (List.mem_cons_self ..)
    have htail : ∀ g' ∈ gs, R (value g'.form k) ≤ 81000 * value g'.form k :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rw [eq]
    exact (gate_label_rank inv (of_decide_eq_true h₁) hcaller hg below).trans (ih h₂ t htail)

/-- **Every valid height-two leaf pays at any rank with the pointwise tariffs.** -/
theorem pay_rank {l : Leaf} (ok : valid l) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {R : ℕ → ℕ}
    (hsrc : 16384000 * value (source l) k ≤ R (value (source l) k))
    (hgates : ∀ g ∈ l.gates, R (value g.form k) ≤ 81000 * value g.form k)
    (below : TriplingAgreementBelowWith R P (value (source l) k)) :
    Q P (value (source l) k) := by
  obtain ⟨_, _, fit, paid, word⟩ := ok
  have pos : 0 < (source l).constant := by change 0 < 946 + 1152 * l.seed; omega
  obtain ⟨a, b⟩ := endpoints_labels inv (k := k) pos fit
  exact a.trans ((chain_label_rank inv paid word hsrc hgates below).trans b.symm)

/-- The whole-leaf form: under the two tariffs at every member, every member of the leaf's
progression pays from agreement below it. -/
theorem pay_all_rank {l : Leaf} (ok : valid l) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {R : ℕ → ℕ}
    (hsrc : ∀ k, 16384000 * value (source l) k ≤ R (value (source l) k))
    (hgates : ∀ k, ∀ g ∈ l.gates, R (value g.form k) ≤ 81000 * value g.form k) :
    ∀ k, TriplingAgreementBelowWith R P (value (source l) k) → Q P (value (source l) k) :=
  fun k below => pay_rank ok k inv (hsrc k) (hgates k) below

/-- The original rank `W` satisfies both tariffs, recovering `HeightTwoChainKernel.pay`. -/
theorem pay_W {l : Leaf} (ok : valid l) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (value (source l) k)) :
    Q P (value (source l) k) := by
  refine pay_rank ok k inv ?_ ?_ below
  · rw [source_at, HeightTwoLiteralPrice.price]
  · intro g hg
    have v := List.all_eq_true.mp ok.2.2.2.1 g hg
    obtain ⟨_, _, row, _, _⟩ := of_decide_eq_true v
    rw [(ordinary_at row k).1]

#print axioms pay_rank
#print axioms pay_all_rank
#print axioms pay_W

end CollatzConjecture.HeightTwoChainRank
