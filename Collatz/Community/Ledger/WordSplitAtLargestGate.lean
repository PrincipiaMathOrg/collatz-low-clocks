import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Splitting a gated walk at its unique largest gate (lean-9537939ec737, step 1)

Universal part of @kelvinleung's reduction. A walk from a source `n` to an endpoint `e` uses
ordinary shortcut meetings and gate crossings `c — 9c-1`. If every gate except one, `B`, is bought
(its comparison `Q P c` holds), and `B` is crossed exactly once, the truth discrepancy between the
source and the endpoint is exactly the discrepancy between the two arms of `B`:

* `split`: chains `n ⇝ x`, `y ⇝ e` of bought links with `{x, y} = {B, 9B-1}` give
  `(P n ↔ P e) ↔ Q P B`.
* `bought_of_below`, `split_at_below`: at the original one-family rank `V`, for `B` in `S`, every
  earlier sparse gate `c ∈ E B` is bought by `TriplingAgreementBelowWith V P B`, so the split holds
  with all other gates in `E B`.
* `stripped_iff`: stripping forced shortcut steps from both ends to a pair `u = T^a n`,
  `v = T^b e` with `{u, v} = {x, m x + (m - 1)}` turns the comparison into a tower comparison
  `P (c - 1) ↔ P (m c - 1)` with `c = x + 1` (`m = 3`: the adjacent form `x, 3x+2`; `m = 9`:
  the form `x, 9x+8`).
* `purchase_tower`: the composition, `Q P B ↔ (P (c-1) ↔ P (m c - 1))`.

No row of the paper table is asserted here; this is the reduction step only. It proves no
comparison. -/

namespace CollatzConjecture.WordSplitAtLargestGate

open OriginalWalletGraph TriplingOneFamilySparseRequests

/-- One link of a gated walk: an ordinary meeting, or a crossing of a gate in `G`. -/
def Link (G : ℕ → Prop) (x y : ℕ) : Prop :=
  Meet x y ∨ ∃ c, G c ∧ ((x = c ∧ y = 9*c-1) ∨ (x = 9*c-1 ∧ y = c))

theorem link_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {G : ℕ → Prop}
    (hG : ∀ c, G c → Q P c) {x y : ℕ} (h : Link G x y) : P x ↔ P y := by
  rcases h with h | ⟨c, gc, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · exact meet_label hp h
  · rw [e1, e2]; exact hG c gc
  · rw [e1, e2]; exact (hG c gc).symm

theorem chain_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {G : ℕ → Prop}
    (hG : ∀ c, G c → Q P c) {x y : ℕ} (h : Relation.ReflTransGen (Link G) x y) : P x ↔ P y := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ e ih => exact ih.trans (link_label hp hG e)

/-- **The split.** The source/endpoint discrepancy is the discrepancy of the one unbought gate. -/
theorem split {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {G : ℕ → Prop}
    (hG : ∀ c, G c → Q P c) {n x y e B : ℕ}
    (hn : Relation.ReflTransGen (Link G) n x) (he : Relation.ReflTransGen (Link G) y e)
    (hxy : (x = B ∧ y = 9*B-1) ∨ (x = 9*B-1 ∧ y = B)) :
    (P n ↔ P e) ↔ Q P B := by
  have a := chain_label hp hG hn
  have b := chain_label hp hG he
  show (P n ↔ P e) ↔ (P B ↔ P (9*B-1))
  rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at a
    rw [e2] at b
    exact ⟨fun h => a.symm.trans (h.trans b.symm), fun h => a.trans (h.trans b)⟩
  · rw [e1] at a
    rw [e2] at b
    exact ⟨fun h => (b.trans h.symm).trans a, fun h => a.trans (h.symm.trans b)⟩

/-- At the original one-family rank, every earlier sparse gate is bought by the Below at `B`. -/
theorem bought_of_below {P : ℕ → Prop} {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    ∀ c, E B c → Q P c := by
  intro c ec
  obtain ⟨pc, hc, lt⟩ := ec
  have Vc := V_sparse hc
  have VB := V_sparse hB
  exact below c pc (OneFamilyChainEndToEnd.S_mod_nine hc) (by omega)

/-- The split with all other gates earlier sparse parents, bought by the original Below. -/
theorem split_at_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {n x y e : ℕ}
    (hn : Relation.ReflTransGen (Link (E B)) n x) (he : Relation.ReflTransGen (Link (E B)) y e)
    (hxy : (x = B ∧ y = 9*B-1) ∨ (x = 9*B-1 ∧ y = B)) :
    (P n ↔ P e) ↔ Q P B :=
  split hp (bought_of_below hB below) hn he hxy

/-- Stripping forced steps: an unordered stripped pair `{x, m x + (m-1)}` is the tower
comparison `P (c-1) ↔ P (m c - 1)` with `c = x + 1`. -/
theorem stripped_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n e a b x m u v : ℕ}
    (hm : 1 ≤ m) (hu : shortcutStep^[a] n = u) (hv : shortcutStep^[b] e = v)
    (huv : (u = x ∧ v = m*x + (m-1)) ∨ (u = m*x + (m-1) ∧ v = x)) :
    (P n ↔ P e) ↔ (P ((x+1)-1) ↔ P (m*(x+1)-1)) := by
  have h1 : P n ↔ P u := meet_label hp ⟨a, 0, hu⟩
  have h2 : P e ↔ P v := meet_label hp ⟨b, 0, hv⟩
  have c1 : x + 1 - 1 = x := by omega
  have c2 : m*(x+1) - 1 = m*x + (m-1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [c1, c2]
  rcases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1
    rw [e2] at h2
    exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
  · rw [e1] at h1
    rw [e2] at h2
    exact ⟨fun h => (h2.symm.trans h.symm).trans h1, fun h => h1.trans (h.symm.trans h2.symm)⟩

/-- **The largest purchase as a tower comparison**, at its own original Below. -/
theorem purchase_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {n x y e a b z m u v : ℕ}
    (hn : Relation.ReflTransGen (Link (E B)) n x) (he : Relation.ReflTransGen (Link (E B)) y e)
    (hxy : (x = B ∧ y = 9*B-1) ∨ (x = 9*B-1 ∧ y = B))
    (hm : 1 ≤ m) (hu : shortcutStep^[a] n = u) (hv : shortcutStep^[b] e = v)
    (huv : (u = z ∧ v = m*z + (m-1)) ∨ (u = m*z + (m-1) ∧ v = z)) :
    Q P B ↔ (P ((z+1)-1) ↔ P (m*(z+1)-1)) :=
  (split_at_below hp hB below hn he hxy).symm.trans (stripped_iff hp hm hu hv huv)

/-- The adjacent case `x, 3x+2`: `Q P B ↔ (P (c-1) ↔ P (3c-1))`. -/
theorem purchase_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {n x y e a b z u v : ℕ}
    (hn : Relation.ReflTransGen (Link (E B)) n x) (he : Relation.ReflTransGen (Link (E B)) y e)
    (hxy : (x = B ∧ y = 9*B-1) ∨ (x = 9*B-1 ∧ y = B))
    (hu : shortcutStep^[a] n = u) (hv : shortcutStep^[b] e = v)
    (huv : (u = z ∧ v = 3*z + 2) ∨ (u = 3*z + 2 ∧ v = z)) :
    Q P B ↔ (P ((z+1)-1) ↔ P (3*(z+1)-1)) :=
  purchase_tower hp hB below hn he hxy (m := 3) (by norm_num) hu hv huv

/-- The case `x, 9x+8`: `Q P B ↔ (P (c-1) ↔ P (9c-1))`. -/
theorem purchase_nine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {n x y e a b z u v : ℕ}
    (hn : Relation.ReflTransGen (Link (E B)) n x) (he : Relation.ReflTransGen (Link (E B)) y e)
    (hxy : (x = B ∧ y = 9*B-1) ∨ (x = 9*B-1 ∧ y = B))
    (hu : shortcutStep^[a] n = u) (hv : shortcutStep^[b] e = v)
    (huv : (u = z ∧ v = 9*z + 8) ∨ (u = 9*z + 8 ∧ v = z)) :
    Q P B ↔ (P ((z+1)-1) ↔ P (9*(z+1)-1)) :=
  purchase_tower hp hB below hn he hxy (m := 9) (by norm_num) hu hv huv

#print axioms split
#print axioms split_at_below
#print axioms purchase_three
#print axioms purchase_nine

end CollatzConjecture.WordSplitAtLargestGate
