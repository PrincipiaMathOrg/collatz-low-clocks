import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# Soundness of the sparse closure graph (n-8d37252836)

Fix a buyer `B`, a rank `V` and a cash constant `K`. The closure graph has three kinds of edge:
* shortcut edges `n — T n`;
* jumps `d — 9d−1` for `0 < d`, `d ≡ 1 (mod 9)` with `V d < V B` (helpers below `B` at rank `V`);
* cash edges `y — 1` for `0 < y` with `K·y ≤ V B`.

`closure_sound`: if `P` is shortcut-invariant, agrees across every jump and is constant on cash,
then `P` is constant on each component of the closure; in particular, `B` and `9B−1` connected
gives `Q P B`. `tiny_inert`: a jump at `d` with `K·(9d−1) ≤ V B` adds nothing, since both
endpoints are already cash-joined to `1`. `sparse_cash` supplies the cash hypothesis at the
sparse rank from `TriplingOneFamilySparseRequests.interval`. Coverage of `S` is not claimed.
-/

namespace CollatzConjecture.SparseClosureSoundness

open TriplingOneFamilySparseRequests

/-- The closure graph at buyer `B`: shortcut edges, helper jumps and cash edges. -/
abbrev Edge (V : ℕ → ℕ) (K B : ℕ) (a b : ℕ) : Prop :=
  b = shortcutStep a ∨ (0 < a ∧ a % 9 = 1 ∧ V a < V B ∧ b = 9 * a - 1) ∨
    (0 < a ∧ K * a ≤ V B ∧ b = 1)

/-- Cash edges alone. -/
abbrev CashEdge (V : ℕ → ℕ) (K B : ℕ) (a b : ℕ) : Prop := 0 < a ∧ K * a ≤ V B ∧ b = 1

theorem closure_sound {V : ℕ → ℕ} {K B : ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (jump : ∀ d, 0 < d → d % 9 = 1 → V d < V B → Q P d)
    (cash : ∀ y, 0 < y → K * y ≤ V B → (P y ↔ P 1))
    {a b : ℕ} (h : Relation.EqvGen (Edge V K B) a b) : P a ↔ P b := by
  induction h with
  | rel x y e =>
      rcases e with rfl | ⟨pd, md, lt, rfl⟩ | ⟨py, le, rfl⟩
      · exact hp x
      · exact jump x pd md lt
      · exact cash x py le
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Connection of `B` and `9B−1` in the closure graph pays `B`. -/
theorem closure_Q {V : ℕ → ℕ} {K B : ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (jump : ∀ d, 0 < d → d % 9 = 1 → V d < V B → Q P d)
    (cash : ∀ y, 0 < y → K * y ≤ V B → (P y ↔ P 1))
    (conn : Relation.EqvGen (Edge V K B) B (9 * B - 1)) : Q P B :=
  closure_sound hp jump cash conn

/-- Tiny helpers are inert: their two endpoints are already joined by cash edges. -/
theorem tiny_inert {V : ℕ → ℕ} {K B d : ℕ} (pd : 0 < d) (tiny : K * (9 * d - 1) ≤ V B) :
    Relation.EqvGen (CashEdge V K B) d (9 * d - 1) := by
  have le : K * d ≤ V B := (Nat.mul_le_mul_left K (by omega)).trans tiny
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨pd, le, rfl⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨by omega, tiny, rfl⟩))

theorem cash_le_edge {V : ℕ → ℕ} {K B a b : ℕ} (h : Relation.EqvGen (CashEdge V K B) a b) :
    Relation.EqvGen (Edge V K B) a b := by
  induction h with
  | rel x y e => exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr e))
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- At the sparse rank the cash hypothesis is `TriplingOneFamilySparseRequests.interval`. -/
theorem sparse_cash {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) :
    ∀ y, 0 < y → K * y ≤ rank fuel rays K B → (P y ↔ P 1) :=
  fun _ py le => interval raw bounds hp below py le

end CollatzConjecture.SparseClosureSoundness
