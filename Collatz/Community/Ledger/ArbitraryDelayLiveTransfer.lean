import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-!
# Arbitrary-delay Live transfer and priced-iterate Q transfer

Staged slice for lean-6460230c7b54 (source note n-90342a5c48).

* `Live a`: every shortcut iterate of `a` up to its bit length stays at
  least `a`.
* `live_of_meet`: if `a ≤ b`, the orbits meet with the smaller source
  arriving no earlier (`u ≥ v`, `T^[u] a = T^[v] b`), `b` is Live, and
  `a` stays at least `a` up to the meeting, then `a` is Live.  The clocks
  `u, v` are unbounded; only `v ≤ u` is used, so the remaining tested
  segment of `a` is a tested segment of `b`.
* `rowZero_S_of_live_meet`: the row-zero application.  A smaller family
  parent `c = 10 + 144 * (s + 1)` below `B = 10 + 144 * k` is in the
  sparse set `S` once `4 * B - 1` is Live, the two sources meet at
  arbitrary clocks with the smaller arriving no earlier, and `4 * c - 1`
  survives to the meeting.  Membership is through the landed row-zero
  request (`TriplingMersenneSupport.sparse_of_row_zero`).
* The two family arm identities `T^[6] (4 * x - 1) = T^[4] (9 * x - 1)
  = 152 + 2187 * s` for `x = 10 + 144 * s`.
* `Q_of_priced_iterates`: under the landed interval theorem, if both
  arms of `B` reach positive iterates priced at most `V B / 196609`
  (stated multiplied through), then `Q P B`.  The source rule for the
  paper request table is an explicit hypothesis; it is not landed
  unconditionally.  The ray bounds are the landed
  `OneFamilyPaperRequestBounds.paper_ray_bounds`.

Nothing here asserts that such meetings or priced iterates exist, and
neither StepOnS nor either official open step is discharged.
-/

namespace CollatzConjecture.ArbitraryDelayLiveTransfer

open TriplingOneFamilySparseRequests

/-- Survival of the first bit-length many shortcut steps: no iterate up
to `Nat.size a` drops below `a`. -/
def Live (a : ℕ) : Prop :=
  ∀ j ≤ Nat.size a, a ≤ shortcutStep^[j] a

/-- Arbitrary-delay transfer of Live from a larger source to a smaller
one whose orbit meets it no earlier. -/
theorem live_of_meet {a b u v : ℕ} (hab : a ≤ b) (huv : v ≤ u)
    (meet : shortcutStep^[u] a = shortcutStep^[v] b)
    (live_b : Live b)
    (prefix_a : ∀ j ≤ u, a ≤ shortcutStep^[j] a) : Live a := by
  intro j hj
  by_cases hju : j ≤ u
  · exact prefix_a j hju
  · have hsize : Nat.size a ≤ Nat.size b := Nat.size_le_size hab
    have e : v + (j - u) ≤ Nat.size b := by omega
    have step_a : shortcutStep^[j] a
        = shortcutStep^[j - u] (shortcutStep^[u] a) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_le hju)]
      rw [Function.iterate_add_apply]
    have step_b : shortcutStep^[v + (j - u)] b
        = shortcutStep^[j - u] (shortcutStep^[v] b) := by
      rw [Nat.add_comm v (j - u)]
      exact Function.iterate_add_apply _ _ _ _
    have hge := live_b (v + (j - u)) e
    rw [step_b, ← meet, ← step_a] at hge
    exact hab.trans hge

/-- The bounded descent test fails exactly when every tested iterate
stays at or above the start (positivity is not needed for this
direction). -/
theorem drops_eq_false_of_forall_le {n x : ℕ} :
    ∀ f, (∀ j ≤ f, n ≤ shortcutStep^[j] x) → drops n f x = false := by
  intro f
  induction f generalizing x with
  | zero =>
      intro h
      have h0 := h 0 le_rfl
      simp only [Function.iterate_zero_apply] at h0
      simp [drops, h0]
  | succ f ih =>
      intro h
      have h0 := h 0 (Nat.zero_le _)
      simp only [Function.iterate_zero_apply] at h0
      have hrest : ∀ j ≤ f, n ≤ shortcutStep^[j] (shortcutStep x) := by
        intro j hj
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      simp [drops, h0, ih hrest]

/-- Live is the row-zero survival test `drops a (Nat.size a) a = false`,
in the direction needed for sparse membership. -/
theorem drops_eq_false_of_live {a : ℕ} (live : Live a) :
    drops a (Nat.size a) a = false :=
  drops_eq_false_of_forall_le _ live

/-- Row-zero sparse membership for a smaller family parent, funded by
an arbitrary-delay meeting with a Live larger source. -/
theorem rowZero_S_of_live_meet {s k u v : ℕ}
    (hck : 10 + 144 * (s + 1) < 10 + 144 * k) (huv : v ≤ u)
    (meet : shortcutStep^[u] (4 * (10 + 144 * (s + 1)) - 1)
      = shortcutStep^[v] (4 * (10 + 144 * k) - 1))
    (live_b : Live (4 * (10 + 144 * k) - 1))
    (prefix_a : ∀ j ≤ u,
      4 * (10 + 144 * (s + 1)) - 1
        ≤ shortcutStep^[j] (4 * (10 + 144 * (s + 1)) - 1)) :
    TriplingMersenneSupport.S (10 + 144 * (s + 1)) := by
  have live_a : Live (4 * (10 + 144 * (s + 1)) - 1) :=
    live_of_meet (by omega) huv meet live_b prefix_a
  exact TriplingMersenneSupport.sparse_of_row_zero _ (by omega) (by omega)
    (drops_eq_false_of_live live_a)

/-- The upper arm of a family parent reaches the common state in four
shortcut steps. -/
theorem iterate_four_nine_sub_one (s : ℕ) :
    shortcutStep^[4] (9 * (10 + 144 * s) - 1) = 152 + 2187 * s := by
  have e1 : shortcutStep (89 + 1296 * s) = 134 + 1944 * s := by
    rw [show 89 + 1296 * s = 2 * (44 + 648 * s) + 1 by ring,
      shortcutStep_two_mul_add_one]
    ring
  have e2 : shortcutStep (134 + 1944 * s) = 67 + 972 * s := by
    rw [show 134 + 1944 * s = 2 * (67 + 972 * s) by ring,
      shortcutStep_two_mul]
  have e3 : shortcutStep (67 + 972 * s) = 101 + 1458 * s := by
    rw [show 67 + 972 * s = 2 * (33 + 486 * s) + 1 by ring,
      shortcutStep_two_mul_add_one]
    ring
  have e4 : shortcutStep (101 + 1458 * s) = 152 + 2187 * s := by
    rw [show 101 + 1458 * s = 2 * (50 + 729 * s) + 1 by ring,
      shortcutStep_two_mul_add_one]
    ring
  have start : 9 * (10 + 144 * s) - 1 = 89 + 1296 * s := by omega
  rw [start]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [e1, e2, e3, e4]

/-- The lower arm of a family parent reaches the same common state in
six shortcut steps. -/
theorem iterate_six_four_sub_one (s : ℕ) :
    shortcutStep^[6] (4 * (10 + 144 * s) - 1) = 152 + 2187 * s := by
  have e1 : shortcutStep (39 + 576 * s) = 59 + 864 * s := by
    rw [show 39 + 576 * s = 2 * (19 + 288 * s) + 1 by ring,
      shortcutStep_two_mul_add_one]
    ring
  have e2 : shortcutStep (59 + 864 * s) = 89 + 1296 * s := by
    rw [show 59 + 864 * s = 2 * (29 + 432 * s) + 1 by ring,
      shortcutStep_two_mul_add_one]
    ring
  have start : 4 * (10 + 144 * s) - 1 = 39 + 576 * s := by omega
  have rest : shortcutStep^[4] (89 + 1296 * s) = 152 + 2187 * s := by
    have h := iterate_four_nine_sub_one s
    rwa [show 9 * (10 + 144 * s) - 1 = 89 + 1296 * s by omega] at h
  have inner : shortcutStep^[2] (39 + 576 * s) = 89 + 1296 * s := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [e1, e2]
  rw [start, show (6 : ℕ) = 4 + 2 from rfl, Function.iterate_add_apply, inner]
  exact rest

/-- The two arms of a family parent meet, with the lower arm taking
exactly two more shortcut steps. -/
theorem family_arms_meet (s : ℕ) :
    shortcutStep^[6] (4 * (10 + 144 * s) - 1)
      = shortcutStep^[4] (9 * (10 + 144 * s) - 1) := by
  rw [iterate_six_four_sub_one, iterate_four_nine_sub_one]

/-- Priced-iterate transfer: if both arms of `B` reach positive
iterates with `196609 * iterate ≤ V B`, then `Q P B`, via the landed
interval theorem.  The paper source rule is explicit; the ray bounds
are landed.  No existence of such iterates is asserted. -/
theorem Q_of_priced_iterates {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B p q : ℕ}
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (pos_lo : 0 < shortcutStep^[p] B)
    (cash_lo : 196609 * shortcutStep^[p] B ≤ OneFamilyChainEndToEnd.V B)
    (pos_hi : 0 < shortcutStep^[q] (9 * B - 1))
    (cash_hi : 196609 * shortcutStep^[q] (9 * B - 1)
      ≤ OneFamilyChainEndToEnd.V B) :
    Q P B := by
  have lo := interval raw OneFamilyPaperRequestBounds.paper_ray_bounds hp
    below pos_lo cash_lo
  have hi := interval raw OneFamilyPaperRequestBounds.paper_ray_bounds hp
    below pos_hi cash_hi
  have lab_lo := OneFamilyChainEndToEnd.label_iterate hp p B
  have lab_hi := OneFamilyChainEndToEnd.label_iterate hp q (9 * B - 1)
  exact (lab_lo.trans lo).trans (lab_hi.trans hi).symm

#print axioms live_of_meet
#print axioms drops_eq_false_of_live
#print axioms rowZero_S_of_live_meet
#print axioms family_arms_meet
#print axioms Q_of_priced_iterates

end CollatzConjecture.ArbitraryDelayLiveTransfer
