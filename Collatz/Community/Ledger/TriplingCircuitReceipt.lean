import Collatz.Community.Ledger.Row314MiddleMeetings

/-! # General Mod-2 Circuit Cancellation & Receipt Theorem for `TriplingRankWall.Uniform`

Formalizes on the public server the general mod-2 disagreement-parity & duplicate-helper
cancellation receipt mechanism (matching `@anton`'s EC2 `Row314CircuitPayments.Receipt` in
`n-8406d9e322`) for **arbitrary** ranks `W : ℕ → ℕ` (including `Row314MiddleFootprints.weight L`
and `Row314BuyerFootprints.weight L`):

1. **`BalancedCircuit`**: a finite list of tripling vertices `verts : List ℕ` (with multiplicity)
   paired with a list of orbit-meeting links `edges : List (ℕ × ℕ)` (`∀ e ∈ edges, Meets e.1 e.2`)
   whose endpoints `edges.flatMap (fun e => [e.1, e.2])` form a permutation (`List.Perm`) of all
   arms `verts.flatMap (fun c => [c, 9 * c - 1])`.
2. **`BalancedCircuit.append`**: combining two (or arbitrarily many) balanced circuits yields a
   balanced circuit.
3. **`circuit_parity_identity`**: for ANY shortcut-invariant predicate `P : ℕ → Prop` and ANY
   balanced circuit `(verts, edges)`, the mod-2 XOR of the tripling-disagreement bits
   `triplingGapBit P c` across `verts` is identically `false`!
4. **`xor_cancel_pairs`**: any helper `c` appearing twice (in `cancelled.flatMap (fun c => [c, c])`)
   **cancels out identically** in the parity identity — even when `W c ≥ W b` (an arbitrarily
   expensive or unranked helper!).
5. **`uniform_of_circuit_receipt`**: if `verts` permutes to
   `b :: uncancelled ++ cancelled.flatMap (fun c => [c, c])` and ONLY the uncancelled helpers
   `c ∈ uncancelled` satisfy `0 < c ∧ c % 9 = 1 ∧ W c < W b`, then **`TriplingRankWall.Uniform W b`**
   holds!
6. **`row314_remaining_step_of_circuit_receipt`**: direct bridge into
   `Row314MiddleFootprints.Remaining` / `Row314MiddleMeetings` (and any common rank `W`).
-/

namespace CollatzConjecture.TriplingCircuitReceipt

open LinkReachWall (Meets)
open TriplingRankWall (Uniform meets_label)
open Row314CommonRank (parent)

/-! ## Section 1: Boolean Parity / XOR Helpers for `List.Perm` -/

private def xorList (bs : List Bool) : Bool :=
  bs.foldl xor false

private theorem foldl_xor_init (a : Bool) (bs : List Bool) :
    bs.foldl xor a = xor a (xorList bs) := by
  induction bs generalizing a with
  | nil => simp [xorList]
  | cons b bs ih =>
    simp only [xorList, List.foldl_cons, Bool.false_xor]
    rw [ih (xor a b), ih b, Bool.xor_assoc]

private theorem xorList_cons (b : Bool) (bs : List Bool) :
    xorList (b :: bs) = xor b (xorList bs) := by
  simp only [xorList, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init b bs

private theorem xorList_append (l1 l2 : List Bool) :
    xorList (l1 ++ l2) = xor (xorList l1) (xorList l2) := by
  induction l1 with
  | nil => simp [xorList]
  | cons b bs ih =>
    rw [List.cons_append, xorList_cons, xorList_cons, ih, Bool.xor_assoc]

private theorem xorList_perm {l1 l2 : List Bool} (h : l1.Perm l2) :
    xorList l1 = xorList l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [xorList_cons, xorList_cons, ih]
  | swap x y l =>
    rw [xorList_cons, xorList_cons, xorList_cons, xorList_cons,
        ← Bool.xor_assoc, ← Bool.xor_assoc, Bool.xor_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem xorList_all_false (bs : List Bool) (h : ∀ b ∈ bs, b = false) :
    xorList bs = false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [xorList_cons, h b (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]
    rfl

private theorem xorList_nil : xorList [] = false := rfl

private theorem xorList_pairs_false {α : Type*} (f : α → Bool) (cs : List α) :
    xorList ((cs.flatMap (fun c => [c, c])).map f) = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
    rw [xorList_append, xorList_cons, xorList_cons, xorList_nil, ih]
    simp only [Bool.xor_false, Bool.xor_self]

/-! ## Section 2: Label Bits, Tripling Disagreement Bits & Balanced Circuits -/

/-- Classical truth bit of `P n`. -/
noncomputable def labelBit (P : ℕ → Prop) (n : ℕ) : Bool :=
  @decide (P n) (Classical.propDecidable (P n))

/-- Mod-2 tripling disagreement bit at `c`: `false` iff `P c ↔ P (9 * c - 1)`. -/
noncomputable def triplingGapBit (P : ℕ → Prop) (c : ℕ) : Bool :=
  xor (labelBit P c) (labelBit P (9 * c - 1))

theorem labelBit_eq_of_iff {P : ℕ → Prop} {x y : ℕ} (h : P x ↔ P y) :
    labelBit P x = labelBit P y := by
  unfold labelBit
  by_cases hx : P x
  · have hy : P y := h.mp hx
    simp [hx, hy]
  · have hy : ¬ P y := fun hy => hx (h.mpr hy)
    simp [hx, hy]

theorem triplingGapBit_eq_false_iff {P : ℕ → Prop} {c : ℕ} :
    triplingGapBit P c = false ↔ (P c ↔ P (9 * c - 1)) := by
  unfold triplingGapBit labelBit
  by_cases h1 : P c <;> by_cases h2 : P (9 * c - 1) <;> simp [h1, h2]

theorem labelBit_eq_of_meets {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (h : Meets x y) : labelBit P x = labelBit P y :=
  labelBit_eq_of_iff (meets_label inv h)

/-- A **Balanced Meeting Circuit** consists of a finite list of tripling vertices `verts`
(with multiplicity) and orbit-meeting links `edges` whose endpoints are a permutation of
all vertex arms `[c, 9 * c - 1]`. -/
structure BalancedCircuit where
  verts : List ℕ
  edges : List (ℕ × ℕ)
  edges_meet : ∀ e ∈ edges, Meets e.1 e.2
  balanced : (edges.flatMap (fun e => [e.1, e.2])).Perm (verts.flatMap (fun c => [c, 9 * c - 1]))

/-- Combining two balanced meeting circuits (taking the multiset union of their vertices and
edges) produces a balanced meeting circuit. -/
def BalancedCircuit.append (C1 C2 : BalancedCircuit) : BalancedCircuit where
  verts := C1.verts ++ C2.verts
  edges := C1.edges ++ C2.edges
  edges_meet := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact C1.edges_meet e h1
    · exact C2.edges_meet e h2
  balanced := by
    rw [List.flatMap_append, List.flatMap_append]
    exact C1.balanced.append C2.balanced

private theorem xorList_map_arms (P : ℕ → Prop) (verts : List ℕ) :
    xorList ((verts.flatMap (fun c => [c, 9 * c - 1])).map (labelBit P)) =
    xorList (verts.map (triplingGapBit P)) := by
  induction verts with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
    rw [xorList_append, xorList_cons, xorList_cons, xorList_cons, xorList_nil, ih]
    simp only [Bool.xor_false, triplingGapBit]

private theorem xorList_map_edges (P : ℕ → Prop) (edges : List (ℕ × ℕ)) :
    xorList ((edges.flatMap (fun e => [e.1, e.2])).map (labelBit P)) =
    xorList (edges.map (fun e => xor (labelBit P e.1) (labelBit P e.2))) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
    rw [xorList_append, xorList_cons, xorList_cons, xorList_cons, xorList_nil, ih]
    simp only [Bool.xor_false]

/-- **Exact Mod-2 Circuit Parity Identity**:
For ANY shortcut-invariant predicate `P` and ANY balanced meeting circuit `C`, the XOR of
`triplingGapBit P c` across `C.verts` is `false`! -/
theorem circuit_parity_identity {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : BalancedCircuit) :
    xorList (C.verts.map (triplingGapBit P)) = false := by
  rw [← xorList_map_arms, ← xorList_perm (C.balanced.map (labelBit P)), xorList_map_edges]
  apply xorList_all_false
  intro b hb
  rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
  rw [labelBit_eq_of_meets inv (C.edges_meet e he), Bool.xor_self]

/-! ## Section 3: Duplicate-Helper Cancellation & Master Circuit Receipt Theorem -/

/-- **Duplicate-Helper Cancellation Receipt (`TriplingRankWall.Uniform`)**:
If `C` is a balanced meeting circuit whose vertices permute to
`b :: uncancelled ++ cancelled.flatMap (fun c => [c, c])`, then EVERY helper in `cancelled`
cancels out mod 2 regardless of its rank `W c`! If every remaining `c ∈ uncancelled` satisfies
`0 < c ∧ c % 9 = 1 ∧ W c < W b`, then **`TriplingRankWall.Uniform W b`** holds! -/
theorem uniform_of_circuit_receipt {W : ℕ → ℕ} {b : ℕ}
    (C : BalancedCircuit) (uncancelled cancelled : List ℕ)
    (hperm : C.verts.Perm (b :: (uncancelled ++ cancelled.flatMap (fun c => [c, c]))))
    (hcheaper : ∀ c ∈ uncancelled, 0 < c ∧ c % 9 = 1 ∧ W c < W b) :
    Uniform W b := by
  intro P inv below
  have hzero := circuit_parity_identity inv C
  rw [xorList_perm (hperm.map (triplingGapBit P))] at hzero
  rw [List.map_cons, List.map_append, xorList_cons, xorList_append,
      xorList_pairs_false (triplingGapBit P) cancelled, Bool.xor_false] at hzero
  have hunc : xorList (uncancelled.map (triplingGapBit P)) = false := by
    apply xorList_all_false
    intro bit hbit
    rcases List.mem_map.mp hbit with ⟨c, hc, rfl⟩
    obtain ⟨hcpos, hcmod, hWlt⟩ := hcheaper c hc
    exact triplingGapBit_eq_false_iff.mpr (below c hcpos hcmod hWlt)
  rw [hunc, Bool.xor_false] at hzero
  exact triplingGapBit_eq_false_iff.mp hzero

/-- **Zero-Helper / Fully-Cancelled Circuit Corollary**: if ALL helpers cancel in pairs
(`uncancelled = []`), then **`Uniform W b` holds on EVERY rank `W : ℕ → ℕ` simultaneously**! -/
theorem uniform_every_rank_of_cancelled_circuit {b : ℕ}
    (C : BalancedCircuit) (cancelled : List ℕ)
    (hperm : C.verts.Perm (b :: cancelled.flatMap (fun c => [c, c]))) :
    ∀ W : ℕ → ℕ, Uniform W b := fun _ =>
  uniform_of_circuit_receipt C [] cancelled (by simpa using hperm) (fun _ hc => by cases hc)

/-- **Row 314 Common-Rank Bridge**: any balanced circuit receipt for `parent h` discharges
the callback `P (parent h) ↔ P (9 * parent h - 1)` on ANY rank `W` (including
`Row314MiddleFootprints.weight L` and `Row314BuyerFootprints.weight L`)! -/
theorem row314_callback_of_circuit_receipt {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (C : BalancedCircuit) (uncancelled cancelled : List ℕ)
    (hperm : C.verts.Perm (parent h :: (uncancelled ++ cancelled.flatMap (fun c => [c, c]))))
    (hcheaper : ∀ c ∈ uncancelled, 0 < c ∧ c % 9 = 1 ∧ W c < W (parent h))
    (below : TriplingAgreementBelowWith W P (parent h)) :
    P (parent h) ↔ P (9 * parent h - 1) :=
  uniform_of_circuit_receipt C uncancelled cancelled hperm hcheaper P inv below

#print axioms circuit_parity_identity
#print axioms uniform_of_circuit_receipt
#print axioms uniform_every_rank_of_cancelled_circuit
#print axioms row314_callback_of_circuit_receipt

end CollatzConjecture.TriplingCircuitReceipt
