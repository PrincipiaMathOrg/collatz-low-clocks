import Collatz.Community.Ledger.TriplingCircuitReceipt

/-! # Kernel-Verified Parametric Affine Circuit Factory & Multi-Circuit Cancellation

Builds a plug-and-play `decide +kernel` verifier and algebraic cancellation combinators on top
of `TriplingCircuitReceipt` (`BalancedCircuit` / `uniform_of_circuit_receipt`), enabling any
parametric affine family of overlapping helper chains or multi-edge circuits (such as the
6-edge Floor circuits of `@anton`'s `n-8406d9e322`) to discharge `TriplingRankWall.Uniform W`
on ANY rank `W : ℕ → ℕ` (including `Row314MiddleFootprints.weight L` and
`Row314BuyerFootprints.weight L`) with ZERO rank inequalities on cancelled expensive helpers:

1. **`twoCircuit_cancel_one`**: if `C1` has vertex multiset `b :: e :: U1` and `C2` has vertex
   multiset `e :: U2`, then appending `C1.append C2` cancels the shared helper `e` mod 2
   **regardless of `W e`** (even when `W e ≥ W b`!), discharging `Uniform W b` using ONLY
   `W c < W b` on `c ∈ U1 ++ U2`!
2. **`multiset_perm_of_count_eq`**: pure decidable `List.Perm` checker (`permDec l1 l2 : Bool`)
   comparing occurrence counts across `l1 ++ l2`, so arbitrary arm/vertex permutations in
   parametric affine circuits are verified in one `by decide +kernel` step!
3. **`AffineCircuit` & `AffineCircuit.valid`**: kernel-checkable structure specifying:
   - caller affine progression `caller : ℕ × ℕ` (`b0 + bs * s`),
   - parametric vertices `verts`, `uncancelled`, `cancelled : List (ℕ × ℕ)`,
   - parametric affine meeting edges `edges : List AffineEdge`,
   checked by `AffineCircuit.valid : Bool`.
4. **`affineCircuit_uniform`**: ANY `C : AffineCircuit` with `C.valid = true` immediately
   discharges **`TriplingRankWall.Uniform W (C.caller.1 + C.caller.2 * s)`** for EVERY `s : ℕ`
   as soon as the **uncancelled** helpers satisfy `W (c.1 + c.2 * s) < W (C.caller.1 + C.caller.2 * s)`
   (with ZERO rank constraints on any cancelled helper!).
-/

namespace CollatzConjecture.TriplingCircuitAffineFactory

open LinkReachWall (Meets)
open TriplingRankWall (Uniform)
open TriplingCircuitReceipt (BalancedCircuit uniform_of_circuit_receipt)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

/-! ## Section 1: Multi-Circuit Combinator (`twoCircuit_cancel_one`) -/

/-- **Two-Circuit Expensive-Helper Cancellation**:
If balanced circuit `C1` connects `b` to `e :: U1` and balanced circuit `C2` connects `e` to `U2`,
then `C1.append C2` cancels `e` mod 2 with **ZERO rank requirement on `e`** (even if `W e ≥ W b`),
discharging `TriplingRankWall.Uniform W b` using ONLY `W c < W b` for `c ∈ U1 ++ U2`! -/
theorem twoCircuit_cancel_one {W : ℕ → ℕ} {b e : ℕ}
    (C1 C2 : BalancedCircuit) (U1 U2 : List ℕ)
    (h1 : C1.verts.Perm (b :: e :: U1))
    (h2 : C2.verts.Perm (e :: U2))
    (hcheaper : ∀ c ∈ U1 ++ U2, 0 < c ∧ c % 9 = 1 ∧ W c < W b) :
    Uniform W b := by
  have hperm : (C1.append C2).verts.Perm (b :: ((U1 ++ U2) ++ [e].flatMap (fun x => [x, x]))) := by
    simp only [BalancedCircuit.append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hp1 : (C1.verts ++ C2.verts).Perm ((b :: e :: U1) ++ (e :: U2)) := h1.append h2
    have hp2 : ((b :: e :: U1) ++ (e :: U2)).Perm (b :: ((U1 ++ U2) ++ [e, e])) := by
      simp only [List.cons_append]
      apply List.Perm.cons b
      -- Need: (e :: (U1 ++ (e :: U2))).Perm ((U1 ++ U2) ++ [e, e])
      have ha : (e :: (U1 ++ (e :: U2))).Perm (U1 ++ (e :: e :: U2)) := by
        have hswap : (e :: U1).Perm (U1 ++ [e]) := (List.perm_append_singleton e U1).symm
        have hstep : ((e :: U1) ++ (e :: U2)).Perm ((U1 ++ [e]) ++ (e :: U2)) :=
          hswap.append_right (e :: U2)
        simpa [List.append_assoc] using hstep
      have hb : (U1 ++ (e :: e :: U2)).Perm ((U1 ++ U2) ++ [e, e]) := by
        have hswap1 : (e :: e :: U2).Perm (e :: (U2 ++ [e])) :=
          List.Perm.cons e (List.perm_append_singleton e U2).symm
        have hswap2 : (e :: (U2 ++ [e])).Perm ((U2 ++ [e]) ++ [e]) :=
          (List.perm_append_singleton e (U2 ++ [e])).symm
        have hswap : (e :: e :: U2).Perm (U2 ++ [e, e]) := by
          have := hswap1.trans hswap2
          simpa [List.append_assoc] using this
        have hleft := hswap.append_left U1
        simpa [List.append_assoc] using hleft
      exact ha.trans hb
    exact hp1.trans hp2
  exact uniform_of_circuit_receipt (C1.append C2) (U1 ++ U2) [e] hperm hcheaper

/-! ## Section 2: Decidable `List.Perm` Checker for Kernel Verification -/

/-- Decidable permutation test via exact element counts across `l1 ++ l2`. -/
def permDec {α : Type*} [BEq α] (l1 l2 : List α) : Bool :=
  (l1 ++ l2).all (fun x => l1.count x == l2.count x)

theorem perm_of_permDec {α : Type*} [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (h : permDec l1 l2 = true) : l1.Perm l2 := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l1 ++ l2
  · have hEq := List.all_eq_true.mp h a ha
    exact beq_iff_eq.mp hEq
  · have h1 : a ∉ l1 := fun hm => ha (List.mem_append.mpr (Or.inl hm))
    have h2 : a ∉ l2 := fun hm => ha (List.mem_append.mpr (Or.inr hm))
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

/-! ## Section 3: Kernel-Checkable Parametric Affine Circuit Factory -/

/-- A single parametric affine orbit-meeting edge `shortcutStep^[i] (a0 + as * s) = shortcutStep^[j] (b0 + bs * s)`. -/
structure AffineEdge where
  a0 : ℕ
  as : ℕ
  b0 : ℕ
  bs : ℕ
  i : ℕ
  j : ℕ
  deriving DecidableEq

def AffineEdge.valid (e : AffineEdge) : Bool :=
  decide ((⟨e.a0, e.as⟩ : TriplingLowerAffineForm).Joins ⟨e.b0, e.bs⟩ e.i e.j)

theorem AffineEdge.meets_of_valid {e : AffineEdge} (hv : e.valid = true) (s : ℕ) :
    Meets (e.a0 + e.as * s) (e.b0 + e.bs * s) := by
  have hj : (⟨e.a0, e.as⟩ : TriplingLowerAffineForm).Joins ⟨e.b0, e.bs⟩ e.i e.j :=
    of_decide_eq_true hv
  obtain ⟨left, right, head, rate⟩ := hj
  refine ⟨e.i, e.j, ?_⟩
  have h1 := iterate_value ⟨e.a0, e.as⟩ e.i s left
  have h2 := iterate_value ⟨e.b0, e.bs⟩ e.j s right
  dsimp only [TriplingLowerAffineForm.value] at h1 h2
  rw [h1, h2, head, rate]

/-- Parametric affine circuit family `(caller, verts, uncancelled, cancelled, edges)`
checked completely by `AffineCircuit.valid : Bool`. -/
structure AffineCircuit where
  caller : ℕ × ℕ
  verts : List (ℕ × ℕ)
  uncancelled : List (ℕ × ℕ)
  cancelled : List (ℕ × ℕ)
  edges : List AffineEdge
  deriving DecidableEq

/-- Affine upper arm `9 * (c0 + cs * s) - 1 = (9 * c0 - 1) + (9 * cs) * s` (valid when `1 ≤ c0`). -/
def upperPair (c : ℕ × ℕ) : ℕ × ℕ :=
  (9 * c.1 - 1, 9 * c.2)

def AffineCircuit.valid (C : AffineCircuit) : Bool :=
  C.edges.all AffineEdge.valid &&
  C.verts.all (fun c => decide (1 ≤ c.1)) &&
  C.uncancelled.all (fun c => decide (0 < c.1 ∧ c.1 % 9 = 1 ∧ c.2 % 9 = 0)) &&
  permDec (C.edges.flatMap (fun e => [(e.a0, e.as), (e.b0, e.bs)]))
          (C.verts.flatMap (fun c => [c, upperPair c])) &&
  permDec C.verts (C.caller :: (C.uncancelled ++ C.cancelled.flatMap (fun c => [c, c])))

private def evalPair (s : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 + p.2 * s

private theorem evalPair_upper {c : ℕ × ℕ} (hc : 1 ≤ c.1) (s : ℕ) :
    evalPair s (upperPair c) = 9 * evalPair s c - 1 := by
  dsimp only [evalPair, upperPair]
  have hmul : 9 * c.2 * s = 9 * (c.2 * s) := by ring
  omega

private theorem flatMap_eval_edges (edges : List AffineEdge) (s : ℕ) :
    ((edges.map (fun e => (evalPair s (e.a0, e.as), evalPair s (e.b0, e.bs)))).flatMap
      (fun e => [e.1, e.2])) =
    (edges.flatMap (fun e => [(e.a0, e.as), (e.b0, e.bs)])).map (evalPair s) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, ih]

private theorem flatMap_eval_verts (verts : List (ℕ × ℕ)) (hpos : ∀ c ∈ verts, 1 ≤ c.1) (s : ℕ) :
    ((verts.map (evalPair s)).flatMap (fun c => [c, 9 * c - 1])) =
    (verts.flatMap (fun c => [c, upperPair c])).map (evalPair s) := by
  induction verts with
  | nil => rfl
  | cons c cs ih =>
    have hc : 1 ≤ c.1 := hpos c (List.mem_cons.mpr (Or.inl rfl))
    have hcs : ∀ x ∈ cs, 1 ≤ x.1 := fun x hx => hpos x (List.mem_cons.mpr (Or.inr hx))
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil,
      evalPair_upper hc s, ih hcs]

private theorem flatMap_eval_cancel (cs : List (ℕ × ℕ)) (s : ℕ) :
    ((cs.map (evalPair s)).flatMap (fun c => [c, c])) =
    (cs.flatMap (fun c => [c, c])).map (evalPair s) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, ih]

/-- **Kernel-Verified Parametric Affine Circuit Receipt Theorem**:
For ANY `C : AffineCircuit` passing `C.valid = true`, ANY rank `W : ℕ → ℕ`, and ANY parameter
`s : ℕ`, if every **uncancelled** helper `c ∈ C.uncancelled` is `W`-cheaper than the caller
(`W (c.1 + c.2 * s) < W (C.caller.1 + C.caller.2 * s)`), then
**`TriplingRankWall.Uniform W (C.caller.1 + C.caller.2 * s)`** holds — with ZERO rank
constraints on ANY cancelled helper in `C.cancelled`! -/
theorem affineCircuit_uniform {C : AffineCircuit} (hv : C.valid = true)
    {W : ℕ → ℕ} {s : ℕ}
    (hcheaper : ∀ c ∈ C.uncancelled, W (c.1 + c.2 * s) < W (C.caller.1 + C.caller.2 * s)) :
    Uniform W (C.caller.1 + C.caller.2 * s) := by
  unfold AffineCircuit.valid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨hEdges, hPos⟩, hUnc⟩, hBal⟩, hVertPerm⟩ := hv
  have hPos' : ∀ c ∈ C.verts, 1 ≤ c.1 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp hPos c hc)
  let instEdges := C.edges.map (fun e => (evalPair s (e.a0, e.as), evalPair s (e.b0, e.bs)))
  let BC : BalancedCircuit :=
    { verts := C.verts.map (evalPair s)
      edges := instEdges
      edges_meet := fun e he => by
        rcases List.mem_map.mp he with ⟨ae, hae, rfl⟩
        exact AffineEdge.meets_of_valid (List.all_eq_true.mp hEdges ae hae) s
      balanced := by
        dsimp only [instEdges]
        rw [flatMap_eval_edges, flatMap_eval_verts C.verts hPos' s]
        exact (perm_of_permDec hBal).map (evalPair s) }
  have hperm : BC.verts.Perm
      (evalPair s C.caller ::
        (C.uncancelled.map (evalPair s) ++ (C.cancelled.map (evalPair s)).flatMap (fun c => [c, c]))) := by
    dsimp only [BC]
    rw [flatMap_eval_cancel, ← List.map_append, ← List.map_cons]
    exact (perm_of_permDec hVertPerm).map (evalPair s)
  have hcheap : ∀ c ∈ C.uncancelled.map (evalPair s),
      0 < c ∧ c % 9 = 1 ∧ W c < W (evalPair s C.caller) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    have hpv : 0 < p.1 ∧ p.1 % 9 = 1 ∧ p.2 % 9 = 0 :=
      of_decide_eq_true (List.all_eq_true.mp hUnc p hp)
    refine ⟨by dsimp only [evalPair]; omega, ?_, hcheaper p hp⟩
    dsimp only [evalPair]
    rw [Nat.add_mod, Nat.mul_mod, hpv.2.2, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, hpv.2.1]
  exact uniform_of_circuit_receipt BC (C.uncancelled.map (evalPair s)) (C.cancelled.map (evalPair s))
    hperm hcheap

#print axioms twoCircuit_cancel_one
#print axioms perm_of_permDec
#print axioms affineCircuit_uniform

end CollatzConjecture.TriplingCircuitAffineFactory
