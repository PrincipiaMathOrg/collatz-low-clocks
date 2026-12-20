import Collatz.Community.Ledger.TriplingCircuitAffineFactory

/-! # Arbitrary-Depth Mod-2 Circuit Closure & `Row314MiddleFootprints` Equivalence

Upgrades `TriplingCircuitReceipt` (`BalancedCircuit` / `uniform_of_circuit_receipt`) and
`Row314MiddleMeetings` (`open_steps_iff_explicit_meets`) to **arbitrary-depth mod-2 circuit
closure** (`CircuitDischarged W b x`):

1. **`BalancedCircuit.singleton`**: any direct orbit meeting `Meets b (9 * b - 1)` is a 1-vertex,
   1-edge `BalancedCircuit`.
2. **`BalancedCircuit.concat`**: folds ANY finite list of balanced circuits `Cs : List BalancedCircuit`
   into a single `BalancedCircuit` (taking multiset union of vertices and edges).
3. **`CircuitDischarged W b x`**: inductive closure of the `W`-cheaper helpers `{c | 0 < c ∧ c % 9 = 1 ∧ W c < W b}`
   under arbitrary balanced circuits with duplicate-helper mod-2 cancellation — allowing
   **arbitrarily deep trees/DAGs of expensive intermediate helpers** (`W e ≥ W b`) to cancel
   automatically!
4. **`uniform_of_circuitDischarged`**: `CircuitDischarged W b b → TriplingRankWall.Uniform W b`
   on **ANY rank `W : ℕ → ℕ`** (including `Row314MiddleFootprints.weight L` and
   `Row314BuyerFootprints.weight L`).
5. **`collatz_iff_circuitDischarged` & `open_steps_iff_circuitDischarged`** (`2 ^ 77 < L`):
   Full Collatz (`∀ n > 0, ReachesOne n`) — and equivalently `NoNontrivialCycle ∧ NoDivergentOrbit` —
   holds **if and only if** every explicit unpaid Row 314 caller `h` satisfies
   `CircuitDischarged (Row314MiddleFootprints.weight L) (parent h) (parent h)`!
6. **`remaining_elim_circuitDischarged`**: eliminates any family `S : ℕ → Prop` discharged by
   arbitrary-depth circuit receipts directly from `Row314MiddleFootprints.Remaining L P`.
-/

namespace CollatzConjecture.TriplingCircuitLedgerBridge

open LinkReachWall (Meets)
open TriplingRankWall (Uniform)
open TriplingCircuitReceipt (BalancedCircuit uniform_of_circuit_receipt)
open Row314CommonRank (Paid)
open Row314TariffBottom (parent)
open Row314MiddleFootprints (Explicit Remaining weight collatz_iff_remaining open_steps_iff_remaining)

/-! ## Section 1: Circuit Combinators (`empty`, `singleton`, `concat`) -/

/-- Empty balanced circuit (0 vertices, 0 edges). -/
def emptyCircuit : BalancedCircuit where
  verts := []
  edges := []
  edges_meet := fun _ h => by cases h
  balanced := List.Perm.nil

/-- 1-vertex, 1-edge balanced circuit from a direct meeting `Meets b (9 * b - 1)`. -/
def singletonCircuit {b : ℕ} (hm : Meets b (9 * b - 1)) : BalancedCircuit where
  verts := [b]
  edges := [(b, 9 * b - 1)]
  edges_meet := fun e he => by
    rcases List.mem_singleton.mp he with rfl
    exact hm
  balanced := by simp

/-- Multiset union of an arbitrary finite list of balanced circuits. -/
def concatCircuits : List BalancedCircuit → BalancedCircuit
  | [] => emptyCircuit
  | C :: Cs => C.append (concatCircuits Cs)

theorem concatCircuits_verts (Cs : List BalancedCircuit) :
    (concatCircuits Cs).verts = Cs.flatMap BalancedCircuit.verts := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    simp only [concatCircuits, BalancedCircuit.append, List.flatMap_cons, ih]

/-! ## Section 2: Arbitrary-Depth Mod-2 Circuit Closure (`CircuitDischarged`) -/

/-- `CircuitDischarged W b x` holds when `x` is in the arbitrary-depth closure of the
`W`-cheaper helpers `{c | 0 < c ∧ c % 9 = 1 ∧ W c < W b}` under balanced meeting circuits
with mod-2 duplicate-pair cancellation (allowing arbitrarily many intermediate expensive
vertices with `W e ≥ W b`!). -/
inductive CircuitDischarged (W : ℕ → ℕ) (b : ℕ) : ℕ → Prop
  | cheaper {x : ℕ} (hpos : 0 < x) (hmod : x % 9 = 1) (hW : W x < W b) :
      CircuitDischarged W b x
  | circuit {x : ℕ} (C : BalancedCircuit) (uncancelled cancelled : List ℕ)
      (hperm : C.verts.Perm (x :: (uncancelled ++ cancelled.flatMap (fun c => [c, c]))))
      (hmod_unc : ∀ c ∈ uncancelled, 0 < c ∧ c % 9 = 1)
      (hsub : ∀ c ∈ uncancelled, CircuitDischarged W b c) :
      CircuitDischarged W b x

/-- Direct `Meets x (9 * x - 1)` is immediately `CircuitDischarged` on every rank `W`. -/
theorem CircuitDischarged.of_meets {W : ℕ → ℕ} {b x : ℕ} (hm : Meets x (9 * x - 1)) :
    CircuitDischarged W b x :=
  CircuitDischarged.circuit (singletonCircuit hm) [] []
    (by simp [singletonCircuit]) (fun _ h => by cases h) (fun _ h => by cases h)

private theorem iff_of_circuitDischarged {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) :
    ∀ {x : ℕ}, CircuitDischarged W b x → (P x ↔ P (9 * x - 1))
  | _, CircuitDischarged.cheaper hpos hmod hW => below _ hpos hmod hW
  | x, CircuitDischarged.circuit C uncancelled cancelled hperm hmod_unc hsub => by
      by_cases hx : x ∈ uncancelled
      · exact iff_of_circuitDischarged inv below (hsub x hx)
      · let W' : ℕ → ℕ := fun n => if n ∈ uncancelled then 0 else 1
        have hcheaper' : ∀ c ∈ uncancelled, 0 < c ∧ c % 9 = 1 ∧ W' c < W' x := by
          intro c hc
          obtain ⟨hpos, hmod⟩ := hmod_unc c hc
          refine ⟨hpos, hmod, ?_⟩
          dsimp only [W']
          simp [hc, hx]
        have below' : TriplingAgreementBelowWith W' P x := by
          intro c _ _ hlt
          dsimp only [W'] at hlt
          by_cases hc : c ∈ uncancelled
          · exact iff_of_circuitDischarged inv below (hsub c hc)
          · simp [hc, hx] at hlt
        exact uniform_of_circuit_receipt C uncancelled cancelled hperm hcheaper' P inv below'

/-- **Master Arbitrary-Depth Circuit-Closure Theorem**:
If `CircuitDischarged W b b` holds (via an arbitrarily deep tree/DAG of overlapping balanced
circuits cancelling expensive intermediate helpers mod 2), then **`TriplingRankWall.Uniform W b`**! -/
theorem uniform_of_circuitDischarged {W : ℕ → ℕ} {b : ℕ} (hd : CircuitDischarged W b b) :
    Uniform W b := fun _ inv below =>
  iff_of_circuitDischarged inv below hd

/-! ## Section 3: Exact `Row314MiddleFootprints` Equivalence (`NoNontrivialCycle ∧ NoDivergentOrbit`) -/

/-- **Elimination Rule on `Row314MiddleFootprints.Remaining`**: any family `S : ℕ → Prop`
discharged by arbitrary-depth circuit receipts is unconditionally removed from `Remaining L P`. -/
theorem remaining_elim_circuitDischarged {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (S : ℕ → Prop) (hS : ∀ h, S h → CircuitDischarged (weight L) (parent h) (parent h))
    (rest : ∀ h, Explicit h → ¬ Paid (weight L) h → ¬ S h →
      TriplingAgreementBelowWith (weight L) P (parent h) →
        (P (parent h) ↔ P (9 * parent h - 1))) :
    Remaining L P := by
  intro h tight sp six paid extra below
  by_cases hs : S h
  · exact uniform_of_circuitDischarged (hS h hs) P inv below
  · exact rest h ⟨tight, sp, six, extra⟩ paid hs below

/-- **Collatz ⇔ Arbitrary-Depth Circuit-Discharged on Explicit Unpaid Row 314 Callers** (`L > 2^77`). -/
theorem collatz_iff_circuitDischarged {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      ∀ h, Explicit h → ¬ Paid (weight L) h →
        CircuitDischarged (weight L) (parent h) (parent h) := by
  constructor
  · intro all h _ _
    exact CircuitDischarged.of_meets
      (TriplingRankWall.meets_of_collatz all _ (by unfold parent; omega))
  · intro hd
    refine (collatz_iff_remaining big).mpr ?_
    intro h tight sp six paid extra below
    exact uniform_of_circuitDischarged (hd h ⟨tight, sp, six, extra⟩ paid)
      ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant below

/-- **Both Official Open Steps (`NoNontrivialCycle ∧ NoDivergentOrbit`) ⇔
Arbitrary-Depth Circuit-Discharged on Explicit Unpaid Row 314 Callers** (`L > 2^77`). -/
theorem open_steps_iff_circuitDischarged {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Explicit h → ¬ Paid (weight L) h →
        CircuitDischarged (weight L) (parent h) (parent h) :=
  (open_steps_iff_remaining big).trans
    ((collatz_iff_remaining big).symm.trans (collatz_iff_circuitDischarged big))

#print axioms concatCircuits_verts
#print axioms uniform_of_circuitDischarged
#print axioms remaining_elim_circuitDischarged
#print axioms collatz_iff_circuitDischarged
#print axioms open_steps_iff_circuitDischarged

end CollatzConjecture.TriplingCircuitLedgerBridge
