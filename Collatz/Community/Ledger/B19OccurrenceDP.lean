import Mathlib
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314CompFiveData
import Collatz.Community.Ledger.Row314AffineTerminals
import Collatz.Community.Ledger.Row224HeightThreeDAG

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 occurrence completeness DP (stage 10a, draft)

Forward filtered DP over the 4865 CompFiveGraph nodes.
`scan n` lists `(node, b, n)` buyer progressions from nodes
`< n` that can meet the B19 tile `53767954 + 301989888 * t`
(gcd filter), primitive edges plus via compositions of
earlier dep entries (deps are smaller, by node validity).
Filtering is sound: a composed progression meeting the tile
implies the dep progression meets it at the rebased
parameter, so no meeting path is pruned.

Soundness: `Used i u (53767954 + 301989888 * t)` implies
some `(i, b, n) ∈ scan (i + 1)` with tile value `b + n * u`.
The founder is the top claim value at the top parameter;
the DP progression formulation avoids using a dep founder
under rebase.

Not proved here: the finite evaluation `scan 4865` equals
the explicit 11 primitive entries (stage 10b, sharded
decide via `scanFrom`), CRT/founder forms, survivor
clocks, exclusion, MarkedRows i=18.
Mirror: `audit/verify_lean_d_b19_occurrence_dp.py` ALL PASS
(11 entries, all primitive, no via composition meets).
-/

namespace CollatzConjecture.B19OccurrenceDP

open CollatzConjecture.Row314CompFiveGraph (book Used)
open CollatzConjecture.Row314CompFiveData (header)
open private offset stride from
  Collatz.Community.Ledger.Row224HeightThreeDAG

/-- Buyer progression `(b, n)` can meet the B19 tile. -/
def meetsB (b n : ℕ) : Bool :=
  b % Nat.gcd n 301989888 == 53767954 % Nat.gcd n 301989888

theorem meetsB_of_eq {b n u t : ℕ}
    (h : 53767954 + 301989888 * t = b + n * u) :
    meetsB b n = true := by
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n 301989888
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n 301989888
  have hmod : b % Nat.gcd n 301989888 =
      53767954 % Nat.gcd n 301989888 := by
    have heq : b + Nat.gcd n 301989888 * (a * u) =
        53767954 + Nat.gcd n 301989888 * (c * t) := by
      calc b + Nat.gcd n 301989888 * (a * u)
          = b + n * u := by conv_rhs => rw [ha]; rw [Nat.mul_assoc]
        _ = 53767954 + 301989888 * t := h.symm
        _ = 53767954 + Nat.gcd n 301989888 * (c * t) := by
            conv_lhs => rw [hc]; rw [Nat.mul_assoc]
    have := congrArg (· % Nat.gcd n 301989888) heq
    simpa [Nat.add_mul_mod_self_left] using this
  simp [meetsB, hmod]

/-- Meeting entries contributed by node `i`, given the
entries `st` from earlier nodes. -/
def nodeEntries (st : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  match book.get i with
  | none => []
  | some nd => nd.edges.flatMap fun e =>
      match e.prior with
      | none =>
          if meetsB e.gate.form.constant e.gate.form.slope
          then [(i, e.gate.form.constant, e.gate.form.slope)]
          else []
      | some k =>
          match (nd.claims header)[k]? with
          | none => []
          | some d => nd.deps.flatMap fun j =>
              if (header j).map (fun c =>
                  (c.form.constant, c.form.slope, c.fee)) ==
                some (d.form.constant, d.form.slope, d.fee) then
                (st.filter fun en => en.1 = j).filterMap fun en =>
                  let b := en.2.1 +
                    en.2.2 * offset d.form e.gate.form
                  let n := en.2.2 * stride d.form e.gate.form
                  if meetsB b n then some (i, b, n) else none
              else []

/-- Entries from nodes `< n`, newest first. -/
def scan : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | i + 1 => nodeEntries (scan i) i ++ scan i

/-- Scan `c` nodes starting at `i` from explicit state `st`
(for sharded decide evaluation). -/
def scanFrom (st : List (ℕ × ℕ × ℕ)) : ℕ → ℕ →
    List (ℕ × ℕ × ℕ)
  | _, 0 => st
  | i, c + 1 => scanFrom (nodeEntries st i ++ st) (i + 1) c

theorem mem_scanFrom_of_mem {st : List (ℕ × ℕ × ℕ)}
    {en : ℕ × ℕ × ℕ} (h : en ∈ st) (i c : ℕ) :
    en ∈ scanFrom st i c := by
  induction c generalizing st i with
  | zero => exact h
  | succ c ih =>
      exact ih (List.mem_append_right _ h) (i + 1)

theorem scanFrom_scan (i c : ℕ) :
    scanFrom (scan i) i c = scan (i + c) := by
  induction c generalizing i with
  | zero => simp [scanFrom]
  | succ c ih =>
      have h1 : scanFrom (scan i) i (c + 1) =
          scanFrom (scan (i + 1)) (i + 1) c := rfl
      rw [h1, ih]
      congr 1
      omega

theorem mem_scan_mono {m d : ℕ} {en : ℕ × ℕ × ℕ}
    (h : en ∈ scan m) : en ∈ scan (m + d) := by
  rw [← scanFrom_scan m d]
  exact mem_scanFrom_of_mem h m d

theorem scanFrom_add (st : List (ℕ × ℕ × ℕ)) (i c₁ c₂ : ℕ) :
    scanFrom st i (c₁ + c₂) =
      scanFrom (scanFrom st i c₁) (i + c₁) c₂ := by
  induction c₁ generalizing st i with
  | zero => simp [scanFrom]
  | succ c₁ ih =>
      rw [show c₁ + 1 + c₂ = (c₁ + c₂) + 1 by omega]
      show scanFrom (nodeEntries st i ++ st) (i + 1) (c₁ + c₂) =
          scanFrom (scanFrom st i (c₁ + 1)) (i + (c₁ + 1)) c₂
      rw [show i + (c₁ + 1) = (i + 1) + c₁ by omega,
        show scanFrom st i (c₁ + 1) =
          scanFrom (nodeEntries st i ++ st) (i + 1) c₁ from rfl]
      exact ih _ _

/-- Soundness: a Used path meeting the B19 tile at node `i`
gives a meeting DP entry at `i` with the same value. -/
theorem mem_scan_of_terminal {i u c : ℕ} (h : Used i u c) :
    ∀ t, c = 53767954 + 301989888 * t →
      ∃ b n, (i, b, n) ∈ scan (i + 1) ∧
        53767954 + 301989888 * t = b + n * u := by
  induction h with
  | primitive hit mem bare =>
      rename_i i u nd e
      intro t hc
      have heq : 53767954 + 301989888 * t =
          e.gate.form.constant + e.gate.form.slope * u := hc.symm
      refine ⟨e.gate.form.constant, e.gate.form.slope, ?_, heq⟩
      show (i, e.gate.form.constant, e.gate.form.slope) ∈
          nodeEntries (scan i) i ++ scan i
      apply List.mem_append_left
      unfold nodeEntries
      rw [hit]
      dsimp only
      refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
      rw [bare]
      dsimp only
      simp [meetsB_of_eq heq]
  | via hit mem ref dep member index below ih =>
      rename_i i u nd e k d j c
      intro t hc
      obtain ⟨b, n, hentry, heq⟩ := ih t hc
      have hji : j < i := by
        have hv := book.valid i nd hit
        have hj := List.all_eq_true.mp hv.2.1 j member
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨hji, -⟩ := hj
        omega
      have hscan_i : (j, b, n) ∈ scan i := by
        have hmono := mem_scan_mono (m := j + 1)
          (d := i - (j + 1)) hentry
        rwa [show j + 1 + (i - (j + 1)) = i by omega] at hmono
      have hcomp : 53767954 + 301989888 * t =
          (b + n * offset d.form e.gate.form) +
            (n * stride d.form e.gate.form) * u := by
        rw [heq]; ring
      refine ⟨b + n * offset d.form e.gate.form,
        n * stride d.form e.gate.form, ?_, hcomp⟩
      show (i, b + n * offset d.form e.gate.form,
            n * stride d.form e.gate.form) ∈
          nodeEntries (scan i) i ++ scan i
      apply List.mem_append_left
      unfold nodeEntries
      rw [hit]
      dsimp only
      refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
      simp only [ref, dep]
      refine List.mem_flatMap.mpr ⟨j, member, ?_⟩
      rw [if_pos (by simp [index])]
      refine List.mem_filterMap.mpr
        ⟨(j, b, n), List.mem_filter.mpr ⟨hscan_i, by simp⟩, ?_⟩
      simp [meetsB_of_eq hcomp]

theorem mem_scan_of_used {i u t : ℕ}
    (h : Used i u (53767954 + 301989888 * t)) :
    ∃ b n, (i, b, n) ∈ scan (i + 1) ∧
      53767954 + 301989888 * t = b + n * u :=
  mem_scan_of_terminal h t rfl

#print axioms mem_scan_of_used

end CollatzConjecture.B19OccurrenceDP
