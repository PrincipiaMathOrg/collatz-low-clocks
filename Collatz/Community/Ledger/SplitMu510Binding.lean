-- [lean-i] land6: land5 ff29b084 failed only in cvals_sorted
-- (pairwise_mergeSort imp mismatch, List.Pairwise.eq_of_perm unknown;
-- first-chains do not suppress unknown-identifier errors). Replaced
-- mergeSort statement by sortedCvals literal + mem-iff (decidable
-- bounded-forall membership; land6 Nodup.perm signature wrong) + Pairwise/length by decide;
-- gaps_list on sortedCvals. All other statements identical.
-- Consumer 6474. Coverage/Gamma NOT established.
import Mathlib

/-! [lean-i] SplitMu510 binding finite algebra, stage 1 (lean-35b38c546cf8).
c(s,A) = 25A - 549s/100, R = 1049/40; scaled c100 = 2500A - 549s, so
|c| <= R iff |c100| <= 2622. Binding pairs: s in [8,25], |c100| <= 2622.
Consumer lean-647421c29819 grouping. Coverage/Gamma NOT established.
k4/k5 tuple counts split to follow-on (kernel decide infeasible). -/

namespace CollatzConjecture.SplitMu510Binding

def bindingPairs : List (Nat × Nat) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def c100 (p : Nat × Nat) : Int := 2500 * p.2 - 549 * p.1

def cvals : List Int := bindingPairs.map c100

theorem cvals_eq : cvals = [-1892, 608, -2441, 59, 2559, -490, 2010, -1039, 1461, -1588, 912, -2137, 363, -186, 2314, -735, 1765, -1284, 1216, -1833, 667, -2382, 118, 2618, -431, 2069, -980, 1520, -1529, 971, -2078, 422, -127, 2373, -676, 1824, -1225, 1275] := by decide

theorem pairs_length : bindingPairs.length = 38 := by decide

theorem cvals_length : cvals.length = 38 := by decide

theorem cvals_nodup : cvals.Nodup := by decide

theorem binding_bound : ∀ p ∈ bindingPairs, |c100 p| ≤ 2622 := by decide

theorem binding_complete : ∀ s ∈ List.range 26, ∀ A ∈ List.range 12,
    8 ≤ s → |2500 * (A : Int) - 549 * s| ≤ 2622 → (s, A) ∈ bindingPairs := by
  decide

theorem per_s_counts : (List.range 18).map
    (fun i => (bindingPairs.filter (fun p => p.1 = i + 8)).length)
    = [2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2] := by decide

theorem sign_counts : (cvals.filter (fun c => 0 < c)).length = 20 ∧
    (cvals.filter (fun c => c = 0)).length = 0 ∧
    (cvals.filter (fun c => c < 0)).length = 18 := by decide

theorem nearest_sign : (59 : Int) ∈ cvals ∧ (-127 : Int) ∈ cvals ∧
    (∀ c ∈ cvals, 0 < c → 59 ≤ c) ∧ (∀ c ∈ cvals, c < 0 → c ≤ -127) := by
  decide

def sortedCvals : List Int := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

theorem sortedCvals_nodup : sortedCvals.Nodup := by decide

theorem sortedCvals_mem_iff : ∀ a : Int, a ∈ cvals ↔ a ∈ sortedCvals := by
  intro a
  constructor
  · intro h
    have hall : ∀ x ∈ cvals, x ∈ sortedCvals := by decide
    exact hall a h
  · intro h
    have hall : ∀ x ∈ sortedCvals, x ∈ cvals := by decide
    exact hall a h

theorem sortedCvals_pairwise : sortedCvals.Pairwise (· ≤ ·) := by decide

theorem sortedCvals_length : sortedCvals.length = 38 := by decide

theorem range_sum : (∀ c ∈ cvals, -2441 ≤ c ∧ c ≤ 2618) ∧
    (-2441 : Int) ∈ cvals ∧ (2618 : Int) ∈ cvals ∧ cvals.sum = 4071 := by
  decide

theorem gaps : ∀ a ∈ cvals, ∀ b ∈ cvals, a < b → 59 ≤ b - a := by decide

theorem gaps_list : sortedCvals.zipWith (fun a b => b - a) sortedCvals.tail
    = [59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59] := by
  decide

theorem a_dist : (List.range 7).map
    (fun a => (bindingPairs.filter (fun p => p.2 = a)).length)
    = [0, 2, 6, 10, 9, 8, 3] := by decide

theorem totals_parity : (bindingPairs.map Prod.fst).sum = 621 ∧
    (bindingPairs.map Prod.snd).sum = 138 ∧
    (bindingPairs.filter (fun p => p.1 % 2 = 0)).length = 19 ∧
    (bindingPairs.filter (fun p => p.1 % 2 = 1)).length = 19 := by decide

theorem a_over_s : (∀ p ∈ bindingPairs, p.1 ≤ 9 * p.2 ∧ 3 * p.2 ≤ p.1) ∧
    (bindingPairs.filter (fun p => 2500 * p.2 ≤ 549 * p.1)).length = 18 := by
  decide

set_option maxRecDepth 8192 in
theorem pair_counts :
    (bindingPairs.filter (fun p => bindingPairs.any
      (fun q => q.1 = p.1 ∧ q ≠ p))).length = 38 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1 ≠ pq.2 ∧ pq.1.1 = pq.2.1)).length = 44 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1 ≠ pq.2 ∧ pq.1.1 = pq.2.1 ∧
        2622 < c100 pq.1 + c100 pq.2)).length = 2 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1 ≠ pq.2 ∧ pq.1.1 = pq.2.1 ∧
        c100 pq.1 + c100 pq.2 ≤ 0)).length = 18 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1.1 ≠ pq.2.1)).length = 1362 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1.1 ≠ pq.2.1 ∧ 2622 < c100 pq.1 + c100 pq.2)).length
      = 204 ∧
    ((bindingPairs.product bindingPairs).filter
      (fun pq => pq.1.1 ≠ pq.2.1 ∧ c100 pq.1 + c100 pq.2 ≤ 0)).length
      = 646 := by decide +kernel

theorem thresholds :
    (cvals.filter (fun c => 2622 < 4 * c)).length = 15 ∧
    (cvals.filter (fun c => 4 * c < -2622)).length = 14 ∧
    (cvals.filter (fun c => 2622 < 2 * c)).length = 10 ∧
    (cvals.filter (fun c => 2 * c < -2622)).length = 8 ∧
    (cvals.filter (fun c => 3 * 2622 < 4 * c)).length = 6 ∧
    (cvals.filter (fun c => 4 * c < -3 * 2622)).length = 4 := by decide

set_option maxRecDepth 8192 in
theorem k3_counts :
    ((cvals.product (cvals.product cvals)).filter
      (fun t => 2622 < t.1 + t.2.1 + t.2.2)).length = 10730 ∧
    ((cvals.product (cvals.product cvals)).filter
      (fun t => t.1 + t.2.1 + t.2.2 ≤ 0)).length = 24939 ∧
    (cvals.product (cvals.product cvals)).length = 54872 := by decide +kernel

end CollatzConjecture.SplitMu510Binding
