import Mathlib
import Collatz.Community.Ledger.SplitMu510BindingK4

/-! [lean-i] SplitMu510 binding k5 tuple counts (lean-bd9cbad1dd02 stage2, lands AFTER K4 file (SplitMu510BindingK4: bump/hist/wcount/wpair,
wpair_hist, wcount_hist, pairSums, dist2). dist3 by weighted
convolution (138*38 = 5244 wbump steps, NOT hist over 54872 triple
sums); k5 weighted counts are wpair over dist2 (138) x dist3 (301).
Exact convolution re-verified 2026-12-20 (Counter): k4 505579/933322
of 2085136, k5 21782591/35019248 of 79235168, dist2 138 entries,
dist3 301 entries. Suspects: List.product_cons / filter_map simp
forms in entries_sum_eq_wpair, kernel decide cost of dist3 fold
(split gt/le into separate files if a check nears the 900s cap).
Consumer lean-647421c29819. Coverage/Gamma NOT established. -/

namespace CollatzConjecture.SplitMu510BindingK5

open CollatzConjecture.SplitMu510Binding
open CollatzConjecture.SplitMu510BindingK4

def pairPlusOneSums : List Int :=
  (pairSums.product cvals).map (fun p => p.1 + p.2)

def wbump (v : Int) (n : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [(v, n)]
  | (w, m) :: t => if v = w then (w, m + n) :: t else (w, m) :: wbump v n t

theorem wcount_wbump (P : Int → Bool) (v : Int) (n : Nat)
    (D : List (Int × Nat)) :
    wcount P (wbump v n D) = wcount P D + (if P v then n else 0) := by
  induction D with
  | nil =>
    show wcount P [(v, n)] = wcount P [] + (if P v then n else 0)
    rw [wcount_cons, wcount_nil]
    cases P v <;> simp
  | cons p t ih =>
    obtain ⟨w, m⟩ := p
    show wcount P (if v = w then (w, m + n) :: t else (w, m) :: wbump v n t)
      = wcount P ((w, m) :: t) + (if P v then n else 0)
    by_cases h : v = w
    · subst h
      rw [if_pos rfl, wcount_cons, wcount_cons]
      cases P v <;> simp <;> omega
    · rw [if_neg h, wcount_cons, wcount_cons, ih]
      cases P w <;> cases P v <;> simp <;> omega

theorem wcount_fold_wbump (P : Int → Bool) (entries : List (Int × Nat)) :
    wcount P (entries.foldr (fun p D => wbump p.1 p.2 D) [])
      = ((entries.filter (fun p => P p.1)).map Prod.snd).sum := by
  induction entries with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, n⟩ := p
    simp only [List.foldr_cons]
    rw [wcount_wbump, ih]
    cases hp : P v <;> simp [hp] <;> omega

def dist3 : List (Int × Nat) :=
  ((dist2.product cvals).map (fun p => (p.1.1 + p.2, p.1.2))).foldr
    (fun p D => wbump p.1 p.2 D) []

theorem entries_sum_eq_wpair (Q : Int → Bool) (D : List (Int × Nat))
    (L : List Int) :
    ((((D.product L).map (fun p => (p.1.1 + p.2, p.1.2))).filter
      (fun p => Q p.1)).map Prod.snd).sum
      = wpair (fun a b => Q (a + b)) D (hist L) := by
  induction D with
  | nil => cases L <;> rfl
  | cons d t ih =>
    obtain ⟨v, n⟩ := d
    have hprod : ((v, n) :: t).product L
        = L.map (fun b => ((v, n), b)) ++ t.product L := rfl
    rw [hprod]
    simp only [List.map_append, List.filter_append,
      List.sum_append, wpair_cons, List.map_map, Function.comp_def]
    rw [← ih]
    have hhead : (((L.map (fun b => (v + b, n))).filter
        (fun p => Q p.1)).map Prod.snd).sum
        = n * (L.filter (fun b => Q (v + b))).length := by
      simp [List.filter_map, List.map_map, Function.comp_def,
        List.sum_const_nat, Nat.mul_comm]
    rw [hhead, wcount_hist]

theorem wcount_dist3 (Q : Int → Bool) :
    wcount Q dist3 = (pairPlusOneSums.filter Q).length := by
  unfold dist3 dist2
  rw [wcount_fold_wbump, entries_sum_eq_wpair, wpair_hist]
  simp [pairPlusOneSums, List.filter_map, Function.comp_def]

theorem wpair_congr_right (P : Int → Int → Bool) (D E E' : List (Int × Nat))
    (h : ∀ a, wcount (P a) E = wcount (P a) E') :
    wpair P D E = wpair P D E' := by
  simp [wpair, h]

set_option maxRecDepth 8192 in
theorem k5_weighted_gt : wpair (fun a b => 2622 < a + b) dist2 dist3
    = 21782591 := by decide +kernel

set_option maxRecDepth 8192 in
theorem k5_weighted_le : wpair (fun a b => a + b ≤ 0) dist2 dist3
    = 35019248 := by decide +kernel

theorem k5_tuple_gt :
    ((pairSums.product pairPlusOneSums).filter
      (fun p => 2622 < p.1 + p.2)).length = 21782591 := by
  have h0 := wpair_hist (fun a b => 2622 < a + b) pairSums pairPlusOneSums
  have h : wpair (fun a b => 2622 < a + b) (hist pairSums)
        (hist pairPlusOneSums)
      = wpair (fun a b => 2622 < a + b) dist2 dist3 := by
    apply wpair_congr_right
    intro a
    rw [wcount_hist, wcount_dist3]
  rw [h, k5_weighted_gt] at h0
  exact h0.symm

theorem k5_tuple_le :
    ((pairSums.product pairPlusOneSums).filter
      (fun p => p.1 + p.2 ≤ 0)).length = 35019248 := by
  have h0 := wpair_hist (fun a b => a + b ≤ 0) pairSums pairPlusOneSums
  have h : wpair (fun a b => a + b ≤ 0) (hist pairSums)
        (hist pairPlusOneSums)
      = wpair (fun a b => a + b ≤ 0) dist2 dist3 := by
    apply wpair_congr_right
    intro a
    rw [wcount_hist, wcount_dist3]
  rw [h, k5_weighted_le] at h0
  exact h0.symm


theorem k5_total :
    (pairSums.product pairPlusOneSums).length = 79235168 := by
  have hlen : pairPlusOneSums.length = 54872 := by
    calc ((pairSums.product cvals).map (fun p => p.1 + p.2)).length
        = (pairSums.product cvals).length := by rw [List.length_map]
      _ = pairSums.length * cvals.length := List.length_product _ _
      _ = 54872 := by rw [pairSums_length, cvals_length]
  calc (pairSums.product pairPlusOneSums).length
      = pairSums.length * pairPlusOneSums.length := List.length_product _ _
    _ = 79235168 := by rw [pairSums_length, hlen]

end CollatzConjecture.SplitMu510BindingK5
