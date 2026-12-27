import Mathlib
import Collatz.Community.Ledger.SplitMu510Binding

/-! [lean-i] SplitMu510 binding k4 tuple counts (lean-bd9cbad1dd02 stage1).
dist2 = hist pairSums (138 entries); wpair dist2 dist2 is 138x138,
cheap decide+kernel. Tuple form via wpair_hist. Consumer
lean-647421c29819. Coverage/Gamma NOT established. Suspects:
List.product_cons, filter_map simp forms in wpair_hist. -/

namespace CollatzConjecture.SplitMu510BindingK4

open CollatzConjecture.SplitMu510Binding

def bump (v : Int) : List (Int × Nat) → List (Int × Nat)
  | [] => [(v, 1)]
  | (w, n) :: t => if v = w then (w, n + 1) :: t else (w, n) :: bump v t

def hist (L : List Int) : List (Int × Nat) := L.foldr bump []

def wcount (P : Int → Bool) (D : List (Int × Nat)) : Nat :=
  ((D.filter (fun p => P p.1)).map Prod.snd).sum

def wpair (P : Int → Int → Bool) (D E : List (Int × Nat)) : Nat :=
  (D.map (fun d => d.2 * wcount (P d.1) E)).sum

theorem wcount_cons (P : Int → Bool) (w : Int) (n : Nat)
    (t : List (Int × Nat)) :
    wcount P ((w, n) :: t) = (if P w then n else 0) + wcount P t := by
  cases hp : P w <;> simp [wcount, hp]

theorem wcount_nil (P : Int → Bool) : wcount P [] = 0 := rfl

theorem wcount_bump (P : Int → Bool) (v : Int) (D : List (Int × Nat)) :
    wcount P (bump v D) = wcount P D + (if P v then 1 else 0) := by
  induction D with
  | nil =>
    show wcount P [(v, 1)] = wcount P [] + (if P v then 1 else 0)
    rw [wcount_cons, wcount_nil]
    cases P v <;> simp
  | cons p t ih =>
    obtain ⟨w, n⟩ := p
    show wcount P (if v = w then (w, n + 1) :: t else (w, n) :: bump v t)
      = wcount P ((w, n) :: t) + (if P v then 1 else 0)
    by_cases h : v = w
    · subst h
      rw [if_pos rfl, wcount_cons, wcount_cons]
      cases P v <;> simp <;> omega
    · rw [if_neg h, wcount_cons, wcount_cons, ih]
      cases P w <;> cases P v <;> simp <;> omega

theorem wcount_hist (P : Int → Bool) (L : List Int) :
    wcount P (hist L) = (L.filter (fun x => P x)).length := by
  induction L with
  | nil => rfl
  | cons v t ih =>
    have h1 : hist (v :: t) = bump v (hist t) := rfl
    rw [h1, wcount_bump, ih]
    cases hp : P v <;> simp [hp]

theorem wpair_cons (P : Int → Int → Bool) (w : Int) (n : Nat)
    (t E : List (Int × Nat)) :
    wpair P ((w, n) :: t) E = n * wcount (P w) E + wpair P t E := by
  simp [wpair]

theorem wpair_nil (P : Int → Int → Bool) (E : List (Int × Nat)) :
    wpair P [] E = 0 := rfl

theorem wpair_bump_left (P : Int → Int → Bool) (v : Int)
    (D E : List (Int × Nat)) :
    wpair P (bump v D) E = wpair P D E + wcount (P v) E := by
  induction D with
  | nil =>
    show wpair P [(v, 1)] E = wpair P [] E + wcount (P v) E
    rw [wpair_cons, wpair_nil]
    simp
  | cons p t ih =>
    obtain ⟨w, n⟩ := p
    show wpair P (if v = w then (w, n + 1) :: t else (w, n) :: bump v t) E
      = wpair P ((w, n) :: t) E + wcount (P v) E
    by_cases h : v = w
    · subst h
      rw [if_pos rfl, wpair_cons, wpair_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [if_neg h, wpair_cons, wpair_cons, ih]
      omega

theorem wpair_hist (P : Int → Int → Bool) (L M : List Int) :
    wpair P (hist L) (hist M)
      = ((L.product M).filter (fun p => P p.1 p.2)).length := by
  induction L with
  | nil =>
    show wpair P (hist []) (hist M)
      = (([].product M).filter (fun p => P p.1 p.2)).length
    cases M <;> rfl
  | cons v t ih =>
    have h1 : hist (v :: t) = bump v (hist t) := rfl
    have hprod : (v :: t).product M
        = M.map (fun y => (v, y)) ++ t.product M := rfl
    rw [h1, wpair_bump_left, ih, wcount_hist, hprod,
      List.filter_append, List.length_append, Nat.add_comm]
    congr 1
    rw [List.filter_map]
    simp [Function.comp_def]

def pairSums : List Int :=
  (cvals.product cvals).map (fun p => p.1 + p.2)

def dist2 : List (Int × Nat) := hist pairSums

set_option maxRecDepth 8192 in
theorem pairSums_length : pairSums.length = 1444 := by decide +kernel

set_option maxRecDepth 8192 in
theorem k4_weighted_gt : wpair (fun a b => 2622 < a + b) dist2 dist2
    = 505579 := by decide +kernel

set_option maxRecDepth 8192 in
theorem k4_weighted_le : wpair (fun a b => a + b ≤ 0) dist2 dist2
    = 933322 := by decide +kernel

theorem k4_tuple_gt :
    ((pairSums.product pairSums).filter
      (fun p => 2622 < p.1 + p.2)).length = 505579 := by
  have h := wpair_hist (fun a b => 2622 < a + b) pairSums pairSums
  have hw := k4_weighted_gt
  unfold dist2 at hw
  rw [hw] at h
  exact h.symm

theorem k4_tuple_le :
    ((pairSums.product pairSums).filter
      (fun p => p.1 + p.2 ≤ 0)).length = 933322 := by
  have h := wpair_hist (fun a b => a + b ≤ 0) pairSums pairSums
  have hw := k4_weighted_le
  unfold dist2 at hw
  rw [hw] at h
  exact h.symm

theorem k4_total :
    (pairSums.product pairSums).length = 2085136 := by
  calc (pairSums.product pairSums).length
      = pairSums.length * pairSums.length := List.length_product _ _
    _ = 2085136 := by rw [pairSums_length]

end CollatzConjecture.SplitMu510BindingK4
