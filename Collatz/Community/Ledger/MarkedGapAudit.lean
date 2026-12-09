import Mathlib

/-!
Bounded combinatorial support for the new marked-gap cycle argument.
This does not prove analytic inputs, a numerical minima frontier, or either
central Collatz obligation. Original state-aware frontier and marked-gap
arguments retain their authorship; this file checks the finite aggregation
and arbitrary-marker entry cases requested in the audit.
-/
namespace CollatzConjecture.MarkedGapAudit

open Finset

/-- A marker need not itself be a true trough. Before the first true trough,
every step is an interior decrease, so its entry height is still bounded by
the marker height. -/
theorem first_trough_entry (height : ℕ → ℝ) (trough : ℕ → Prop) (A : ℝ)
    (hstart : height 0 ≤ A)
    (hdrop : ∀ j, ¬trough j → height (j + 1) ≤ height j) :
    ∀ j, (∀ i, i < j → ¬trough i) → height j ≤ A := by
  intro j
  induction j with
  | zero => intro _; exact hstart
  | succ j ih =>
    intro hfirst
    exact (hdrop j (hfirst j (by omega))).trans
      (ih (fun i hi => hfirst i (by omega)))

/-- A strict reciprocal-mass comparison forces the NEXT integer mark count,
including equality in the certified cutoff. The global minima cap N can
exceed the actual m. -/
theorem forced_mark_count (N m s r : ℕ) (epsilon L : ℝ)
    (hm : m ≤ N) (hs : s ≤ m) (hr : r ≤ N)
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (hmass : L < (s : ℝ) + ((m - s : ℕ) : ℝ) * epsilon)
    (hcut : (r : ℝ) + ((N - r : ℕ) : ℝ) * epsilon ≤ L) :
    r + 1 ≤ s := by
  by_contra hbad
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast (show s ≤ r by omega)
  have hmr : (m : ℝ) ≤ N := by exact_mod_cast hm
  rw [Nat.cast_sub hs] at hmass
  rw [Nat.cast_sub hr] at hcut
  have hmarks := mul_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr he1)
  have hsize := mul_nonneg (sub_nonneg.mpr hmr) he0
  nlinarith

/-- A FINITE superadditivity certificate suffices: no values beyond N are
needed, and empty gaps are retained. -/
theorem collapse_finite_gaps (B G : ℕ → ℝ) (N : ℕ)
    (hzero : G 0 = 0)
    (hdom : ∀ n, n ≤ N → B n ≤ G n)
    (hjoin : ∀ a b, a + b ≤ N → G a + G b ≤ G (a + b))
    (gaps : List ℕ) (hsize : gaps.sum ≤ N) :
    (gaps.map B).sum ≤ G gaps.sum := by
  induction gaps with
  | nil => simp [hzero]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at *
    have hrest : rest.sum ≤ N := by omega
    have ha : a ≤ N := by omega
    exact (add_le_add (hdom a ha) (ih hrest)).trans
      (hjoin a rest.sum hsize)

/-- Increasing a gap by one must cover the cost of an additional marker if
the proof replaces the actual mark count by a lower bound. -/
theorem finite_gap_increment (G : ℕ → ℝ) (A : ℝ) (N : ℕ)
    (hstep : ∀ n, n < N → G n + A ≤ G (n + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    G a + ((b - a : ℕ) : ℝ) * A ≤ G b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hbN : b ≤ N := by omega
    have hnext := hstep b (by omega)
    have hdiff : b + 1 - a = (b - a) + 1 := by omega
    rw [hdiff, Nat.cast_add, Nat.cast_one]
    nlinarith [ih hbN]

/-- Correct aggregation over ALL placements and ALL actual mark counts.
`gaps.sum = m-s` says markers are excluded from their following gaps and
charged exactly once. The caller supplies the actual cyclic decomposition.
The certificate is only required through the fixed upper bound N. -/
theorem marked_population_budget (B G : ℕ → ℝ) (A K : ℝ)
    (N m s s0 : ℕ) (gaps : List ℕ)
    (hA : 0 ≤ A) (hm : m ≤ N) (hs : s ≤ m) (hs0 : s0 ≤ s)
    (hgap : gaps.sum = m - s)
    (hzero : G 0 = 0)
    (hdom : ∀ n, n ≤ N → B n ≤ G n)
    (hjoin : ∀ a b, a + b ≤ N → G a + G b ≤ G (a + b))
    (hstep : ∀ n, n < N → G n + A ≤ G (n + 1))
    (hpop : K ≤ A * s + (gaps.map B).sum) :
    K ≤ A * s0 + G (N - s0) := by
  have hgs : gaps.sum ≤ N := by omega
  have hcollapse := collapse_finite_gaps B G N hzero hdom hjoin gaps hgs
  rw [hgap] at hcollapse
  have hab : m - s ≤ N - s0 := by omega
  have hb : N - s0 ≤ N := by omega
  have hinc := finite_gap_increment G A N hstep hab hb
  have hcount : s ≤ s0 + ((N - s0) - (m - s)) := by omega
  have hcountR : (s : ℝ) ≤ s0 + (((N - s0) - (m - s) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hcharge := mul_le_mul_of_nonneg_left hcountR hA
  nlinarith

/-- Ordinary monotonicity plus superadditivity DOES NOT justify replacing
the actual number of markers by its lower bound: N=m=s=2,s0=1,A=2,
B=G=id satisfy those weaker requirements, but cost4 exceeds bound3.
This is a finite resource countermodel, not a Collatz cycle. -/
theorem monotone_only_countermodel :
    Monotone (fun n : ℕ => (n : ℝ)) ∧
    (∀ a b : ℕ, (a : ℝ) + b ≤ ((a + b : ℕ) : ℝ)) ∧
    (4 : ℝ) ≤ 2 * 2 + (([0, 0] : List ℕ).map (fun n => (n : ℝ))).sum ∧
    ¬(4 : ℝ) ≤ 2 * 1 + (((2 - 1 : ℕ)) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    change (a : ℝ) ≤ (b : ℝ)
    exact_mod_cast hab
  · intro a b; simp
  · norm_num
  · norm_num

#print axioms first_trough_entry
#print axioms forced_mark_count
#print axioms collapse_finite_gaps
#print axioms finite_gap_increment
#print axioms marked_population_budget
#print axioms monotone_only_countermodel

end CollatzConjecture.MarkedGapAudit
