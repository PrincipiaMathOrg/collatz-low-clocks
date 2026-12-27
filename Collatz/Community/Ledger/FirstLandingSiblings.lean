import Collatz.Community.Ledger.ExitBranchAntichain
import Collatz.Community.Ledger.FirstLandingGeometry

/-!
# A per-label bound for overlapping first-drop chains

In n-f8824df860 the start x is replaced by two odd units that reach its
first shortcut mark. Use exponents 1, 3, 5 including the original start.
The ledger antichain theorem handles comparable starts directly.

The main declaration uniform_label proves the finite per-label bound
for any sample with chains of completed first drops to a common label.
Chains may stop at a failed restart above the threshold. The analytic
assumptions on unrestricted rows are explicit. There is no assumption
of independent samples, incomparable paths or a maximum chain length.
-/

namespace CollatzConjecture.FirstLandingSiblings

open Finset ExitBranchAntichain Function

def mark (x : ℕ) : ℕ := (3*x+1)/2

private theorem halve_run (y n i : ℕ) (hi : i ≤ n) :
    shortcutStep^[i] (2^n*y) = 2^(n-i)*y := by
  induction i
  simp
  rename_i i ih
  rw [iterate_succ_apply', ih (by omega), show n-i = (n-(i+1))+1 by omega, pow_succ', mul_assoc]
  simp [shortcutStep]

/-- The new segment reaches the mark exactly and stays above the old start
until contact. The case n = 0 is permitted. -/
theorem to_mark {x u n : ℕ} (hu : Odd u) (hux : x ≤ u)
    (he : 3*u+1 = 2^(n+1)*mark x) :
    shortcutStep^[n+1] u = mark x ∧ ∀ i < n+1, x ≤ shortcutStep^[i] u := by
  have h : shortcutStep u = 2^n*mark x := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hu), he, pow_succ', mul_assoc]
    simp
  constructor
  rw [iterate_succ_apply, h, halve_run _ _ _ le_rfl]
  simp
  intro i hi
  cases i
  exact hux
  rename_i i
  rw [iterate_succ_apply, h, halve_run _ _ _ (by omega)]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(n-i)))
  unfold mark
  omega


theorem mark_eq (x : ℕ) (hx : Odd x) : mark x = shortcutStep x := by
  simp [mark, shortcutStep, Nat.not_even_iff_odd.mpr hx]

private theorem visits_of_shortcut {x y i : ℕ} (h : shortcutStep^[i] x = y) :
    Visits x y := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i x
  exact ⟨j, hj.trans h⟩

/-- A selected parent is off every cycle, even if the original start was
cyclic. A return would force a visit from the mark. -/
private theorem no_return {u z m k : ℕ} (hm : shortcutStep^[m] u = z)
    (avoid : ¬ Visits z u) (ret : shortcutStep^[k] u = u) : k = 0 := by
  by_contra hk
  have rep : ∀ r, shortcutStep^[r*k] u = u := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, iterate_add_apply, ret, ih]
  have le : m ≤ m*k := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk)
  apply avoid
  apply visits_of_shortcut (i := m*k-m)
  rw [← hm, ← iterate_add_apply, Nat.sub_add_cancel le, rep]

/-- Choose the first or second unit from the three extensions of a mark. -/
def candidate (x : ℕ) (b : Bool) : ℕ :=
  if b then (if x%3 = 1 then 4*x+1 else 16*x+5) else (if x%3 = 0 then 4*x+1 else x)

theorem candidate_spec (x : ℕ) (b : Bool) (hx : Odd x) :
    Odd (candidate x b) ∧ candidate x b % 3 ≠ 0 ∧
      ((candidate x b = x ∧ 3*candidate x b+1 = 2^1*mark x) ∨
        (candidate x b = 4*x+1 ∧ 3*candidate x b+1 = 2^3*mark x) ∨
        (candidate x b = 16*x+5 ∧ 3*candidate x b+1 = 2^5*mark x)) := by
  cases b
  all_goals norm_num [candidate, mark, Nat.odd_iff] at hx ⊢
  all_goals split_ifs <;> omega

/-- The two choices per mark give distinct labels throughout one octave. -/
theorem candidate_inj {x y : ℕ} {a b : Bool} (hxy : x < 2*y) (hyx : y < 2*x)
    (heq : candidate x a = candidate y b) : x = y ∧ a = b := by
  cases a <;> cases b
  all_goals simp [candidate] at heq ⊢
  all_goals split_ifs at heq <;> omega

/-- From two distinct odd candidates per index, retain at least as many
candidates as indices, avoiding all marked starts and with disjoint predecessor sets. -/
theorem select_two (S : Finset ℕ) (f : ℕ → Bool → ℕ) (m : ℕ → ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ∀ a b, f x a = f y b → x = y ∧ a = b)
    (hp : ∀ x ∈ S, ∀ b, Odd (f x b) ∧ ∃ k : ℕ, 3 * f x b + 1 = 2^k * m x) :
    ∃ A : Finset ℕ, S.card ≤ A.card ∧ (∀ u ∈ A, ∃ x ∈ S, ∃ b, u = f x b) ∧
      (∀ u ∈ A, ∀ x ∈ S, ¬ Visits (m x) u) ∧
      ∀ u ∈ A, ∀ v ∈ A, ∀ n, Visits n u → Visits n v → u = v := by
  classical
  let P := S ×ˢ (univ : Finset Bool)
  let g : ℕ × Bool → ℕ := fun p => f p.1 p.2
  let D := P.image g
  let M := S.image m
  have hg : Set.InjOn g P := fun p hpP q hqP he =>
    let h := hinj p.1 (mem_product.mp hpP).1 q.1 (mem_product.mp hqP).1 p.2 q.2 he
    Prod.ext h.1 h.2
  have hDcard : D.card = S.card * 2 := calc
    _ = P.card := card_image_of_injOn hg
    _ = _ := by simp [P, card_product]
  have source (u : ℕ) (hu : u ∈ D) : ∃ x ∈ S, ∃ b, u = f x b :=
    let ⟨p, hpP, he⟩ := mem_image.mp hu
    ⟨p.1, (mem_product.mp hpP).1, p.2, he.symm⟩
  have parents : ∀ u ∈ D, Odd u ∧ ∃ y ∈ M, ∃ k : ℕ, 3 * u + 1 = 2^k * y := by
    intro u hu
    obtain ⟨x, hx, b, rfl⟩ := source u hu
    exact ⟨(hp x hx b).1, m x, mem_image_of_mem m hx, (hp x hx b).2⟩
  have active_le : (active D M).card ≤ S.card := by
    unfold active
    exact (card_le_card (filter_subset _ _)).trans (show M.card ≤ S.card from card_image_le)
  obtain ⟨A, hA, hcount, havoid, hdisjoint⟩ := select_disjoint_parents D M parents
  exact ⟨A, by omega, fun u hu => source u (hA hu),
    fun u hu x hx => havoid u hu (m x) (mem_image_of_mem m hx), hdisjoint⟩

/-- Each retained start can be attached at the original shortcut mark.
The length bound includes the first odd shortcut in the new segment. -/
def Segment (x u : ℕ) : Prop :=
  Odd u ∧ u % 3 ≠ 0 ∧ u ≤ 16*x+5 ∧
    ∃ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 5) ∧ shortcutStep^[k] u = shortcutStep x ∧
      ∀ i < k, x ≤ shortcutStep^[i] u

theorem candidate_segment (x : ℕ) (b : Bool) (hx : Odd x) :
    Segment x (candidate x b) := by
  obtain ⟨ho, hu, hs⟩ := candidate_spec x b hx
  refine ⟨ho, hu, by omega, ?_⟩
  rw [← mark_eq x hx]
  rcases hs with ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩
  exact ⟨1, .inl rfl, to_mark (n := 0) ho h.ge he⟩
  exact ⟨3, .inr (.inl rfl), to_mark (n := 2) ho (by omega) he⟩
  exact ⟨5, .inr (.inr rfl), to_mark (n := 4) ho (by omega) he⟩

/-- Arbitrary finite odd starts in one real octave. At least as many
incomparable odd units survive as there are starts, in aggregate. Each
survivor reaches some input's first shortcut mark. -/
theorem select_octave (S : Finset ℕ) {X : ℝ} (hX : 4 ≤ X)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X) :
    ∃ A : Finset ℕ, S.card ≤ A.card ∧
      (∀ u ∈ A, (u:ℝ) ≤ 34*X ∧ ∃ x ∈ S, Segment x u) ∧
      (∀ u ∈ A, ∀ x ∈ S, ¬ Visits (shortcutStep x) u) ∧
      (∀ u ∈ A, ∀ v ∈ A, ∀ n, Visits n u → Visits n v → u = v) ∧
      ∀ u ∈ A, ∀ v ∈ A, ∀ k, shortcutStep^[k] u = v → k = 0 := by
  have close (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) : x < 2*y := by
    have h : (x:ℝ) < 2*y := by linarith only [(sample x hx).2.2, (sample y hy).2.1]
    exact_mod_cast h
  have hp : ∀ x ∈ S, ∀ b, Odd (candidate x b) ∧ ∃ k : ℕ, 3*candidate x b+1 = 2^k*mark x := by
    intro x hx b
    obtain ⟨ho, _, h⟩ := candidate_spec x b (sample x hx).1
    refine ⟨ho, ?_⟩
    rcases h with h | h | h
    exact ⟨1, h.2⟩
    exact ⟨3, h.2⟩
    exact ⟨5, h.2⟩
  obtain ⟨A, hA, src, avoid, disj⟩ := select_two S candidate mark
    (fun x hx y hy _ _ => candidate_inj (close x hx y hy) (close y hy x hx)) hp
  have hs : ∀ u ∈ A, (u:ℝ) ≤ 34*X ∧ ∃ x ∈ S, Segment x u := by
    intro u hu
    obtain ⟨x,hx,b,rfl⟩ := src u hu
    have seg := candidate_segment x b (sample x hx).1
    refine ⟨?_, x, hx, seg⟩
    have h : (candidate x b:ℝ) ≤ 16*(x:ℝ)+5 := by exact_mod_cast seg.2.2.1
    linarith only [h, hX, (sample x hx).2.2]
  have ha : ∀ u ∈ A, ∀ x ∈ S, ¬ Visits (shortcutStep x) u := by
    intro u hu x hx
    rw [← mark_eq x (sample x hx).1]
    exact avoid u hu x hx
  refine ⟨A, hA, hs, ha, disj, ?_⟩
  intro u hu v hv k hk
  have he := disj u hu v hv u ⟨0,rfl⟩ (visits_of_shortcut hk)
  obtain ⟨x,hx,_,_,_,m,_,hm,_⟩ := (hs u hu).2
  exact no_return hm (ha u hu x hx) (hk.trans he.symm)

/-- A path stopping at v after a positive number of shortcuts, with
the height and reverse length inequalities of n-f8824df860. -/
def Stopped (v M slack x : ℕ) : Prop :=
  ∃ n : ℕ, shortcutStep^[n+1] x = v ∧ ∀ i ≤ n+1, ∃ j : ℕ,
    2^(j-2)*v ≤ shortcutStep^[i] x ∧ 3*(n+1-i) ≤ 4*j*(M+j+1)+slack

/-- Changing the initial segment adds at most four shortcuts. The original
start's own witness covers the entire replacement before the mark. -/
theorem Segment.stopped {v M x u : ℕ} (segment : Segment x u)
    (path : Stopped v M 0 x) : Stopped v M 12 u := by
  obtain ⟨n,hn,hg⟩ := path
  obtain ⟨_,_,_,k,hk,hm,hpre⟩ := segment
  refine ⟨n+k-1, ?_, ?_⟩
  rw [show n+k-1+1 = n+k by omega, iterate_add_apply, hm, ← iterate_succ_apply, hn]
  intro i hi
  by_cases h : i < k
  obtain ⟨j, hy, hs⟩ := hg 0 (by omega)
  refine ⟨j, le_trans hy (hpre i h), ?_⟩
  omega
  obtain ⟨j, hy, hs⟩ := hg (i-k+1) (by omega)
  rw [iterate_succ_apply, ← hm, ← iterate_add_apply, Nat.sub_add_cancel (by omega : k ≤ i)] at hy
  exact ⟨j, hy, by omega⟩

/-- Convert overlapping stopped starts to an antichain before constructing
their reverse prefix tree. Each path uses its own leg witnesses. -/
theorem select_stopped (S : Finset ℕ) {X : ℝ} {v M : ℕ} (hX : 4 ≤ X)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X)
    (stopped : ∀ x ∈ S, Stopped v M 0 x) :
    ∃ A : Finset ℕ, S.card ≤ A.card ∧
      (∀ u ∈ A, (u:ℝ) ≤ 34*X ∧ Odd u ∧ u % 3 ≠ 0 ∧ Stopped v M 12 u) ∧
      ∀ u ∈ A, ∀ z ∈ A, ∀ k, shortcutStep^[k] u = z → k = 0 := by
  obtain ⟨A, count, info, _, _, anti⟩ := select_octave S hX sample
  refine ⟨A, count, ?_, anti⟩
  intro u hu
  obtain ⟨bound, x, hx, segment⟩ := info u hu
  exact ⟨bound, segment.1, segment.2.1, segment.stopped (stopped x hx)⟩


open FirstLandingPotential StoppingTableCancellation

def Fits (v M s y : ℕ) : Prop :=
  ∃ j : ℕ, 2^(j-2)*v ≤ y ∧ 3*s ≤ 4*j*(M+j+1)+21

def Trace (v M h s y x : ℕ) : Prop :=
  ∃ k ≤ h, shortcutStep^[k] x = y ∧
    ∀ i ≤ k, Fits v M (s+(k-i)) (shortcutStep^[i] x)

theorem Trace.split {v M h s y x : ℕ} (t : Trace v M h s y x) (hne : x ≠ y) :
    0 < h ∧ (Trace v M (h-1) (s+1) (2*y) x ∨
      (y%3 = 2 ∧ Trace v M (h-1) (s+1) ((2*y-1)/3) x)) := by
  obtain ⟨_ | n, hk, hlast, hfit⟩ := t
  · exact (hne hlast).elim
  let p := shortcutStep^[n] x
  have hprefix : Trace v M (h-1) (s+1) p x :=
    ⟨n, by omega, rfl, fun i hi =>
      (show s+(n+1-i) = (s+1)+(n-i) from by omega) ▸ hfit i (by omega)⟩
  have hstep : (if p%2 = 0 then p/2 else (3*p+1)/2) = y := by
    simpa only [iterate_succ_apply', shortcutStep, Nat.even_iff, p] using hlast
  refine ⟨by omega, ?_⟩
  split at hstep
  case isFalse =>
    exact Or.inr ⟨by omega, (show p = (2*y-1)/3 from by omega) ▸ hprefix⟩
  exact Or.inl ((show p = 2*y from by omega) ▸ hprefix)

theorem Trace.top {v M h s y x : ℕ} (t : Trace v M h s y x) : Fits v M s y := by
  obtain ⟨k, _, eq, good⟩ := t
  simpa only [Nat.sub_self, Nat.add_zero, eq] using good k le_rfl

/-- Realize incomparable starts as selected leaves. The length cutoff h
is local to this construction and does not occur in the final estimate. -/
theorem build_tree {v M : ℕ} {U : Finset ℕ}
    (unit : ∀ x ∈ U, x % 3 ≠ 0)
    (anti : ∀ x ∈ U, ∀ z ∈ U, ∀ k, shortcutStep^[k] x = z → k = 0)
    (h : ℕ) (p : ℕ × ℕ) (y : ℕ) (A : Finset ℕ)
    (sub : A ⊆ U) (paths : ∀ x ∈ A, Trace v M h p.2 y x) :
    ∃ N L, Pruned p y N L ∧ LegBound v M N ∧ L.image Prod.snd = A ∧ (A = ∅ → N = ∅) := by
  classical
  induction h using Nat.strong_induction_on generalizing p y A
  rename_i h ih
  by_cases ha : A = ∅
  subst A
  exact ⟨_, _, .skip _ _, by simp [LegBound], by simp, fun _ => rfl⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ha
  have top := (paths x hx).top
  by_cases hy : y ∈ A
  have sing : A = {y} := by
    ext z
    rw [mem_singleton]
    refine ⟨?_, fun e => e.symm ▸ hy⟩
    intro hz
    obtain ⟨k, _, eq, _⟩ := paths z hz
    rw [anti z (sub hz) y (sub hy) k eq] at eq
    exact eq
  refine ⟨_, _, .keep _ _ (unit y (sub hy)), ?_, ?_, fun e => (ha e).elim⟩
  intro z hz
  rw [mem_singleton.mp hz]
  exact top
  simp [sing]
  have splitAll : ∀ z ∈ A, 0 < h ∧ (Trace v M (h-1) (p.2+1) (2*y) z ∨
      (y%3 = 2 ∧ Trace v M (h-1) (p.2+1) ((2*y-1)/3) z)) :=
    fun z hz => (paths z hz).split (fun e => hy (e ▸ hz))
  have less : h-1 < h := Nat.sub_lt (splitAll x hx).1 (by decide)
  let B := A.filter (Trace v M (h-1) (p.2+1) (2*y))
  let F := A.filter (fun z => y%3 = 2 ∧ Trace v M (h-1) (p.2+1) ((2*y-1)/3) z)
  have cover : B ∪ F = A := by
    ext z
    simp only [B, F, mem_union, mem_filter, ← and_or_left]
    exact ⟨And.left, fun hz => ⟨hz, (splitAll z hz).2⟩⟩
  obtain ⟨E,I,left,legE,imI,_⟩ := ih _ less (leftClock p) (2*y) B
    (fun _ hz => sub (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨O,J,right,legO,imJ,empty⟩ := ih _ less (rightClock p) ((2*y-1)/3) F
    (fun _ hz => sub (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2.2)
  have legal : y%3 = 2 ∨ O = ∅ := or_iff_not_imp_left.mpr fun bad => empty (by simp [F, bad])
  refine ⟨_, _, Pruned.join legal left right, ?_, ?_, fun e => (ha e).elim⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hmem
  exact top
  exact (mem_union.mp hmem).elim (legE z) (legO z)
  rw [image_union, imI, imJ, cover]

/-- Supply a concrete tree to Pruned.card_of_legs without assuming
incomparability of the original sampled starts. -/
theorem tree_of_stopped (S : Finset ℕ) {X : ℝ} {v M : ℕ} (hX : 4 ≤ X)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X)
    (stopped : ∀ x ∈ S, Stopped v M 0 x) :
    ∃ N L, Pruned (0,0) v N L ∧ LegBound v M N ∧ S.card ≤ L.card ∧
      ∀ z ∈ L, (z.2:ℝ) ≤ 34*X := by
  obtain ⟨A,size,info,anti⟩ := select_stopped S hX sample stopped
  have traces : ∀ x ∈ A, ∃ n, Trace v M n 0 v x := by
    intro x hx
    obtain ⟨n, hn, hg⟩ := (info x hx).2.2.2
    refine ⟨n+1, n+1, le_rfl, hn, ?_⟩
    intro i hi
    obtain ⟨j, hj, hs⟩ := hg i hi
    exact ⟨j, hj, by omega⟩
  choose! n hn using traces
  have paths : ∀ x ∈ A, Trace v M (A.sup n) 0 v x := by
    intro x hx
    obtain ⟨k, hk, ht, hg⟩ := hn x hx
    exact ⟨k, hk.trans (le_sup hx), ht, hg⟩
  obtain ⟨N,L,t,legs,img,_⟩ := build_tree (fun x hx => (info x hx).2.2.1) anti
    _ (0,0) v A Subset.rfl paths
  refine ⟨N,L,t,legs, size.trans ?_, ?_⟩
  rw [← img]
  exact card_image_le
  intro z hz
  exact (info z.2 (img ▸ mem_image_of_mem Prod.snd hz)).1

/-- Finite per-label estimate for an octave of possibly comparable odd
starts. The input paths may have unrelated lengths. Only the individual
stopping inequalities and the two row estimates remain to be supplied.
The conclusion gives a count bound when c > 0 and v > 12M+72. -/
theorem count_stopped (S : Finset ℕ) {X c C : ℝ} {v M : ℕ}
    (hX : 4 ≤ X) (hv : 0 < v) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X)
    (stopped : ∀ x ∈ S, Stopped v M 0 x)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    c * ((v:ℝ) - (12*M+72)) * S.card ≤
      34*X * (1 + 24 * (4*M+24) * (4*M+25) * C) := by
  obtain ⟨N,L,t,legs,size,cap⟩ := tree_of_stopped S hX sample stopped
  have hX0 : 0 ≤ X := by linarith only [hX]
  by_cases h : 12*(M:ℝ)+72 ≤ v
  apply le_trans _ (t.card_of_legs hv legs hC hc floorRow mix (34*X) (by positivity) cap)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast size)
    (mul_nonneg hc (sub_nonneg.mpr h))
  apply le_trans (b := (0:ℝ))
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.mpr (le_of_not_ge h))) (Nat.cast_nonneg _)
  positivity

/-- A completed first-drop leg and its shortcut budget. -/
def Drop (R L x u e : ℕ) : Prop :=
  0 < e ∧ 3 * e ≤ 4 * (L + (Nat.log 2 x - Nat.log 2 R)) ∧
  shortcutStep^[e] x = u ∧ (u ≤ R ∨ 2 * u ≤ x) ∧
  ∀ i < e, R < shortcutStep^[i] x ∧ x < 2 * shortcutStep^[i] x

namespace Drop

variable {R L x u e : ℕ} (g : Drop R L x u e)

include g

theorem pos : 0 < e := g.1
theorem budget : 3 * e ≤ 4 * (L + (Nat.log 2 x - Nat.log 2 R)) := g.2.1
theorem hit : shortcutStep^[e] x = u := g.2.2.1
theorem endpt : u ≤ R ∨ 2 * u ≤ x := g.2.2.2.1
theorem before : ∀ i < e, R < shortcutStep^[i] x ∧ x < 2 * shortcutStep^[i] x := g.2.2.2.2

end Drop

/-- The closed leg ends below each earlier state and spans at most two binary log levels. -/
theorem Drop.bounds {R L x u e : ℕ} (g : Drop R L x u e) :
    (∀ i < e, u ≤ shortcutStep^[i] x) ∧ Nat.log 2 x ≤ Nat.log 2 u + 2 := by
  have step_bound (z : ℕ) : z ≤ 2 * shortcutStep z := by
    unfold shortcutStep
    split
    · rename_i hz
      rw [Nat.even_iff] at hz
      omega
    · omega
  have he : e - 1 + 1 = e := by
    have hp := g.pos
    omega
  have hlast : e - 1 < e := by omega
  have hhit : shortcutStep (shortcutStep^[e - 1] x) = u := by
    rw [← iterate_succ_apply' (f := shortcutStep) (e - 1) x, Nat.succ_eq_add_one, he]
    exact g.hit
  have hx : x < 4 * u := by
    have hpre := (g.before (e - 1) hlast).2
    have hstep := step_bound (shortcutStep^[e - 1] x)
    omega
  have hu : u ≠ 0 := by omega
  have hlog : Nat.log 2 (4 * u) = Nat.log 2 u + 2 := by
    rw [show 4 * u = u * 2 * 2 by omega,
      Nat.log_mul_base (b := 2) (by decide) (show u * 2 ≠ 0 by omega),
      Nat.log_mul_base (b := 2) (by decide) hu]
  refine ⟨?_, by simpa only [hlog] using (Nat.log_mono_right (b := 2) hx.le)⟩
  intro i hi
  have hpre := g.before i hi
  rcases g.endpt with hr | hhalf <;> omega

/-- Concatenation of completed legs for an arbitrary leg predicate.
Any leg followed by another must end above the threshold R. -/
inductive LegSequence (step : ℕ → ℕ → ℕ → Prop) (R v : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop : LegSequence step R v 0 0 v
  | leg {j n x u e : ℕ} (tail : LegSequence step R v j n u)
      (restart : j = 0 ∨ R < u) (drop : step x u e) :
      LegSequence step R v (j+1) (n+e) x

/-- A chain of completed first drops ending at v. Both a successful
stop and a failed restart after completed legs are allowed. -/
abbrev Chain (R L v : ℕ) := LegSequence (Drop R L) R v

def budgetAt (R L v : ℕ) : ℕ := L + (Nat.log 2 v - Nat.log 2 R)

variable {R L v j n x : ℕ}

/-- Height and cumulative shortcut bounds at a restart. -/
theorem Chain.bounds (p : Chain R L v j n x) :
    2^(j-1)*v ≤ x ∧ Nat.log 2 x ≤ Nat.log 2 v + 2*j ∧
      3*n ≤ 4*j*(budgetAt R L v+j+1) := by
  induction p
  simp
  rename_i j n x u e tail restart drop ih
  obtain ⟨hh, hl, ht⟩ := ih
  obtain ⟨early, lg⟩ := drop.bounds
  have hlog : Nat.log 2 x ≤ Nat.log 2 v + 2*(j+1) := by omega
  refine ⟨?_, hlog, ?_⟩
  have h₀ : u ≤ x := early 0 drop.pos
  by_cases hz : j = 0
  simpa only [hz, Nat.zero_add, Nat.sub_self, Nat.zero_sub] using hh.trans h₀
  have h₂ := drop.endpt.resolve_left (not_le_of_gt (restart.resolve_left hz))
  rw [show j+1-1 = j-1+1 by omega, pow_succ', mul_assoc]
  exact (Nat.mul_le_mul_left 2 hh).trans h₂
  have cost : 3*e ≤ 4*(budgetAt R L v + 2*(j+1)) := by
    unfold budgetAt
    have hb := drop.budget
    omega
  nlinarith only [ht, cost]

theorem Chain.path (p : Chain R L v j n x) :
    shortcutStep^[n] x = v ∧
      ∀ i ≤ n, ∃ a : ℕ, 2^(a-2)*v ≤ shortcutStep^[i] x ∧
        3*(n-i) ≤ 4*a*(budgetAt R L v+a+1) := by
  induction p
  exact ⟨rfl, fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact ⟨0, by simp, by simp⟩⟩
  rename_i j n x u e tail restart drop ih
  constructor
  rw [iterate_add_apply, drop.hit, ih.1]
  intro i hi
  by_cases pre : i < e
  have htime := (Chain.bounds (LegSequence.leg tail restart drop)).2.2
  have he := (Chain.bounds tail).1.trans (drop.bounds.1 i pre)
  refine ⟨j+1, ?_, le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) htime⟩
  rw [show j+1-2 = j-1 by omega]
  exact he
  obtain ⟨a, hh, hs⟩ := ih.2 (i-e) (by omega)
  refine ⟨a, ?_, by omega⟩
  rw [show i = i-e+e by omega, iterate_add_apply, drop.hit]
  exact hh

/-- Per-label bound for actual first-drop chains. Starts may overlap,
and the completed chains may have different numbers of legs. A start
equal to the stopped label is allowed and costs at most c*v. -/
theorem count_chains (S : Finset ℕ) {X c C : ℝ}
    (hX : 4 ≤ X) (hv : 0 < v) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X)
    (chains : ∀ x ∈ S, ∃ j n, Chain R L v j n x)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ StoppingTableCancellation.R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    let M : ℝ := budgetAt R L v
    c * ((v:ℝ) - (12*M+72)) * S.card ≤
      34*X * (1 + 24 * (4*M+24) * (4*M+25) * C) + c*v := by
  dsimp only
  have paths : ∀ x ∈ S.erase v, Stopped v (budgetAt R L v) 0 x := by
    intro x hx
    obtain ⟨hne,hs⟩ := mem_erase.mp hx
    obtain ⟨j,n,p⟩ := chains x hs
    obtain ⟨endpt,path⟩ := p.path
    cases n with
    | zero => exact (hne endpt).elim
    | succ n => exact ⟨n, endpt, by simpa only [Nat.add_zero] using path⟩
  have h := count_stopped (S.erase v) hX hv hc hC
    (fun x hx => sample x (mem_erase.mp hx).2) paths floorRow mix
  have cnt : S.card ≤ (S.erase v).card + 1 := by
    apply le_trans _ (card_insert_le v (S.erase v))
    apply card_le_card
    intro x hx
    by_cases he : x = v <;> simp [he, hx]
  have cs : (S.card:ℝ) ≤ ((S.erase v).card:ℝ) + 1 := by exact_mod_cast cnt
  by_cases hpos : 12*(budgetAt R L v:ℝ)+72 ≤ v
  have hmul := mul_le_mul_of_nonneg_left cs (mul_nonneg hc (sub_nonneg.mpr hpos))
  have hh : 0 ≤ c * (12*(budgetAt R L v:ℝ)+72) := by positivity
  linarith only [h, hmul, hh]
  have hX0 : 0 ≤ X := by linarith only [hX]
  apply le_trans (b := (0:ℝ))
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.mpr (le_of_not_ge hpos))) (Nat.cast_nonneg _)
  positivity

private theorem large_log {k : ℕ} (hk : 9 ≤ k) : 24*k+168 ≤ 2^k := by
  induction k, hk using Nat.le_induction
  decide
  rename_i k hk ih
  rw [pow_succ]
  omega

/-- The per-label estimate (3) of n-f8824df860, with an explicit
constant, for both stopping schedules. Any finite set of odd starts in
the octave is allowed, provided each has a chain to the same v. -/
theorem uniform_label (S : Finset ℕ) {X c C : ℝ}
    (hX : 4 ≤ X) (hv : 0 < v) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hL : L ≤ Nat.log 2 R) (cross : R < 2*v)
    (sample : ∀ x ∈ S, Odd x ∧ X ≤ x ∧ (x:ℝ) < 2*X)
    (chains : ∀ x ∈ S, ∃ j n, Chain R L v j n x)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ StoppingTableCancellation.R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    let M : ℝ := budgetAt R L v
    c * v * S.card ≤ 1024*X * (1 + 24 * (4*M+24) * (4*M+25) * C) := by
  dsimp only
  have hx : 0 ≤ X := by linarith only [hX]
  have hc1 : c ≤ 1 := by simpa [StoppingTableCancellation.R] using floorRow 0 1 (by decide)
  let M : ℝ := budgetAt R L v
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let B := 1 + 24 * (4*M+24) * (4*M+25) * C
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  change c * v * S.card ≤ 1024*X * B
  have hXB : X ≤ X*B := le_mul_of_one_le_right hx hB
  by_cases small : v < 512
  have sub : S ⊆ Icc 1 ⌊2*X⌋₊ := by
    intro x hmem
    have hz := sample x hmem
    exact mem_Icc.mpr ⟨by have := Nat.odd_iff.mp hz.1; omega, Nat.le_floor hz.2.2.le⟩
  have hs := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hs
  have ht : (S.card:ℝ) ≤ 2*X := le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ ⌊2*X⌋₊)
    (Nat.floor_le (by positivity))
  have hv' : (v:ℝ) ≤ 512 := by exact_mod_cast small.le
  have hm : c * (v:ℝ) * S.card ≤ 1*512*(2*X) := by gcongr
  linarith only [hm, hXB]
  by_cases empty : S = ∅
  rw [empty, card_empty, Nat.cast_zero, mul_zero]
  exact mul_nonneg (by positivity) (zero_le_one.trans hB)
  obtain ⟨x,hm⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨j,n,p⟩ := chains x hm
  have hlow : v ≤ x := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(j-1))).trans p.bounds.1
  have hvX : (v:ℝ) ≤ 2*X := (show (v:ℝ) ≤ x by exact_mod_cast hlow).trans (sample x hm).2.2.le
  have hcv := (mul_le_of_le_one_left (Nat.cast_nonneg v : (0:ℝ) ≤ v) hc1).trans hvX
  have hl := Nat.log_mono_right (b := 2) (show R ≤ v*2 by omega)
  rw [Nat.log_mul_base (by decide) hv.ne'] at hl
  have hk : 9 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have lg := (large_log hk).trans (Nat.pow_log_le_self 2 hv.ne')
  have ht : 2 * (12*M+72) ≤ (v:ℝ) := by
    have hb : 2 * (12*budgetAt R L v+72) ≤ v := by
      unfold budgetAt
      omega
    dsimp only [M]
    exact_mod_cast hb
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc)
    (Nat.cast_nonneg S.card)
  have hb : c * ((v:ℝ) - (12*M+72)) * S.card ≤ 34*X*B+c*v :=
    count_chains S hX hv hc hC sample chains floorRow mix
  linarith only [hmul, hb, hcv, hXB, hx]

#print axioms to_mark
#print axioms candidate_spec
#print axioms candidate_inj
#print axioms select_two
#print axioms select_octave
#print axioms Segment.stopped
#print axioms select_stopped
#print axioms Trace.split
#print axioms build_tree
#print axioms tree_of_stopped
#print axioms count_stopped
#print axioms Drop
#print axioms Drop.pos
#print axioms Drop.budget
#print axioms Drop.hit
#print axioms Drop.endpt
#print axioms Drop.before
#print axioms Chain
#print axioms LegSequence.stop
#print axioms LegSequence.leg
#print axioms Drop.bounds
#print axioms Chain.bounds
#print axioms Chain.path
#print axioms count_chains
#print axioms uniform_label

end CollatzConjecture.FirstLandingSiblings
