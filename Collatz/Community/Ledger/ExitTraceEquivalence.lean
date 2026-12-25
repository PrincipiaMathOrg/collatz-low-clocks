import Mathlib
import Collatz.Ledger.LastExit

/-!
# The ancestor trace on exit candidates is small exactly when no orbit diverges

For `β > 1` the ancestor trace `A_β(y) = ∑ u ^ (-β)`, over all `u` whose orbit reaches `y`, is
finite, monotone along the orbit and at least `y ^ (-β)`.  It is a strictly positive explicit
weight, unlike the zero weight behind `SmallExitWeight.statement_iff_noDivergentOrbit`.

* `trace_le_step`, `trace_pos`: the monotonicity and positivity requirements of the last-exit
  step hold unconditionally.
* `trace_smallExit_iff`: for *every* horizon function `H`, smallness of the trace on the exit
  candidates along unbounded cutoffs is equivalent to `NoDivergentOrbit`.  The horizon plays no
  role, and the exponent may depend on the cutoff inside a compact part of `(1, ∞)`.
* `trace_small_family_iff`: the same for every family which contains the last exits of unbounded
  orbits and whose members exceed the cutoff at some later time.
* `trace_sum_iff`: the same for the *sum* of the traces over all permanent exits, because these
  exits have pairwise disjoint ancestor sets.
* `sum_trace_small_of_tendsto`: with exponents tending to infinity the smallness holds whether
  or not some orbit diverges, so it carries no information.

The equivalences restate the open step `NoDivergentOrbit`.  They are not progress on its truth.
-/

namespace CollatzConjecture.ExitTraceEquivalence

open Filter Function Finset

/-- `x ≤ X` and every later state of the orbit is above `X`. -/
def PermanentExit (X x : ℕ) : Prop := x ≤ X ∧ ∀ k : ℕ, X < collatzStep^[k + 1] x

/-- No number reaches two different members of `S`. -/
def AncestorDisjoint (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u, reachesTarget x u → reachesTarget y u → x = y

open Classical in
/-- The contribution of `u` to the trace at `y`. -/
noncomputable def traceTerm (β : ℝ) (y u : ℕ) : ℝ :=
  if reachesTarget y u then (u : ℝ) ^ (-β) else 0

/-- The ancestor trace `A_β(y)`. -/
noncomputable def trace (β : ℝ) (y : ℕ) : ℝ := ∑' u, traceTerm β y u

theorem traceTerm_of_reaches {β : ℝ} {y u : ℕ} (h : reachesTarget y u) :
    traceTerm β y u = (u : ℝ) ^ (-β) := by simp [traceTerm, h]

theorem traceTerm_of_not {β : ℝ} {y u : ℕ} (h : ¬reachesTarget y u) :
    traceTerm β y u = 0 := by simp [traceTerm, h]

theorem pow_nonneg' (β : ℝ) (u : ℕ) : 0 ≤ (u : ℝ) ^ (-β) :=
  Real.rpow_nonneg (Nat.cast_nonneg u) _

theorem traceTerm_nonneg (β : ℝ) (y u : ℕ) : 0 ≤ traceTerm β y u := by
  by_cases h : reachesTarget y u
  · rw [traceTerm_of_reaches h]
    exact pow_nonneg' β u
  · rw [traceTerm_of_not h]

theorem traceTerm_le (β : ℝ) (y u : ℕ) : traceTerm β y u ≤ (u : ℝ) ^ (-β) := by
  by_cases h : reachesTarget y u
  · rw [traceTerm_of_reaches h]
  · rw [traceTerm_of_not h]
    exact pow_nonneg' β u

theorem summable_pow {β : ℝ} (h : 1 < β) : Summable (fun u : ℕ => (u : ℝ) ^ (-β)) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem summable_tail {β : ℝ} (h : 1 < β) (N : ℕ) :
    Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) ^ (-β)) :=
  (summable_nat_add_iff (f := fun u : ℕ => (u : ℝ) ^ (-β)) N).mpr (summable_pow h)

theorem summable_traceTerm {β : ℝ} (h : 1 < β) (y : ℕ) : Summable (traceTerm β y) :=
  Summable.of_nonneg_of_le (traceTerm_nonneg β y) (traceTerm_le β y) (summable_pow h)

theorem trace_nonneg (β : ℝ) (y : ℕ) : 0 ≤ trace β y := tsum_nonneg (traceTerm_nonneg β y)

/-- (W1) The trace is monotone along the orbit. -/
theorem trace_le_step {β : ℝ} (h : 1 < β) (y : ℕ) : trace β y ≤ trace β (collatzStep y) := by
  refine Summable.tsum_le_tsum (fun u => ?_) (summable_traceTerm h y) (summable_traceTerm h _)
  by_cases hr : reachesTarget y u
  · have hr' : reachesTarget (collatzStep y) u := by
      obtain ⟨i, hi⟩ := hr
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi]⟩
    rw [traceTerm_of_reaches hr, traceTerm_of_reaches hr']
  · rw [traceTerm_of_not hr]
    exact traceTerm_nonneg _ _ _

/-- Each ancestor contributes its full term. -/
theorem pow_le_trace {β : ℝ} (h : 1 < β) {y u : ℕ} (hr : reachesTarget y u) :
    (u : ℝ) ^ (-β) ≤ trace β y := by
  rw [← traceTerm_of_reaches (β := β) hr]
  exact (summable_traceTerm h y).le_tsum u (fun v _ => traceTerm_nonneg β y v)

/-- (W2) The trace is positive at every positive state. -/
theorem trace_pos {β : ℝ} (h : 1 < β) {y : ℕ} (hy : 0 < y) : 0 < trace β y := by
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hyR _) (pow_le_trace h ⟨0, rfl⟩)

/-- Every tail of an unbounded orbit is unbounded. -/
theorem exists_large_tail {n : ℕ} (hu : ∀ B, ∃ m, B < collatzStep^[m] n) (j C : ℕ) :
    ∃ m, C < collatzStep^[m] (collatzStep^[j] n) := by
  obtain ⟨m, hm⟩ := hu (C + ∑ k ∈ Finset.range j, collatzStep^[k] n)
  have hjm : j ≤ m := by
    by_contra! hlt
    have h1 : collatzStep^[m] n ≤ ∑ k ∈ Finset.range j, collatzStep^[k] n :=
      Finset.single_le_sum (f := fun k => collatzStep^[k] n)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    omega
  refine ⟨m - j, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjm]
  omega

/-- Smallness along unbounded cutoffs, on any family containing the last exits of unbounded
orbits, excludes divergence. -/
theorem noDivergentOrbit_of_trace_small (E : ℕ → Set ℕ)
    (C2 : ∀ X x, 0 < X → 0 < x → PermanentExit X x →
      (∀ B, ∃ m, B < collatzStep^[m] x) → x ∈ E X)
    {β : ℕ → ℝ} {B : ℝ} (h1 : ∀ X, 1 < β X) (hB : ∀ X, β X ≤ B)
    (small : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ X, R ≤ X ∧ ∀ x ∈ E X, trace (β X) x < ε) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨X, hX, hsmall⟩ :=
    small ((n : ℝ) ^ (-B)) (Real.rpow_pos_of_pos (by linarith) _) n
  obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded hX hu
  have hperm : PermanentExit X (collatzStep^[j] n) := by
    refine ⟨hj, fun k => ?_⟩
    rw [← Function.iterate_add_apply]
    exact hlast _ (by omega)
  have hmem := C2 X _ (hn.trans_le hX) (iterate_collatzStep_pos hn j) hperm
    (exists_large_tail hu j)
  have hlow : (n : ℝ) ^ (-B) ≤ trace (β X) (collatzStep^[j] n) :=
    (Real.rpow_le_rpow_of_exponent_le hnR (by linarith [hB X])).trans
      (pow_le_trace (h1 X) ⟨j, rfl⟩)
  exact absurd (hsmall _ hmem) (not_lt.mpr hlow)

theorem ancestorDisjoint_singleton (x : ℕ) : AncestorDisjoint {x} := by
  intro a ha b hb _ _ _
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]

/-- Two permanent exits at the same cutoff have no common ancestor. -/
theorem permanent_unique {X x y u : ℕ} (hx : PermanentExit X x) (hy : PermanentExit X y)
    (rx : reachesTarget x u) (ry : reachesTarget y u) : x = y := by
  have aux {a b i j : ℕ} (ha : PermanentExit X a) (hb : PermanentExit X b)
      (hi : collatzStep^[i] u = a) (hj : collatzStep^[j] u = b) (hij : i < j) : False := by
    have h := ha.2 (j - i - 1)
    rw [← hi, ← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega, hj] at h
    exact absurd hb.1 (not_le.mpr h)
  obtain ⟨i, hi⟩ := rx
  obtain ⟨j, hj⟩ := ry
  rcases lt_trichotomy i j with h | h | h
  · exact (aux hx hy hi hj h).elim
  · rw [← hi, ← hj, h]
  · exact (aux hy hx hj hi h).elim

open Classical in
/-- The permanent exits at cutoff `X`. -/
noncomputable def permanentExits (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (PermanentExit X)

theorem mem_permanentExits {X x : ℕ} : x ∈ permanentExits X ↔ PermanentExit X x := by
  classical
  rw [permanentExits, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

theorem ancestorDisjoint_permanentExits (X : ℕ) : AncestorDisjoint (permanentExits X) :=
  fun _ hx _ hy _ rx ry =>
    permanent_unique (mem_permanentExits.mp hx) (mem_permanentExits.mp hy) rx ry

/-- Disjointness of the ancestor sets bounds the whole sum by one tail of the zeta series. -/
theorem sum_trace_le {β : ℝ} (h : 1 < β) (S : Finset ℕ) (N : ℕ) (hdisj : AncestorDisjoint S)
    (hN : ∀ u < N, ∀ x ∈ S, reachesTarget x u → u = 0) :
    ∑ x ∈ S, trace β x ≤ ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-β) := by
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ → ℝ, (∀ u, u < N → g u = 0) ∧
      (∀ u, ¬u < N → g u = (u : ℝ) ^ (-β)) :=
    ⟨fun u => if u < N then 0 else (u : ℝ) ^ (-β), fun u hu => by simp [hu],
      fun u hu => by simp [hu]⟩
  have hg0 (u : ℕ) : 0 ≤ g u := by
    by_cases hu : u < N
    · rw [hg1 u hu]
    · rw [hg2 u hu]
      exact pow_nonneg' β u
  have hg : Summable g := by
    refine Summable.of_nonneg_of_le hg0 (fun u => ?_) (summable_pow h)
    by_cases hu : u < N
    · rw [hg1 u hu]
      exact pow_nonneg' β u
    · rw [hg2 u hu]
  have hpoint (u : ℕ) : ∑ x ∈ S, traceTerm β x u ≤ g u := by
    by_cases hex : ∃ x ∈ S, reachesTarget x u
    · obtain ⟨x, hx, hr⟩ := hex
      have hsingle : ∑ y ∈ S, traceTerm β y u = traceTerm β x u :=
        Finset.sum_eq_single_of_mem x hx
          (fun y hy hne => traceTerm_of_not (fun hry => hne (hdisj y hy x hx u hry hr)))
      rw [hsingle]
      by_cases hu : u < N
      · have h0 := hN u hu x hx hr
        rw [traceTerm_of_reaches hr, h0, Nat.cast_zero,
          Real.zero_rpow (by linarith : -β < 0).ne]
        exact hg0 0
      · rw [hg2 u hu]
        exact traceTerm_le β x u
    · have hzero : ∑ y ∈ S, traceTerm β y u = 0 :=
        Finset.sum_eq_zero (fun x hx => traceTerm_of_not (fun hr => hex ⟨x, hx, hr⟩))
      rw [hzero]
      exact hg0 u
  have hhead : ∑ u ∈ Finset.range N, g u = 0 :=
    Finset.sum_eq_zero (fun u hu => hg1 u (Finset.mem_range.mp hu))
  calc ∑ x ∈ S, trace β x
      = ∑' u, ∑ x ∈ S, traceTerm β x u :=
        (Summable.tsum_finsetSum (fun x _ => summable_traceTerm h x)).symm
    _ ≤ ∑' u, g u :=
        Summable.tsum_le_tsum hpoint (summable_sum (fun x _ => summable_traceTerm h x)) hg
    _ = ∑ u ∈ Finset.range N, g u + ∑' k, g (k + N) := (hg.sum_add_tsum_nat_add N).symm
    _ = ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-β) := by
        rw [hhead, zero_add]
        exact tsum_congr (fun k => hg2 (k + N) (by omega))

/-- **Without divergence the total trace of any ancestor-disjoint set tends to zero**, uniformly
over all such sets whose members exceed the cutoff at some later time, and uniformly for
exponents bounded away from one. -/
theorem sum_trace_small (hND : NoDivergentOrbit) {β : ℕ → ℝ} {b : ℝ} (hb : 1 < b)
    (hβ : ∀ X, b ≤ β X) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ X, R ≤ X → ∀ S : Finset ℕ, AncestorDisjoint S →
      (∀ x ∈ S, ∃ k, X < collatzStep^[k] x) → ∑ x ∈ S, trace (β X) x < ε := by
  have ht := tendsto_sum_nat_add (fun u : ℕ => (u : ℝ) ^ (-b))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  have htail : ∑' k : ℕ, ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-b) < ε := hN₀ (N₀ + 1) (Nat.le_succ _)
  have hND' : ∀ n : ℕ, 0 < n → ∃ B, ∀ m, collatzStep^[m] n ≤ B := hND
  choose! C hC using hND'
  refine ⟨∑ u ∈ Finset.range (N₀ + 1), C u, fun X hX S hdisj hup => ?_⟩
  have hs := sum_trace_le (hb.trans_le (hβ X)) S (N₀ + 1) hdisj (by
    intro u hu x hx hr
    by_contra h0
    obtain ⟨i, hi⟩ := hr
    obtain ⟨k, hk⟩ := hup x hx
    rw [← hi, ← Function.iterate_add_apply] at hk
    have h2 := hC u (Nat.pos_of_ne_zero h0) (k + i)
    have h3 : C u ≤ ∑ v ∈ Finset.range (N₀ + 1), C v :=
      Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
    omega)
  refine lt_of_le_of_lt (hs.trans ?_) htail
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_tail (hb.trans_le (hβ X)) _)
    (summable_tail hb _)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (by omega : 1 ≤ k + (N₀ + 1))
  · linarith [hβ X]

/-- An exit candidate exceeds the cutoff after one step, whatever the horizon. -/
theorem exitCandidate_up {X H x : ℕ} (h : ExitCandidate X H x) : X < collatzStep x := by
  have h1 := h.2.1
  have h2 := h.2.2.1
  have he : ¬Even x := by
    rw [Nat.even_iff]
    omega
  have h3 : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
  omega

/-- For each cutoff, a long enough horizon leaves exactly the permanent exits. -/
theorem exists_horizon (X : ℕ) : ∃ H, ∀ x, ExitCandidate X H x ↔ PermanentExit X x := by
  classical
  rcases Nat.eq_zero_or_pos X with h0 | h0
  · refine ⟨0, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := h.1
      have h2 := h.2.1
      omega
    · have h1 := h.1
      have h2 := h.2 0
      have hx : x = 0 := by omega
      rw [hx] at h2
      simp [collatzStep] at h2
  · have hk (x : ℕ) : ∃ k, x ≤ X → ¬PermanentExit X x → collatzStep^[k + 1] x ≤ X := by
      by_cases hx : x ≤ X ∧ ¬PermanentExit X x
      · obtain ⟨hx1, hx2⟩ := hx
        have hne : ∃ k, collatzStep^[k + 1] x ≤ X := by
          by_contra! hall
          exact hx2 ⟨hx1, hall⟩
        obtain ⟨k, hk⟩ := hne
        exact ⟨k, fun _ _ => hk⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
    choose k hk using hk
    refine ⟨∑ x ∈ Finset.range (X + 1), (k x + 1), fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hn
      have h1 := hk x h.1 hn
      have h2 : k x + 1 ≤ ∑ y ∈ Finset.range (X + 1), (k y + 1) :=
        Finset.single_le_sum (f := fun y => k y + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1))
      have h3 := h.2.2.2 (k x) (by omega)
      omega
    · exact exitCandidate_of_lastExit h0 h.1 h.2 _

/-- Without divergence the trace is eventually small on every family whose members exceed the
cutoff at some later time. -/
theorem trace_eventually_small (hND : NoDivergentOrbit) (E : ℕ → Set ℕ)
    (C1 : ∀ X x, x ∈ E X → ∃ k, X < collatzStep^[k] x)
    {β : ℕ → ℝ} {b : ℝ} (hb : 1 < b) (hβ : ∀ X, b ≤ β X) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ X, R ≤ X → ∀ x ∈ E X, trace (β X) x < ε := by
  obtain ⟨R, hR⟩ := sum_trace_small hND hb hβ hε
  refine ⟨R, fun X hX x hx => ?_⟩
  have h := hR X hX {x} (ancestorDisjoint_singleton x) (by
    intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact C1 X x hx)
  rwa [Finset.sum_singleton] at h

/-- **Family form.**  Take any family that contains the last exits of unbounded orbits and whose
members exceed the cutoff at some later time.  Smallness of the trace on it, along unbounded
cutoffs, is equivalent to `NoDivergentOrbit`. -/
theorem trace_small_family_iff (E : ℕ → Set ℕ)
    (C1 : ∀ X x, x ∈ E X → ∃ k, X < collatzStep^[k] x)
    (C2 : ∀ X x, 0 < X → 0 < x → PermanentExit X x →
      (∀ B, ∃ m, B < collatzStep^[m] x) → x ∈ E X)
    {β : ℕ → ℝ} {b B : ℝ} (hb : 1 < b) (hβ : ∀ X, b ≤ β X) (hB : ∀ X, β X ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ X, R ≤ X ∧ ∀ x ∈ E X, trace (β X) x < ε) ↔
      NoDivergentOrbit := by
  constructor
  · exact noDivergentOrbit_of_trace_small E C2 (fun X => hb.trans_le (hβ X)) hB
  · intro hND ε hε R
    obtain ⟨R', hR'⟩ := trace_eventually_small hND E C1 hb hβ hε
    exact ⟨max R R', le_max_left _ _, hR' _ (le_max_right _ _)⟩

/-- **Trace form of the last-exit step.**  For every horizon function, the ancestor trace is
small on the exit candidates along unbounded cutoffs if and only if no positive orbit is
unbounded. -/
theorem trace_smallExit_iff (H : ℕ → ℕ) {β : ℕ → ℝ} {b B : ℝ} (hb : 1 < b)
    (hβ : ∀ X, b ≤ β X) (hB : ∀ X, β X ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → trace (β X) x < ε) ↔ NoDivergentOrbit :=
  trace_small_family_iff (fun X => {x | ExitCandidate X (H X) x})
    (fun X _ hx => ⟨1, exitCandidate_up (H := H X) hx⟩)
    (fun X _ hX _ hp _ => exitCandidate_of_lastExit hX hp.1 hp.2 (H X)) hb hβ hB

/-- The fixed-exponent case. -/
theorem trace_smallExit_iff_const (H : ℕ → ℕ) {β : ℝ} (hβ : 1 < β) :
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → trace β x < ε) ↔ NoDivergentOrbit :=
  trace_smallExit_iff H (β := fun _ => β) hβ (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Sum form.**  Smallness of the total trace of the permanent exits, along unbounded cutoffs,
is also equivalent to `NoDivergentOrbit`. -/
theorem trace_sum_iff {β : ℕ → ℝ} {b B : ℝ} (hb : 1 < b) (hβ : ∀ X, b ≤ β X)
    (hB : ∀ X, β X ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∑ x ∈ permanentExits X, trace (β X) x < ε) ↔ NoDivergentOrbit := by
  constructor
  · intro small
    refine noDivergentOrbit_of_trace_small (fun X => {x | PermanentExit X x})
      (fun _ _ _ _ hp _ => hp) (fun X => hb.trans_le (hβ X)) hB (fun ε hε R => ?_)
    obtain ⟨X, hX, hs⟩ := small ε hε R
    refine ⟨X, hX, fun x hx => lt_of_le_of_lt ?_ hs⟩
    exact Finset.single_le_sum (f := fun y => trace (β X) y) (fun y _ => trace_nonneg _ y)
      (mem_permanentExits.mpr hx)
  · intro hND ε hε R
    obtain ⟨R', hR'⟩ := sum_trace_small hND hb hβ hε
    exact ⟨max R R', le_max_left _ _, hR' _ (le_max_right _ _) _
      (ancestorDisjoint_permanentExits _)
      (fun x hx => ⟨1, (mem_permanentExits.mp hx).2 0⟩)⟩

/-- **Exponents tending to infinity trivialise the estimate**: the total trace of an
ancestor-disjoint set whose members later exceed the cutoff then tends to zero whether or not
some orbit diverges. -/
theorem sum_trace_small_of_tendsto {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℕ, ∀ X, R ≤ X → ∀ S : Finset ℕ, AncestorDisjoint S →
      (∀ x ∈ S, ∃ k, X < collatzStep^[k] x) → ∑ x ∈ S, trace (β X) x < ε := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ)) := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    rw [hCdef]
    exact tsum_nonneg (fun k => pow_nonneg' 2 (k + 2))
  have hs2 := summable_tail (by norm_num : (1 : ℝ) < 2) 2
  obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atTop.mp hβ (3 + 2 * C / ε))
  refine ⟨max R 4, fun X hX S hdisj hup => ?_⟩
  have hβX : 3 + 2 * C / ε ≤ β X := hR X ((le_max_left _ _).trans hX)
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hCε : 0 ≤ 2 * C / ε := div_nonneg (by linarith) hε.le
  have h1 : 1 < β X := by linarith
  have hsum := sum_trace_le h1 S 2 hdisj (by
    intro u hu x hx hr
    by_contra h0
    have hu1 : u = 1 := by omega
    obtain ⟨i, hi⟩ := hr
    obtain ⟨k, hk⟩ := hup x hx
    rw [← hi, ← Function.iterate_add_apply, hu1] at hk
    rcases iterate_one_mem (k + i) with h | h | h <;> rw [h] at hk <;> omega)
  have hterm (k : ℕ) : ((k + 2 : ℕ) : ℝ) ^ (-β X) ≤
      (2 : ℝ) ^ (2 - β X) * ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by linarith
    have e : -β X = (2 - β X) + -(2 : ℝ) := by ring
    rw [e, Real.rpow_add hk0]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg' 2 (k + 2))
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hk (by linarith)
  have hle : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-β X) ≤ (2 : ℝ) ^ (2 - β X) * C := by
    rw [hCdef, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (summable_tail h1 2) (hs2.mul_left _)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = β X - 2 := ⟨_, rfl⟩
  have hs : 2 * C / ε < s := by linarith
  have hs0 : 0 < s := lt_of_le_of_lt hCε hs
  have hpow : (2 : ℝ) ^ (2 - β X) ≤ 2 / s := by
    have e : (2 : ℝ) ^ (2 - β X) = (Real.exp (Real.log 2 * s))⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg, hsdef]
      congr 1
      ring
    have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : s / 2 ≤ Real.exp (Real.log 2 * s) := by
      have h2 := Real.add_one_le_exp (Real.log 2 * s)
      have h3 := mul_le_mul_of_nonneg_right hl hs0.le
      linarith
    have e2 : 2 / s = (s / 2)⁻¹ := by rw [inv_div]
    rw [e, e2]
    exact inv_anti₀ (by linarith) hexp
  calc ∑ x ∈ S, trace (β X) x ≤ (2 : ℝ) ^ (2 - β X) * C := hsum.trans hle
    _ ≤ 2 / s * C := mul_le_mul_of_nonneg_right hpow hC
    _ = 2 * C / s := by ring
    _ < ε := by
        rw [div_lt_iff₀ hs0]
        rw [div_lt_iff₀ hε] at hs
        linarith

#print axioms trace_le_step
#print axioms trace_pos
#print axioms trace_smallExit_iff
#print axioms trace_small_family_iff
#print axioms trace_sum_iff
#print axioms sum_trace_small_of_tendsto

end CollatzConjecture.ExitTraceEquivalence
