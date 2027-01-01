import Mathlib
import Collatz.Community.Ledger.FirstPassageSmoothing

/-! # Unweighted first-visit date atoms from dated one-step averaging

The concrete instance of `FirstPassageSmoothing.date_atom_log`: the law of the date of the first
visit of a uniform start `x ∈ [1, ⌊2^w⌋]` to a finite target `Y` under the shortcut map
`T x = x/2` (even), `(3x+1)/2` (odd).

* `mass Y w s` = Pr(first visit of `x` to `Y` happens at step `s`), `x` uniform on `[1, ⌊2^w⌋]`
  (zero for `s < 0`).
* `DatedOneStepAveraging Y u A C` (an explicit HYPOTHESIS, not an axiom): for all real
  `w ≥ u + 1` and every finite set `S` of dates,
  `∑_{s ∈ S} |2·mass w s − mass (w−1) (s−1) − mass (w−1+log₂3) (s−1)| ≤ C (w − u)^{−A}`.
  This is Plasma AI's Lemma 10.6 (`one_step_averaging`, github.com/plasma-ai/collatz) in the dated
  form refereed in n-f1d906a41c, for targets `Y ⊆ [1, 2^u]`; it is not proved here.
* `unweighted_first_visit_date_atom`: under that hypothesis, for `u + 1 ≤ r`, `2 ≤ r`, `r + 1 < w`,
  `mass Y w s ≤ 3/√(w−r) + ⌈8(w−r)⌉·C(r−u)^{−A}/2 + 19/(w−r)` for every date `s`.

This is the UNWEIGHTED first-visit date atom only. It is not W (9) (IteratedSmoothing), not the
weighted (C1358) form, and not the strict-row or shell statements of n-2012ff4782.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.FirstVisitDateAtom

open CollatzConjecture.FirstPassageSmoothing Classical

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `x` visits `Y` for the first time at step `n` (time zero counts). -/
def FirstVisitAt (Y : Finset ℕ) (x n : ℕ) : Prop :=
  T^[n] x ∈ Y ∧ ∀ i < n, T^[i] x ∉ Y

/-- The same with an integer date (never at a negative date). -/
def FirstVisitAtZ (Y : Finset ℕ) (x : ℕ) (s : ℤ) : Prop :=
  0 ≤ s ∧ FirstVisitAt Y x s.toNat

/-- The number of starts at scale `w`: `⌊2^w⌋`. -/
noncomputable def size (w : ℝ) : ℕ := ⌊(2 : ℝ) ^ w⌋₊

/-- Starts in `[1, N]` whose first visit to `Y` is at date `s`. -/
noncomputable def count (Y : Finset ℕ) (N : ℕ) (s : ℤ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun x => FirstVisitAtZ Y x s)).card

/-- Pr(first visit to `Y` at date `s`) for `x` uniform on `[1, ⌊2^w⌋]`. -/
noncomputable def mass (Y : Finset ℕ) (w : ℝ) (s : ℤ) : ℝ :=
  (count Y (size w) s : ℝ) / (size w : ℝ)

/-- Plasma AI's Lemma 10.6 in dated `ℓ¹` form (hypothesis). -/
def DatedOneStepAveraging (Y : Finset ℕ) (u A C : ℝ) : Prop :=
  ∀ w : ℝ, u + 1 ≤ w → ∀ S : Finset ℤ,
    ∑ s ∈ S, |2 * mass Y w s - mass Y (w - 1) (s - 1) - mass Y (w - 1 + Real.logb 2 3) (s - 1)|
      ≤ C * (w - u) ^ (-A)

theorem firstVisit_unique {Y : Finset ℕ} {x : ℕ} {s s' : ℤ} (h : FirstVisitAtZ Y x s)
    (h' : FirstVisitAtZ Y x s') : s = s' := by
  obtain ⟨hs0, hs1, hs2⟩ := h
  obtain ⟨hs0', hs1', hs2'⟩ := h'
  have e : s.toNat = s'.toNat := by
    rcases lt_trichotomy s.toNat s'.toNat with hlt | heq | hgt
    · exact absurd hs1 (hs2' _ hlt)
    · exact heq
    · exact absurd hs1' (hs2 _ hgt)
  rw [← Int.toNat_of_nonneg hs0, ← Int.toNat_of_nonneg hs0', e]

theorem count_le (Y : Finset ℕ) (N : ℕ) (s : ℤ) : count Y N s ≤ N := by
  unfold count
  have := Finset.card_filter_le (Finset.Icc 1 N) (fun x => FirstVisitAtZ Y x s)
  simpa using this

theorem count_mono (Y : Finset ℕ) {N N' : ℕ} (h : N' ≤ N) (s : ℤ) : count Y N' s ≤ count Y N s := by
  unfold count
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc le_rfl h

theorem sum_count_le (Y : Finset ℕ) (N : ℕ) (S : Finset ℤ) : ∑ s ∈ S, count Y N s ≤ N := by
  unfold count
  calc ∑ s ∈ S, ((Finset.Icc 1 N).filter (fun x => FirstVisitAtZ Y x s)).card
      = ∑ x ∈ Finset.Icc 1 N, (S.filter (fun s => FirstVisitAtZ Y x s)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _x ∈ Finset.Icc 1 N, 1 := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact firstVisit_unique ha.2 hb.2
    _ = N := by simp

theorem mass_nonneg (Y : Finset ℕ) (w : ℝ) (s : ℤ) : 0 ≤ mass Y w s := by
  unfold mass
  positivity

theorem mass_le_one (Y : Finset ℕ) (w : ℝ) (s : ℤ) : mass Y w s ≤ 1 := by
  unfold mass
  have h : (count Y (size w) s : ℝ) ≤ size w := by exact_mod_cast count_le Y (size w) s
  rcases Nat.eq_zero_or_pos (size w) with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact h

theorem sum_mass_le (Y : Finset ℕ) (w : ℝ) (S : Finset ℤ) : ∑ s ∈ S, mass Y w s ≤ 1 := by
  unfold mass
  rw [← Finset.sum_div]
  have h : ((∑ s ∈ S, count Y (size w) s : ℕ) : ℝ) ≤ size w := by
    exact_mod_cast sum_count_le Y (size w) S
  push_cast at h
  rcases Nat.eq_zero_or_pos (size w) with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact h

/-- Scale comparison: for `2 ≤ r` and `r − 1 < w' ≤ r`, `⌊2^r⌋ ≤ 3⌊2^{w'}⌋` and `2 ≤ ⌊2^{w'}⌋`. -/
theorem size_compare {r w' : ℝ} (hr : 2 ≤ r) (h1 : r - 1 < w') (h2 : w' ≤ r) :
    size w' ≤ size r ∧ 2 ≤ size w' ∧ (size r : ℝ) ≤ 3 * size w' := by
  have hmono : (2 : ℝ) ^ w' ≤ 2 ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have hlt : (2 : ℝ) ^ (r - 1) < 2 ^ w' := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  have hge : (2 : ℝ) ≤ 2 ^ (r - 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤ r - 1)
    simpa using this
  have hsplit : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [show r = (r - 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    ring_nf
  have hA : size w' ≤ size r := Nat.floor_le_floor hmono
  have hB : 2 ≤ size w' := by
    unfold size
    apply Nat.le_floor
    push_cast
    linarith
  have hfl : (2 : ℝ) ^ w' < size w' + 1 := by
    unfold size
    exact Nat.lt_floor_add_one _
  have hr' : (size r : ℝ) ≤ 2 ^ r := by
    unfold size
    exact Nat.floor_le (by positivity)
  have hB' : (2 : ℝ) ≤ size w' := by exact_mod_cast hB
  refine ⟨hA, hB, ?_⟩
  linarith

theorem mass_dominated (Y : Finset ℕ) {r w' : ℝ} (hr : 2 ≤ r) (h1 : r - 1 < w') (h2 : w' ≤ r)
    (s : ℤ) : mass Y w' s ≤ 3 * mass Y r s := by
  obtain ⟨hA, hB, hC⟩ := size_compare hr h1 h2
  have hcm : (count Y (size w') s : ℝ) ≤ count Y (size r) s := by
    exact_mod_cast count_mono Y hA s
  have hn : (0 : ℝ) < size w' := by
    have : (2 : ℝ) ≤ size w' := by exact_mod_cast hB
    linarith
  have hN : (0 : ℝ) < size r := by
    have : (size w' : ℝ) ≤ size r := by exact_mod_cast hA
    linarith
  unfold mass
  have key : 3 * ((count Y (size r) s : ℝ) / size r) - (count Y (size w') s : ℝ) / size w'
      = (3 * (count Y (size r) s : ℝ) * size w' - (count Y (size w') s : ℝ) * size r)
          / (size r * size w') := by
    field_simp
  have hnum : 0 ≤ 3 * (count Y (size r) s : ℝ) * size w' - (count Y (size w') s : ℝ) * size r := by
    have hc0 : (0 : ℝ) ≤ count Y (size w') s := by positivity
    nlinarith
  have : 0 ≤ 3 * ((count Y (size r) s : ℝ) / size r) - (count Y (size w') s : ℝ) / size w' := by
    rw [key]
    exact div_nonneg hnum (by positivity)
  linarith

theorem H1_of_dated {Y : Finset ℕ} {u A C r : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : u + 1 ≤ r)
    (h : DatedOneStepAveraging Y u A C) :
    H1 (Real.logb 2 3) r (C * (r - u) ^ (-A) / 2) (mass Y) := by
  intro w hw s
  have h1 := h w (by linarith) {s}
  rw [Finset.sum_singleton] at h1
  have hmono : (w - u) ^ (-A) ≤ (r - u) ^ (-A) := by
    first
      | exact Real.rpow_le_rpow_of_exponent_nonpos (by linarith) (by linarith) (by linarith)
      | exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hC2 : C * (w - u) ^ (-A) ≤ C * (r - u) ^ (-A) := mul_le_mul_of_nonneg_left hmono hC
  have e : mass Y w s - (mass Y (w - 1) (s - 1) + mass Y (w - 1 + Real.logb 2 3) (s - 1)) / 2
      = (2 * mass Y w s - mass Y (w - 1) (s - 1) - mass Y (w - 1 + Real.logb 2 3) (s - 1)) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  linarith

/-- **Unweighted first-visit date atom**, conditional on Plasma AI's dated Lemma 10.6 (hypothesis
`DatedOneStepAveraging`). For a uniform start on `[1, ⌊2^w⌋]` and a finite target `Y`, every date
`s` of the first visit has probability at most `3/√(w−r) + ⌈8(w−r)⌉·C(r−u)^{−A}/2 + 19/(w−r)`. -/
theorem unweighted_first_visit_date_atom {Y : Finset ℕ} {u A C r w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hr : u + 1 ≤ r) (hr2 : 2 ≤ r) (hw : r + 1 < w) (hL : DatedOneStepAveraging Y u A C)
    (s : ℤ) :
    mass Y w s ≤
      3 / Real.sqrt (w - r) + (⌈8 * (w - r)⌉₊ : ℝ) * (C * (r - u) ^ (-A) / 2) + 19 / (w - r) := by
  have hε : 0 ≤ C * (r - u) ^ (-A) / 2 := by
    have : 0 ≤ (r - u) ^ (-A) := Real.rpow_nonneg (by linarith) _
    positivity
  have hm1 : ∀ w s, |mass Y w s| ≤ 1 := fun w s =>
    abs_le.mpr ⟨by linarith [mass_nonneg Y w s], mass_le_one Y w s⟩
  have hg0 : ∀ s, 0 ≤ 3 * mass Y r s := fun s => by linarith [mass_nonneg Y r s]
  have hgS : ∀ S : Finset ℤ, ∑ s ∈ S, 3 * mass Y r s ≤ 3 := by
    intro S
    rw [← Finset.mul_sum]
    linarith [sum_mass_le Y r S]
  have hgs : Summable (fun s => 3 * mass Y r s) := summable_of_sum_le hg0 hgS
  have hG : ∑' s, 3 * mass Y r s ≤ 3 := tsum_le_of_sum_le' (by norm_num) hgS
  exact date_atom_log hε hm1 (H1_of_dated hA hC hr hL) hg0 hgs hG
    (fun w' s h1 h2 => mass_dominated Y hr2 h1 h2 s) hw s

end CollatzConjecture.FirstVisitDateAtom
