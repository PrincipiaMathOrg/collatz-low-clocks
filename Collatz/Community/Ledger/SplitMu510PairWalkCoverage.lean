import Mathlib
import Collatz.Community.Ledger.PairWalkBranch
import Collatz.Community.Ledger.SplitMu510CoverageAssembly

/-!
# SplitMu510 coverage in actual pair-walk terms (lean-fbbf873c0277 / lean-647421c29819)

The landed SplitMu510 files (CoverageFinal, CertInterface, WordChoice)
take `A`, `S`, `idx` as free naturals. Here they are the actual objects of
the pair walk of n-c807877569 (transition `PairWalkBranch.pairStep`):
a return word at an odd integer `m` is a choice list `w : List Bool` with
`8 ≤ |w| ≤ 25` whose run from `(2, m)` ends at `(2, m')` with `m'` odd;
`A` = number of trips (alpha = 3 steps), `S = |w|`, `land = m'`, and
`Phi(x) = phiBin (binOf (x mod 2^26))` with the landed concrete `phiBin`.

Proved, sorry-free:
* `run_shift`: inputs agreeing mod `2^(n+|w|)` give the same `k`-end and
  trips and landings agreeing mod `2^n` (2-adic lifting, any integer).
* `coverage`: a finite certificate `Cert` (deep bins: a word on the residue
  mod `2^26` with `25A-6S ≤ thr`; non-deep bins: the per-return inequality
  on every odd residue mod `2^51`) implies the per-return inequality for
  EVERY odd integer `m`.
* `steered_telescope`: from every odd start, one infinite steered return
  sequence whose partial sums of `score + (51/100) S` are bounded by the
  Phi range, uniformly in the number of returns.
* `coverage_mu510`, `uniform_mu510`, `ratio_mu510`: the instantiation at the
  landed `phiBin`, `deepCodes`, `deepThreshold`: bound `1049/40`, i.e.
  `25 ΣA ≤ (549/100) ΣS + 1049/40` for all K.

NOT proved here: `Cert phiBin binOf deepCodes deepThreshold` for the
author's dloop9 table `binOf` (2^25 entries, 11291694 RLE runs per
n-186a8594c6), which remains the single explicit hypothesis.
-/

namespace CollatzConjecture.SplitMu510PairWalkCoverage

open CollatzConjecture.PairWalkEvenRun
open CollatzConjecture.PairWalkBranch
open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510CoverageAssembly

theorem pairStep_def (k m : ℤ) (p : Bool) : pairStep k m p =
    (if Even m then
      if p then (k, (3 * m + Ck k) / 2) else (k, m / 2)
    else if 2 < k then
      if p then (k + 1, (3 * m - 1) / 2) else (k - 1, (m + 3 ^ (k - 3).toNat) / 2)
    else if k < 2 then
      if p then (k + 1, (m - 3 ^ (1 - k).toNat) / 2) else (k - 1, (3 * m + 1) / 2)
    else
      if p then (3, (3 * m - 1) / 2) else (1, (3 * m + 1) / 2)) := rfl

/-- Trip indicator: the step multiplies by 3 (alpha = 3). -/
def trip (k m : ℤ) (p : Bool) : ℕ :=
  if Even m then (if p then 1 else 0)
  else if 2 < k then (if p then 1 else 0)
  else if k < 2 then (if p then 0 else 1)
  else 1

/-- Run a choice word from `(k, m)`: final `k`, final `x`, trip count. -/
def run : ℤ → ℤ → List Bool → ℤ × ℤ × ℕ
  | k, m, [] => (k, m, 0)
  | k, m, p :: w =>
      let r := run (pairStep k m p).1 (pairStep k m p).2 w
      (r.1, r.2.1, r.2.2 + trip k m p)

theorem half_shift (x y : ℤ) : (x + y * 2) / 2 = x / 2 + y := by
  omega

theorem even_iff_of_shift {m t : ℤ} {n : ℕ} :
    Even (m + 2 ^ (n + 1) * t) ↔ Even m := by
  have h : (2 : ℤ) ^ (n + 1) * t = 2 * (2 ^ n * t) := by ring
  rw [h, Int.even_add]
  simp

/-- One step: a shift by `2^(n+1) t` gives the same branch and trip
and shifts the successor by `alpha * 2^n * t`. -/
theorem step_shift (k m t : ℤ) (n : ℕ) (p : Bool) :
    (pairStep k (m + 2 ^ (n + 1) * t) p).1 = (pairStep k m p).1 ∧
    trip k (m + 2 ^ (n + 1) * t) p = trip k m p ∧
    ∃ t' : ℤ, (pairStep k (m + 2 ^ (n + 1) * t) p).2
      = (pairStep k m p).2 + 2 ^ n * t' := by
  have hev := (even_iff_of_shift (m := m) (t := t) (n := n))
  have h2 : (2 : ℤ) ^ (n + 1) * t = (2 ^ n * t) * 2 := by ring
  simp only [pairStep_def]
  unfold trip
  by_cases he : Even m
  · have he' : Even (m + 2 ^ (n + 1) * t) := hev.mpr he
    simp only [he, he', ite_true]
    cases p
    · refine ⟨by first | rfl | trivial, by first | rfl | trivial, t, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [h2, half_shift]
    · refine ⟨by first | rfl | trivial, by first | rfl | trivial, 3 * t, ?_⟩
      simp only [ite_true]
      rw [show 3 * (m + 2 ^ (n + 1) * t) + Ck k
          = (3 * m + Ck k) + (2 ^ n * (3 * t)) * 2 by ring, half_shift]
  · have he' : ¬ Even (m + 2 ^ (n + 1) * t) := fun h => he (hev.mp h)
    simp only [he, he', ite_false]
    by_cases hk : 2 < k
    · simp only [hk, ite_true]
      cases p
      · refine ⟨by first | rfl | trivial, by first | rfl | trivial, t, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        rw [show m + 2 ^ (n + 1) * t + 3 ^ (k - 3).toNat
            = (m + 3 ^ (k - 3).toNat) + (2 ^ n * t) * 2 by ring, half_shift]
      · refine ⟨by first | rfl | trivial, by first | rfl | trivial, 3 * t, ?_⟩
        simp only [ite_true]
        rw [show 3 * (m + 2 ^ (n + 1) * t) - 1
            = (3 * m - 1) + (2 ^ n * (3 * t)) * 2 by ring, half_shift]
    · simp only [hk, ite_false]
      by_cases hk2 : k < 2
      · simp only [hk2, ite_true]
        cases p
        · refine ⟨by first | rfl | trivial, by first | rfl | trivial, 3 * t, ?_⟩
          simp only [Bool.false_eq_true, ite_false]
          rw [show 3 * (m + 2 ^ (n + 1) * t) + 1
              = (3 * m + 1) + (2 ^ n * (3 * t)) * 2 by ring, half_shift]
        · refine ⟨by first | rfl | trivial, by first | rfl | trivial, t, ?_⟩
          simp only [ite_true]
          rw [show m + 2 ^ (n + 1) * t - 3 ^ (1 - k).toNat
              = (m - 3 ^ (1 - k).toNat) + (2 ^ n * t) * 2 by ring, half_shift]
      · simp only [hk2, ite_false]
        cases p
        · refine ⟨by first | rfl | trivial, by first | rfl | trivial, 3 * t, ?_⟩
          simp only [Bool.false_eq_true, ite_false]
          rw [show 3 * (m + 2 ^ (n + 1) * t) + 1
              = (3 * m + 1) + (2 ^ n * (3 * t)) * 2 by ring, half_shift]
        · refine ⟨by first | rfl | trivial, by first | rfl | trivial, 3 * t, ?_⟩
          simp only [ite_true]
          rw [show 3 * (m + 2 ^ (n + 1) * t) - 1
              = (3 * m - 1) + (2 ^ n * (3 * t)) * 2 by ring, half_shift]

/-- Word lifting: inputs agreeing mod `2^(n + |w|)` have the same
k-path end and trip count, and outputs agreeing mod `2^n`. -/
theorem run_shift (w : List Bool) : ∀ (k m t : ℤ) (n : ℕ),
    (run k (m + 2 ^ (n + w.length) * t) w).1 = (run k m w).1 ∧
    (run k (m + 2 ^ (n + w.length) * t) w).2.2 = (run k m w).2.2 ∧
    ∃ t' : ℤ, (run k (m + 2 ^ (n + w.length) * t) w).2.1
      = (run k m w).2.1 + 2 ^ n * t' := by
  induction w with
  | nil =>
      intro k m t n
      exact ⟨rfl, rfl, t, by simp [run]⟩
  | cons p w ih =>
      intro k m t n
      have hlen : n + (p :: w).length = (n + w.length) + 1 := by
        simp; omega
      rw [hlen]
      obtain ⟨hk, htr, t1, ht1⟩ := step_shift k m t (n + w.length) p
      obtain ⟨hk', htr', t2, ht2⟩ :=
        ih (pairStep k m p).1 (pairStep k m p).2 t1 n
      simp only [run]
      rw [hk, htr, ht1]
      exact ⟨hk', by rw [htr'], t2, ht2⟩

theorem trips_le_length (w : List Bool) : ∀ k m : ℤ, (run k m w).2.2 ≤ w.length := by
  induction w with
  | nil => intro k m; simp [run]
  | cons p w ih =>
      intro k m
      simp only [run, List.length_cons]
      have h := ih (pairStep k m p).1 (pairStep k m p).2
      have ht : trip k m p ≤ 1 := by
        unfold trip; split_ifs <;> simp
      omega


/-! ## Returns, per-return inequality, certificate -/

/-- Residue of `m` mod `2^26` as a natural number (the Phi key). -/
def res26 (m : ℤ) : ℕ := (m % 2 ^ 26).toNat

/-- `w` is a return word at `m`: `8 ≤ |w| ≤ 25`, the run from `(2, m)`
ends at `k = 2` with odd `x`. -/
def Returns (w : List Bool) (m : ℤ) : Prop :=
  8 ≤ w.length ∧ w.length ≤ 25 ∧ (run 2 m w).1 = 2 ∧ Odd (run 2 m w).2.1

/-- Trip count `A` of the word at `m`. -/
def tripsA (w : List Bool) (m : ℤ) : ℕ := (run 2 m w).2.2

/-- Landing `m'` of the word at `m`. -/
def land (w : List Bool) (m : ℤ) : ℤ := (run 2 m w).2.1

/-- Per-return quantity `score + (51/100) S` with `score = 25A - 6S`. -/
def retVal (w : List Bool) (m : ℤ) : ℚ :=
  (25 * (tripsA w m : ℚ) - 6 * (w.length : ℚ)) + (51 / 100) * (w.length : ℚ)

/-- The per-return inequality at `m` for word `w`, with
`Phi(x) = phi (binOf (x mod 2^26))`. -/
def PerReturn (phi : ℕ → ℚ) (binOf : ℕ → ℕ) (w : List Bool) (m : ℤ) : Prop :=
  Returns w m ∧
    retVal w m + phi (binOf (res26 (land w m))) - phi (binOf (res26 m)) ≤ 0

/-- The finite certificate, in the deep/non-deep split of the source
check: deep bins need only a word on the residue mod `2^26` with
`25A - 6S ≤ thr`; non-deep bins need the per-return inequality on
every odd residue mod `2^51` (start mod `2^26`, lift mod `2^25`). -/
def Cert (phi : ℕ → ℚ) (binOf : ℕ → ℕ) (D : Finset ℕ) (thr : ℕ → ℤ) : Prop :=
  (∀ r : ℕ, r < 2 ^ 26 → r % 2 = 1 → binOf r ∈ D →
      ∃ w : List Bool, Returns w r ∧
        25 * (tripsA w r : ℤ) - 6 * (w.length : ℤ) ≤ thr (binOf r)) ∧
  (∀ r : ℕ, r < 2 ^ 51 → r % 2 = 1 → binOf (r % 2 ^ 26) ∉ D →
      ∃ w : List Bool, PerReturn phi binOf w r)

theorem res26_shift (x t : ℤ) (n : ℕ) (hn : 26 ≤ n) :
    res26 (x + 2 ^ n * t) = res26 x := by
  unfold res26
  congr 1
  have : (2 : ℤ) ^ n * t = 2 ^ 26 * (2 ^ (n - 26) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]
  rw [this, Int.add_mul_emod_self_left]

theorem odd_shift (x t : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    Odd (x + 2 ^ n * t) ↔ Odd x := by
  have : (2 : ℤ) ^ n * t = 2 * (2 ^ (n - 1) * t) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  rw [this, Int.odd_add]
  simp

/-- Transfer of a return word from `r` to `r + 2^N t` when
`|w| + n0 ≤ N`: same `k`-end and trips, landing shifted by a multiple
of `2^(N - |w|)`. -/
theorem transfer (w : List Bool) (r t : ℤ) (N : ℕ) (hN : w.length ≤ N) :
    (run 2 (r + 2 ^ N * t) w).1 = (run 2 r w).1 ∧
    tripsA w (r + 2 ^ N * t) = tripsA w r ∧
    ∃ t' : ℤ, land w (r + 2 ^ N * t) = land w r + 2 ^ (N - w.length) * t' := by
  have hN' : N = (N - w.length) + w.length := by omega
  have h := run_shift w 2 r t (N - w.length)
  rw [← hN'] at h
  exact h

theorem returns_transfer {w : List Bool} {r t : ℤ} {N : ℕ}
    (hN : w.length + 1 ≤ N) (h : Returns w r) : Returns w (r + 2 ^ N * t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hk, -, t', ht'⟩ := transfer w r t N (by omega)
  refine ⟨h1, h2, by rw [hk, h3], ?_⟩
  have : (run 2 (r + 2 ^ N * t) w).2.1 = land w (r + 2 ^ N * t) := rfl
  rw [this, ht', odd_shift _ _ _ (by omega)]
  exact h4

theorem decomp (m : ℤ) (N : ℕ) :
    m = ((m % 2 ^ N).toNat : ℤ) + 2 ^ N * (m / 2 ^ N) := by
  have hnn : 0 ≤ m % 2 ^ N := Int.emod_nonneg _ (by positivity)
  rw [Int.toNat_of_nonneg hnn]
  exact (Int.emod_add_mul_ediv m (2 ^ N)).symm

theorem toNat_emod_odd {m : ℤ} (hm : Odd m) (N : ℕ) (hN : 1 ≤ N) :
    (m % 2 ^ N).toNat % 2 = 1 := by
  have hnn : 0 ≤ m % 2 ^ N := Int.emod_nonneg _ (by positivity)
  have hdvd : (2 : ℤ) ∣ 2 ^ N := dvd_pow_self 2 (by omega)
  have key : (m % 2 ^ N) % 2 = 1 := by
    rw [Int.emod_emod_of_dvd _ hdvd]
    exact Int.odd_iff.mp hm
  omega

theorem toNat_emod_lt (m : ℤ) (N : ℕ) : (m % 2 ^ N).toNat < 2 ^ N := by
  have hnn : 0 ≤ m % 2 ^ N := Int.emod_nonneg _ (by positivity)
  have hlt : m % 2 ^ N < 2 ^ N := Int.emod_lt_of_pos _ (by positivity)
  have hc : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by push_cast; rfl
  omega

theorem res26_natCast (r : ℕ) : res26 (r : ℤ) = r % 2 ^ 26 := by
  unfold res26
  omega

theorem res26_lt (m : ℤ) : res26 m < 2 ^ 26 := toNat_emod_lt m 26

/-- Coverage: the finite certificate plus the deep analytic bound give,
for EVERY odd integer `m`, a genuine pair-walk return word satisfying
the per-return inequality. -/
theorem coverage (phi : ℕ → ℚ) (binOf : ℕ → ℕ) (D : Finset ℕ) (thr : ℕ → ℤ)
    (hdeepB : ∀ code land' A S : ℕ, code ∈ D → A < 26 → 8 ≤ S → S ≤ 25 →
      25 * (A : ℤ) - 6 * (S : ℤ) ≤ thr code →
      (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
        + phi land' - phi code ≤ 0)
    (hc : Cert phi binOf D thr) :
    ∀ m : ℤ, Odd m → ∃ w : List Bool, PerReturn phi binOf w m := by
  intro m hm
  obtain ⟨hcD, hcN⟩ := hc
  by_cases hd : binOf (res26 m) ∈ D
  · -- deep: word on the residue mod 2^26
    have hr := decomp m 26
    obtain ⟨w, hw, hsc⟩ := hcD (res26 m) (res26_lt m)
      (toNat_emod_odd hm 26 (by norm_num)) hd
    have hw' := hw
    obtain ⟨h1, h2, -, -⟩ := hw'
    obtain ⟨-, htr, -⟩ := transfer w ((res26 m : ℕ) : ℤ) (m / 2 ^ 26) 26 (by omega)
    have hret : Returns w m := by
      rw [hr]; exact returns_transfer (by omega) hw
    refine ⟨w, hret, ?_⟩
    have hA : tripsA w m = tripsA w ((res26 m : ℕ) : ℤ) := by
      unfold res26 at htr ⊢; rw [← htr, ← decomp]
    have hAle : tripsA w m ≤ w.length := trips_le_length w 2 m
    have := hdeepB (binOf (res26 m)) (binOf (res26 (land w m))) (tripsA w m)
      w.length hd (by omega) h1 h2 (by rw [hA]; exact hsc)
    unfold retVal
    exact this
  · -- non-deep: residue mod 2^51
    have hr := decomp m 51
    set r : ℕ := (m % 2 ^ 51).toNat with hrdef
    have hr26 : r % 2 ^ 26 = res26 m := by
      rw [hrdef]; unfold res26; omega
    obtain ⟨w, hw, hineq⟩ := hcN r (toNat_emod_lt m 51)
      (toNat_emod_odd hm 51 (by norm_num)) (by rw [hr26]; exact hd)
    have h1 := hw.1
    have h2 := hw.2.1
    obtain ⟨-, htr, t', ht'⟩ := transfer w (r : ℤ) (m / 2 ^ 51) 51 (by omega)
    have hret : Returns w m := by
      rw [hr]; exact returns_transfer (by omega) hw
    refine ⟨w, hret, ?_⟩
    have hA : tripsA w m = tripsA w (r : ℤ) := by rw [← htr, ← hr]
    have hL : res26 (land w m) = res26 (land w (r : ℤ)) := by
      rw [hr, ht']; exact res26_shift _ _ _ (by omega)
    have hm26 : res26 m = res26 (r : ℤ) := by rw [res26_natCast, hr26]
    unfold retVal at hineq ⊢
    rw [hA, hL, hm26]
    exact hineq

/-- Telescoping along one infinite steered return sequence from any
odd start: for EVERY number of returns `K`, the summed
`score + (51/100) S` is at most the Phi range `hi - lo`. -/
theorem steered_telescope (phi : ℕ → ℚ) (binOf : ℕ → ℕ)
    (hcov : ∀ m : ℤ, Odd m → ∃ w : List Bool, PerReturn phi binOf w m)
    {lo hi : ℚ} (hb : ∀ b, lo ≤ phi b ∧ phi b ≤ hi)
    (m0 : ℤ) (h0 : Odd m0) :
    ∃ ms : ℕ → ℤ, ∃ ws : ℕ → List Bool, ms 0 = m0 ∧
      (∀ i, PerReturn phi binOf (ws i) (ms i) ∧ ms (i + 1) = land (ws i) (ms i)) ∧
      ∀ K : ℕ, (∑ i ∈ Finset.range K, retVal (ws i) (ms i)) ≤ hi - lo := by
  classical
  let pick : ℤ → List Bool := fun m =>
    if h : Odd m then Classical.choose (hcov m h) else []
  have hpick : ∀ m, Odd m → PerReturn phi binOf (pick m) m := by
    intro m h
    simp only [pick, dite_cond_eq_true (eq_true h)]
    exact Classical.choose_spec (hcov m h)
  let ms : ℕ → ℤ := fun i => Nat.rec m0 (fun _ x => land (pick x) x) i
  have hms0 : ms 0 = m0 := rfl
  have hmsS : ∀ i, ms (i + 1) = land (pick (ms i)) (ms i) := fun i => rfl
  have hodd : ∀ i, Odd (ms i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
        rw [hmsS]
        exact (hpick _ ih).1.2.2.2
  refine ⟨ms, fun i => pick (ms i), hms0, fun i => ⟨hpick _ (hodd i), hmsS i⟩, ?_⟩
  have key : ∀ K, (∑ i ∈ Finset.range K, retVal (pick (ms i)) (ms i))
      ≤ phi (binOf (res26 (ms 0))) - phi (binOf (res26 (ms K))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ]
        have h := (hpick _ (hodd K)).2
        rw [← hmsS] at h
        linarith
  intro K
  have h1 := key K
  have h2 := (hb (binOf (res26 (ms 0)))).2
  have h3 := (hb (binOf (res26 (ms K)))).1
  linarith


/-! ## Instantiation at the landed mu = 51/100 data -/

/-- Coverage at the landed `phiBin`, `deepCodes`, `deepThreshold`:
the certificate for a residue-to-bin map `binOf` gives, for every odd
integer `m`, a pair-walk return word with
`score + (51/100) S + Phi(land) - Phi(m) ≤ 0`. -/
theorem coverage_mu510 (binOf : ℕ → ℕ)
    (hc : Cert phiBin binOf deepCodes
      CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold) :
    ∀ m : ℤ, Odd m → ∃ w : List Bool, PerReturn phiBin binOf w m :=
  coverage phiBin binOf deepCodes
    CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold
    (fun code land' A S hcode hA hS1 hS2 hsc =>
      deep_per_return_nonpos code land' A S hcode (Finset.mem_range.mpr hA)
        (Finset.mem_Icc.mpr ⟨hS1, hS2⟩) hsc) hc

/-- Uniform (return-count independent) bound along one infinite steered
pair-walk return sequence from every odd start, at mu = 51/100. -/
theorem uniform_mu510 (binOf : ℕ → ℕ)
    (hc : Cert phiBin binOf deepCodes
      CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold)
    (m0 : ℤ) (h0 : Odd m0) :
    ∃ ms : ℕ → ℤ, ∃ ws : ℕ → List Bool, ms 0 = m0 ∧
      (∀ i, PerReturn phiBin binOf (ws i) (ms i) ∧
        ms (i + 1) = land (ws i) (ms i)) ∧
      ∀ K : ℕ, (∑ i ∈ Finset.range K, retVal (ws i) (ms i)) ≤ 1049 / 40 := by
  obtain ⟨ms, ws, h0', hstep, hsum⟩ := steered_telescope phiBin binOf
    (coverage_mu510 binOf hc) (lo := -168650 / 10000) (hi := 93600 / 10000)
    phiBin_bounds m0 h0
  refine ⟨ms, ws, h0', hstep, fun K => ?_⟩
  have h := hsum K
  norm_num at h ⊢
  linarith

theorem sum_retVal (ms : ℕ → ℤ) (ws : ℕ → List Bool) (K : ℕ) :
    (∑ i ∈ Finset.range K, retVal (ws i) (ms i))
      = 25 * (∑ i ∈ Finset.range K, (tripsA (ws i) (ms i) : ℚ))
        - 549 / 100 * (∑ i ∈ Finset.range K, ((ws i).length : ℚ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold retVal
      ring

/-- Ratio form at mu = 51/100: along the steered sequence,
`25 ΣA ≤ (549/100) ΣS + 1049/40` for every number of returns `K`
(so `A/S ≤ 549/2500 + O(1/S)`, the input of the landed Gamma arithmetic). -/
theorem ratio_mu510 (binOf : ℕ → ℕ)
    (hc : Cert phiBin binOf deepCodes
      CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold)
    (m0 : ℤ) (h0 : Odd m0) :
    ∃ ms : ℕ → ℤ, ∃ ws : ℕ → List Bool, ms 0 = m0 ∧
      (∀ i, PerReturn phiBin binOf (ws i) (ms i) ∧
        ms (i + 1) = land (ws i) (ms i)) ∧
      ∀ K : ℕ, 25 * (∑ i ∈ Finset.range K, (tripsA (ws i) (ms i) : ℚ))
        ≤ 549 / 100 * (∑ i ∈ Finset.range K, ((ws i).length : ℚ)) + 1049 / 40 := by
  obtain ⟨ms, ws, h0', hstep, hsum⟩ := uniform_mu510 binOf hc m0 h0
  refine ⟨ms, ws, h0', hstep, fun K => ?_⟩
  have h := hsum K
  rw [sum_retVal] at h
  linarith

end CollatzConjecture.SplitMu510PairWalkCoverage
