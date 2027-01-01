import Mathlib
import Collatz.Community.Ledger.NDBCycleMinDegree

/-!
# The characteristic-`p` cycle law (min-degree law for one multiplier)

Generalises `NDBCycleMinDegree` (ND-B, `F₂[t]`, `r = 2`, `M = (1+t)³`) to any field `K` of
characteristic `p`, any divisor `X^r` and any single multiplier `M`.

A *branch system* is a map `T` on `K[X]` with
`X^r · T x = M^{ε x} · x + c x`, `ε x ∈ {0,1}`, `deg (c x) < r`.
Every "floor" world `x ↦ ⌊M^{ε x} x / X^r⌋` is one (`floorBranches`), whatever the odd set.

* `natDegree_step`: on a nonzero cycle every step changes the degree by exactly `d·ε − r`
  (`d = deg M`), so `balance`: `d · J = r · L`.
* `cycle_sum_identity`: `(X^{rL} − M^J) · x = Σ_{n<L} c(xₙ) · M^{J_{>n}} · X^{rn}`.
* `min_degree_core` (any field): if `D = X^{rL} − M^J ≠ 0`, some step `n` with `c(xₙ) ≠ 0` has
  `deg x_{n+1} + deg D < r L`.
* **`charP_min_degree_law`**: if `char K = p`, `M` is monic with `nextCoeff M ≠ 0` and
  `J = p^e · s`, `p ∤ s`, then some step with a nonzero added constant is followed by an element
  of degree `< p^e`. (Frobenius: `D = (X^{ds} − M^s)^{p^e}` has degree `rL − p^e`.)
* `f5o14_min_degree_law`: the instance `F₅[t]`, `r = 1`, `M = (1+t)²`, odd set `{1,4}`.
* `ndb_min_degree_law`: re-derives `NDBCycleMinDegree.min_degree_law_v2` from the general law.
-/

open Polynomial

namespace CharPCycleMinDegree

noncomputable section

/-- A branch system on `K[X]`: `X^r · T x = M^{ε x} · x + c x` with `ε x ≤ 1`, `deg (c x) < r`. -/
structure Branches (K : Type*) [Field K] where
  T : K[X] → K[X]
  ε : K[X] → ℕ
  c : K[X] → K[X]
  M : K[X]
  r : ℕ
  hr : 1 ≤ r
  hε : ∀ x, ε x ≤ 1
  hc : ∀ x, (c x).natDegree < r
  hstep : ∀ x, X ^ r * T x = M ^ ε x * x + c x
  hM : M ≠ 0

variable {K : Type*} [Field K] (B : Branches K)

namespace Branches

/-- Number of odd steps among dates `0, …, n-1`. -/
def oddCount (x : K[X]) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, B.ε (B.T^[i] x)

/-- Number of odd steps at dates `i+1, …, n-1`. -/
def oddAfter (x : K[X]) (i n : ℕ) : ℕ := ∑ m ∈ Finset.Ico (i + 1) n, B.ε (B.T^[m] x)

lemma T_zero : B.T 0 = 0 := by
  by_contra h
  have hs := B.hstep 0
  rw [mul_zero, zero_add] at hs
  have h1 : (X ^ B.r * B.T 0 : K[X]).natDegree = B.r + (B.T 0).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow]
  have h2 := B.hc 0
  rw [hs] at h1
  omega

lemma iterate_ne_zero {x : K[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    (i : ℕ) : B.T^[i] x ≠ 0 := by
  intro h0
  have hfix : ∀ k, B.T^[k] (0 : K[X]) = 0 := fun k =>
    Function.iterate_fixed B.T_zero k
  have h1 : B.T^[L * i] x = x := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hper i
  have hle : i ≤ L * i := Nat.le_mul_of_pos_left i hL
  have h2 : B.T^[L * i] x = B.T^[L * i - i] (B.T^[i] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [h0, hfix] at h2
  exact hx (h1.symm.trans h2)

/-- Exact degree change of one step between nonzero elements. -/
lemma natDegree_step {y : K[X]} (hy : y ≠ 0) (hTy : B.T y ≠ 0) :
    (B.T y).natDegree + B.r = y.natDegree + B.M.natDegree * B.ε y := by
  have hs := B.hstep y
  have hA : B.M ^ B.ε y * y ≠ 0 := mul_ne_zero (pow_ne_zero _ B.hM) hy
  have hAd : (B.M ^ B.ε y * y).natDegree = B.M.natDegree * B.ε y + y.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ B.hM) hy, natDegree_pow, mul_comm]
  have hL : (X ^ B.r * B.T y : K[X]).natDegree = B.r + (B.T y).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hTy, natDegree_X_pow]
  have hc := B.hc y
  rw [hs] at hL
  by_cases hlt : (B.c y).natDegree < (B.M ^ B.ε y * y).natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt] at hL
    omega
  · have := natDegree_add_le (B.M ^ B.ε y * y) (B.c y)
    have : max (B.M ^ B.ε y * y).natDegree (B.c y).natDegree < B.r := by
      rw [max_lt_iff]; omega
    omega

/-- Degree telescope along an orbit of nonzero elements. -/
lemma telescope {y : K[X]} (hne : ∀ i, B.T^[i] y ≠ 0) (k : ℕ) :
    (B.T^[k] y).natDegree + B.r * k = y.natDegree + B.M.natDegree * B.oddCount y k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h := B.natDegree_step (hne k) (by
      have := hne (k + 1); rwa [Function.iterate_succ_apply'] at this)
    rw [Function.iterate_succ_apply', oddCount, Finset.sum_range_succ, ← oddCount]
    rw [mul_add, mul_add, mul_one]
    omega

/-- **Balance**: on a nonzero cycle, `r · L = d · J`. -/
theorem balance {x : K[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x) :
    B.r * L = B.M.natDegree * B.oddCount x L := by
  have h := B.telescope (B.iterate_ne_zero hL hx hper) L
  rw [hper] at h
  omega

/-- The orbit sum: `X^{rn} xₙ = M^{J_n} x₀ + Σ_{i<n} c(xᵢ) M^{J_{(i,n)}} X^{ri}`. -/
theorem orbit_sum (x : K[X]) (n : ℕ) :
    X ^ (B.r * n) * B.T^[n] x = B.M ^ B.oddCount x n * x +
      ∑ i ∈ Finset.range n, B.c (B.T^[i] x) * B.M ^ B.oddAfter x i n * X ^ (B.r * i) := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    have hs := B.hstep (B.T^[n] x)
    have hsum : ∀ i ∈ Finset.range n,
        B.c (B.T^[i] x) * B.M ^ B.oddAfter x i (n + 1) * X ^ (B.r * i) =
          B.M ^ B.ε (B.T^[n] x) * (B.c (B.T^[i] x) * B.M ^ B.oddAfter x i n * X ^ (B.r * i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      unfold oddAfter
      rw [Finset.sum_Ico_succ_top (by omega), pow_add]
      ring
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, Finset.sum_congr rfl hsum,
      ← Finset.mul_sum, oddCount, Finset.sum_range_succ, ← oddCount]
    have hlast : B.oddAfter x n (n + 1) = 0 := by simp [oddAfter]
    rw [hlast, pow_zero, mul_one,
      show X ^ (B.r * (n + 1)) * B.T (B.T^[n] x) =
        X ^ (B.r * n) * (X ^ B.r * B.T (B.T^[n] x)) by ring, hs]
    have : X ^ (B.r * n) * (B.M ^ B.ε (B.T^[n] x) * B.T^[n] x + B.c (B.T^[n] x)) =
        B.M ^ B.ε (B.T^[n] x) * (X ^ (B.r * n) * B.T^[n] x) +
          B.c (B.T^[n] x) * X ^ (B.r * n) := by ring
    rw [this, ih, pow_add]
    ring

/-- **Cycle sum identity**: `(X^{rL} − M^J) · x = Σ_{n<L} c(xₙ) M^{J_{>n}} X^{rn}`. -/
theorem cycle_sum_identity {x : K[X]} {L : ℕ} (hper : B.T^[L] x = x) :
    (X ^ (B.r * L) - B.M ^ B.oddCount x L) * x =
      ∑ n ∈ Finset.range L, B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L * X ^ (B.r * n) := by
  have h := B.orbit_sum x L
  rw [hper] at h
  rw [sub_mul, h]
  ring

/-- Degree bookkeeping from date `n+1` to the end of the cycle. -/
lemma degree_after {x : K[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    {n : ℕ} (hn : n < L) :
    x.natDegree + B.r * (L - (n + 1)) =
      (B.T^[n + 1] x).natDegree + B.M.natDegree * B.oddAfter x n L := by
  have hne : ∀ i, B.T^[i] (B.T^[n + 1] x) ≠ 0 := fun i => by
    rw [← Function.iterate_add_apply]; exact B.iterate_ne_zero hL hx hper _
  have h := B.telescope hne (L - (n + 1))
  rw [← Function.iterate_add_apply, show L - (n + 1) + (n + 1) = L by omega, hper] at h
  have hodd : B.oddCount (B.T^[n + 1] x) (L - (n + 1)) = B.oddAfter x n L := by
    unfold oddAfter oddCount
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Function.iterate_add_apply, add_comm i]
  rw [hodd] at h
  exact h

/-- **Core law (any field).** If `D = X^{rL} − M^J ≠ 0`, some step `n < L` adds a nonzero constant
and is followed by an element with `deg x_{n+1} + deg D < r L`. -/
theorem min_degree_core {x : K[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : B.T^[L] x = x) (hD : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) ≠ 0) :
    ∃ n < L, B.c (B.T^[n] x) ≠ 0 ∧
      (B.T^[n + 1] x).natDegree + (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree <
        B.r * L := by
  by_contra hcon
  push Not at hcon
  have hLHS : ((X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) * x).natDegree =
      (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree + x.natDegree := natDegree_mul hD hx
  have hLHSne : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) * x ≠ 0 := mul_ne_zero hD hx
  have hmem : ∑ n ∈ Finset.range L, B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L * X ^ (B.r * n) ∈
      degreeLT K ((X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree + x.natDegree) := by
    refine Submodule.sum_mem _ fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [mem_degreeLT]
    by_cases hc : B.c (B.T^[n] x) = 0
    · rw [hc, zero_mul, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · have hdeg := hcon n hn hc
      have hafter := B.degree_after hL hx hper hn
      have hcst := B.hc (B.T^[n] x)
      have hMp : (B.M ^ B.oddAfter x n L).natDegree ≤ B.M.natDegree * B.oddAfter x n L := by
        rw [mul_comm]; exact natDegree_pow_le
      have h1 : (B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L * X ^ (B.r * n)).natDegree ≤
          (B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L).natDegree +
            (X ^ (B.r * n) : K[X]).natDegree := natDegree_mul_le
      have h2 : (B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L).natDegree ≤
          (B.c (B.T^[n] x)).natDegree + (B.M ^ B.oddAfter x n L).natDegree := natDegree_mul_le
      rw [natDegree_X_pow] at h1
      have hrl : B.r * (L - (n + 1)) + B.r * n + B.r = B.r * L := by
        rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
      have hterm : (B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L * X ^ (B.r * n)).natDegree <
          (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree + x.natDegree := by
        generalize (B.c (B.T^[n] x) * B.M ^ B.oddAfter x n L * X ^ (B.r * n)).natDegree = A at h1 ⊢
        generalize B.M.natDegree * B.oddAfter x n L = P at hMp hafter
        generalize B.r * (L - (n + 1)) = R1 at hafter hrl
        generalize B.r * n = R2 at h1 hrl
        generalize B.r * L = R3 at hrl hdeg
        omega
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hterm)
  rw [← B.cycle_sum_identity hper, mem_degreeLT, degree_eq_natDegree hLHSne, hLHS] at hmem
  exact lt_irrefl _ (by exact_mod_cast hmem)

/-- Degree of `X^{m} − M^s` for monic `M` with `nextCoeff M ≠ 0`, `m = s · deg M`, `s ≠ 0` in `K`. -/
lemma natDegree_X_pow_sub_pow {M : K[X]} (hmon : M.Monic) (hnext : M.nextCoeff ≠ 0) {s : ℕ}
    (hs : (s : K) ≠ 0) :
    0 < M.natDegree * s ∧ (X ^ (M.natDegree * s) - M ^ s : K[X]) ≠ 0 ∧
      (X ^ (M.natDegree * s) - M ^ s : K[X]).natDegree = M.natDegree * s - 1 := by
  have hd : 0 < M.natDegree := by
    by_contra h0
    apply hnext
    rw [nextCoeff, ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (by simp)
  have hds : 0 < M.natDegree * s := Nat.mul_pos hd (Nat.pos_of_ne_zero hs0)
  have hMs : (M ^ s).natDegree = M.natDegree * s := by rw [hmon.natDegree_pow, mul_comm]
  have hnextMs : (M ^ s).nextCoeff ≠ 0 := by
    rw [hmon.nextCoeff_pow, nsmul_eq_mul]; exact mul_ne_zero hs hnext
  have hcoeff : (X ^ (M.natDegree * s) - M ^ s : K[X]).coeff (M.natDegree * s - 1) ≠ 0 := by
    rw [coeff_sub, coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_sub, neg_ne_zero, ← hMs,
      ← nextCoeff_of_natDegree_pos (by omega)]
    exact hnextMs
  have hne : (X ^ (M.natDegree * s) - M ^ s : K[X]) ≠ 0 := fun h => by
    rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  refine ⟨hds, hne, le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff)⟩
  have hlt : (X ^ (M.natDegree * s) - M ^ s : K[X]).degree < (M.natDegree * s : ℕ) := by
    have hdeq : (X ^ (M.natDegree * s) : K[X]).degree = (M ^ s).degree := by
      rw [degree_X_pow, degree_eq_natDegree (pow_ne_zero _ hmon.ne_zero), hMs]
    have h := degree_sub_lt_left hdeq (pow_ne_zero _ X_ne_zero)
      (by rw [leadingCoeff_X_pow, (hmon.pow s).leadingCoeff])
    rwa [degree_X_pow] at h
  have := (natDegree_lt_iff_degree_lt hne).2 hlt
  omega

end Branches

open Branches

/-- **The characteristic-`p` cycle law.** `char K = p`, `M` monic with `nextCoeff M ≠ 0` (the
coefficient of `t^{d−1}` is nonzero). If `x ≠ 0` lies on a cycle of length `L ≥ 1` with
`J = p^e · s` odd steps and `p ∤ s`, then some step with a nonzero added constant is followed by
an element of degree `< p^e`. -/
theorem charP_min_degree_law {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hmon : B.M.Monic) (hnext : B.M.nextCoeff ≠ 0) {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L)
    (hx : x ≠ 0) (hper : B.T^[L] x = x) (hJ : B.oddCount x L = p ^ e * s) (hs : ¬ p ∣ s) :
    ∃ n < L, B.c (B.T^[n] x) ≠ 0 ∧ (B.T^[n + 1] x).natDegree < p ^ e := by
  have hsK : (s : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]; exact hs
  obtain ⟨hds, hEne, hEdeg⟩ := natDegree_X_pow_sub_pow hmon hnext hsK
  have hbal := B.balance hL hx hper
  rw [hJ] at hbal
  have hbal' : B.r * L = B.M.natDegree * s * p ^ e := by rw [hbal]; ring
  have hDeq : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) =
      (X ^ (B.M.natDegree * s) - B.M ^ s) ^ p ^ e := by
    rw [sub_pow_char_pow, hJ, hbal', ← pow_mul, ← pow_mul, mul_comm (p ^ e) s]
  have hDne : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) ≠ 0 := by
    rw [hDeq]; exact pow_ne_zero _ hEne
  have hDdeg : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree =
      p ^ e * (B.M.natDegree * s - 1) := by
    rw [hDeq, natDegree_pow, hEdeg]
  obtain ⟨n, hn, hc, hdeg⟩ := B.min_degree_core hL hx hper hDne
  refine ⟨n, hn, hc, ?_⟩
  rw [hDdeg, hbal'] at hdeg
  have h2 : B.M.natDegree * s * p ^ e = p ^ e * (B.M.natDegree * s - 1) + p ^ e := by
    rw [mul_comm, ← Nat.mul_succ]; congr 1; omega
  rw [h2] at hdeg
  omega

/-- The cycle has an element of degree `< p^e`. -/
theorem charP_exists_small_element {p : ℕ} [Fact p.Prime] [CharP K p]
    (hmon : B.M.Monic) (hnext : B.M.nextCoeff ≠ 0) {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L)
    (hx : x ≠ 0) (hper : B.T^[L] x = x) (hJ : B.oddCount x L = p ^ e * s) (hs : ¬ p ∣ s) :
    ∃ n < L, (B.T^[n] x).natDegree < p ^ e := by
  obtain ⟨n, hn, -, hdeg⟩ := charP_min_degree_law B hmon hnext hL hx hper hJ hs
  by_cases h : n + 1 = L
  · exact ⟨0, by omega, by rw [Function.iterate_zero_apply]; rw [h, hper] at hdeg; exact hdeg⟩
  · exact ⟨n + 1, by omega, hdeg⟩

/-! ## Floor worlds `x ↦ ⌊M^{ε x} x / X^r⌋` (the `zoo.py` poly worlds) -/

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The floor world with multiplier `M`, divisor `X^r` and odd indicator `ε` (any `ε ≤ 1`). -/
def floorBranches (M : K[X]) (hM : M ≠ 0) (r : ℕ) (hr : 1 ≤ r) (ε : K[X] → ℕ)
    (hε : ∀ x, ε x ≤ 1) : Branches K where
  T x := (M ^ ε x * x) /ₘ X ^ r
  ε := ε
  c x := -((M ^ ε x * x) %ₘ X ^ r)
  M := M
  r := r
  hr := hr
  hε := hε
  hc x := by
    rw [natDegree_neg]
    have hX1 : (X ^ r : K[X]) ≠ 1 := fun h => by
      have := congrArg natDegree h
      rw [natDegree_X_pow, natDegree_one] at this; omega
    have := natDegree_modByMonic_lt (M ^ ε x * x) (monic_X_pow r) hX1
    rwa [natDegree_X_pow] at this
  hstep x := by
    have h := modByMonic_add_div (M ^ ε x * x) (X ^ r)
    linear_combination h
  hM := hM

/-- The `F₅[t]` world `f5:o14`: `r = 1`, `M = (1+t)²`, multiply iff `x(0) ∈ {1, 4}`. Both odd classes
share the multiplier `M`; only the added constants differ. -/
def f5o14 : Branches (ZMod 5) :=
  floorBranches ((X + C 1) ^ 2) (pow_ne_zero _ (X_add_C_ne_zero 1)) 1 le_rfl
    (fun x => if x.coeff 0 = 1 ∨ x.coeff 0 = 4 then 1 else 0)
    (fun x => by split_ifs <;> omega)

/-- **`f5:o14` cycle law**: a nonzero cycle with `J = 5^e s`, `5 ∤ s`, has an element following a
nonzero added constant with degree `< 5^e` (so `≤ 5^e − 1`). -/
theorem f5o14_min_degree_law {x : (ZMod 5)[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : f5o14.T^[L] x = x) (hJ : f5o14.oddCount x L = 5 ^ e * s) (hs : ¬ 5 ∣ s) :
    ∃ n < L, f5o14.c (f5o14.T^[n] x) ≠ 0 ∧ (f5o14.T^[n + 1] x).natDegree < 5 ^ e := by
  refine charP_min_degree_law f5o14 ((monic_X_add_C 1).pow 2) ?_ hL hx hper hJ hs
  show ((X + C 1) ^ 2 : (ZMod 5)[X]).nextCoeff ≠ 0
  rw [(monic_X_add_C 1).nextCoeff_pow, nextCoeff_X_add_C]
  exact (by decide : (2 • (1 : ZMod 5)) ≠ 0)

/-! ## ND-B as an instance (re-deriving `NDBCycleMinDegree.min_degree_law_v2`) -/

/-- ND-B (`F₂[t]`, `r = 2`, `M = (1+t)³`) as a branch system. -/
def ndb : Branches (ZMod 2) where
  T := NDBCycleBalance.step
  ε := NDBCycleMinDegree.eps
  c := NDBCycleMinDegree.cst
  M := NDBCycleBalance.M
  r := 2
  hr := by norm_num
  hε x := by unfold NDBCycleMinDegree.eps; split_ifs <;> omega
  hc x := by have := NDBCycleMinDegree.natDegree_cst_le x; omega
  hstep := NDBCycleMinDegree.step_spec
  hM := by
    unfold NDBCycleBalance.M
    exact pow_ne_zero _ (by
      rw [add_comm, ← C_1]; exact X_add_C_ne_zero 1)

lemma three_smul_one_ne_zero : (3 • (1 : ZMod 2)) ≠ 0 := by decide

theorem ndb_min_degree_law {x : (ZMod 2)[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : NDBCycleBalance.step^[L] x = x) (hJ : ndb.oddCount x L = 2 ^ e * s) (hs : Odd s) :
    ∃ n < L, NDBCycleMinDegree.cst (NDBCycleBalance.step^[n] x) ≠ 0 ∧
      (NDBCycleBalance.step^[n + 1] x).natDegree < 2 ^ e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmon : (ndb.M).Monic := by
    show (NDBCycleBalance.M).Monic
    unfold NDBCycleBalance.M
    rw [add_comm, ← C_1]; exact (monic_X_add_C 1).pow 3
  have hnext : (ndb.M).nextCoeff ≠ 0 := by
    show (NDBCycleBalance.M).nextCoeff ≠ 0
    unfold NDBCycleBalance.M
    rw [add_comm, ← C_1, (monic_X_add_C 1).nextCoeff_pow, nextCoeff_X_add_C]
    exact three_smul_one_ne_zero
  exact charP_min_degree_law ndb hmon hnext hL hx hper hJ
    (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hs)

end

end CharPCycleMinDegree
