import Mathlib.Tactic
import Collatz.Community.Ledger.CaseBAssignedGen
import Collatz.Community.Ledger.QuadraticKraft
import Collatz.Community.Ledger.CaseBSlope
import Collatz.Community.Ledger.CaseBPhiSplit
import Collatz.Community.Ledger.SignedTreeSqrt
import Collatz.Community.Ledger.WidthSixDonorClock

/-!
# Tiny-ancestor cardinal bound

Part `lean-d5c783065bd9`. Assembly of `CaseBSlope.slope_run`,
`CaseBAssignedGen` (assignment, prefix-freeness, fibre bound) and
`QuadraticKraft` (phi sum and slope corollary) into

`card * (3 * 196609^2) ≤ 64 * 3^M`

for block indices `i < 3^M` admitting a tiny ancestor of
`shortcutStep^[3+j] (9 * blockB M r i - 1)`, plus the `H ∈ {0,3}`
wrapper. The phi sum over assigned words is bounded by splitting at
the `(j+1)`-st true and applying the signed-tree endpoint bound
`∑ phi ≤ 17/9 * (3/4)^(j+1)` to the split prefixes (stronger than
the `G ≤ 29/8` needed for the constant); `∑ phi ≤ 1` alone would
lose a factor `(4/3)^j`.
-/

set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

namespace CollatzConjecture.SignedTreeG

attribute [local instance] Classical.propDecidable

open Finset
open CollatzConjecture.WidthSixDonorClock
  (vals invStep ValidUpTo oddCount mag mag_cast vals_neg)
open CollatzConjecture.QuadraticKraft (phi phi_eq phi_cons)
open CollatzConjecture.SignedTreeSqrt
  (sqrt_bound mag_succ_false mag_succ_true mag_zero one_lt_mag)

/-- The Bool sequence of a word, padded with `false`. -/
def seqW (w : List Bool) : ℕ → Bool := fun k => w.getD k false

/-- Endpoint magnitude of the inverse path of `w` from `-1`. -/
def endpt (w : List Bool) : ℕ := mag (seqW w) (-1) w.length

/-- Per-endpoint weight: `1` at endpoint `1`, `(8/9)/N^2` otherwise. -/
def gEnd (N : ℕ) : ℚ := if N = 1 then 1 else (8 / 9) / (N : ℚ) ^ 2

/-! ## Sequence agreement lemmas -/

theorem seqW_cons_zero (c : Bool) (u : List Bool) : seqW (c :: u) 0 = c := by
  simp [seqW]

theorem seqW_cons_succ (c : Bool) (u : List Bool) (k : ℕ) :
    seqW (c :: u) (k + 1) = seqW u k := by
  simp [seqW]

theorem seqW_append_left : ∀ {u v : List Bool} {i : ℕ}, i < u.length →
    seqW (u ++ v) i = seqW u i := by
  intro u
  induction u with
  | nil => intro v i hi; simp at hi
  | cons a u ih =>
    intro v i hi
    cases i with
    | zero => simp [seqW_cons_zero]
    | succ i =>
      rw [List.cons_append, seqW_cons_succ, seqW_cons_succ]
      exact ih (by simpa using hi)

theorem seqW_append_singleton_at (u : List Bool) (c : Bool) :
    seqW (u ++ [c]) u.length = c := by
  induction u with
  | nil => simp [seqW_cons_zero]
  | cons a u ih =>
    rw [List.length_cons, List.cons_append, seqW_cons_succ]
    exact ih

/-- `vals` depends only on the first `k` letters. -/
theorem vals_congr {s s' : ℕ → Bool} {z : ℤ} :
    ∀ k : ℕ, (∀ i < k, s i = s' i) → vals s z k = vals s' z k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show invStep (s k) (vals s z k) = invStep (s' k) (vals s' z k)
    rw [h k (by omega), ih (fun i hi => h i (by omega))]

theorem mag_congr {s s' : ℕ → Bool} {z : ℤ} {k : ℕ}
    (h : ∀ i < k, s i = s' i) : mag s z k = mag s' z k := by
  unfold mag
  rw [vals_congr k h]

theorem valid_congr {s s' : ℕ → Bool} {z : ℤ} {n : ℕ}
    (h : ∀ i < n, s i = s' i) (hv : ValidUpTo s z n) : ValidUpTo s' z n := by
  intro k hk hs
  have h1 := hv k hk (by rw [h k hk]; exact hs)
  rwa [vals_congr k (fun i hi => h i (by omega))] at h1

theorem valid_mono {s : ℕ → Bool} {z : ℤ} {m n : ℕ}
    (hv : ValidUpTo s z m) (h : n ≤ m) : ValidUpTo s z n :=
  fun k hk => hv k (by omega)

/-- Validity of an append restricts to validity of the left factor. -/
theorem valid_append_left {u v : List Bool}
    (hv : ValidUpTo (seqW (u ++ v)) (-1) (u ++ v).length) :
    ValidUpTo (seqW u) (-1) u.length :=
  valid_congr (fun i hi => seqW_append_left hi)
    (valid_mono hv (by rw [List.length_append]; omega))

/-- Shifting past the head letter. -/
theorem vals_cons_succ (c : Bool) (u : List Bool) (z : ℤ) :
    ∀ k : ℕ, vals (seqW (c :: u)) z (k + 1) = vals (seqW u) (invStep c z) k := by
  intro k
  induction k with
  | zero =>
    show invStep (seqW (c :: u) 0) z = invStep c z
    rw [seqW_cons_zero]
  | succ k ih =>
    show invStep (seqW (c :: u) (k + 1)) (vals (seqW (c :: u)) z (k + 1))
        = invStep (seqW u k) (vals (seqW u) (invStep c z) k)
    rw [seqW_cons_succ, ih]

theorem invStep_true_neg_one : invStep true (-1 : ℤ) = -1 := by decide

/-- A leading `true` fixes `-1`, so it does not change the endpoint. -/
theorem endpt_cons_true (u : List Bool) : endpt (true :: u) = endpt u := by
  show mag (seqW (true :: u)) (-1) (true :: u).length
      = mag (seqW u) (-1) u.length
  rw [List.length_cons]
  unfold mag
  rw [vals_cons_succ, invStep_true_neg_one]

theorem valid_cons_true_tail {u : List Bool}
    (hv : ValidUpTo (seqW (true :: u)) (-1) (true :: u).length) :
    ValidUpTo (seqW u) (-1) u.length := by
  intro k hk hs
  have h := hv (k + 1) (by rw [List.length_cons]; omega)
    (by rw [seqW_cons_succ]; exact hs)
  rwa [vals_cons_succ, invStep_true_neg_one] at h

/-! ## Endpoint basics -/

theorem endpt_nil : endpt [] = 1 := mag_zero _

theorem endpt_pos (w : List Bool) : 1 ≤ endpt w := by
  have hc := mag_cast (s := seqW w) (z0 := (-1 : ℤ)) (by norm_num) w.length
  have hn := vals_neg (s := seqW w) (z0 := (-1 : ℤ)) (by norm_num) w.length
  show 1 ≤ mag (seqW w) (-1) w.length
  omega

theorem mag_append_at (u : List Bool) (c : Bool) :
    mag (seqW (u ++ [c])) (-1) u.length = endpt u :=
  mag_congr (fun i hi => seqW_append_left hi)

/-- Appending `false` doubles the endpoint. -/
theorem endpt_append_false (u : List Bool) :
    endpt (u ++ [false]) = 2 * endpt u := by
  have hlen : (u ++ [false]).length = u.length + 1 := by simp
  show mag (seqW (u ++ [false])) (-1) (u ++ [false]).length = 2 * endpt u
  rw [hlen, mag_succ_false (seqW_append_singleton_at u false), mag_append_at]

/-- Appending `true` (validly) sends `Y` to the endpoint `N` with `3N = 2Y + 1`. -/
theorem endpt_append_true {u : List Bool}
    (hv : ValidUpTo (seqW (u ++ [true])) (-1) (u ++ [true]).length) :
    3 * endpt (u ++ [true]) = 2 * endpt u + 1 := by
  have h := (mag_succ_true hv (k := u.length) (by simp)
    (seqW_append_singleton_at u true)).2
  have hlen : (u ++ [true]).length = u.length + 1 := by simp
  rw [← hlen, mag_append_at] at h
  exact h

theorem count_append_singleton (u : List Bool) (c : Bool) :
    (u ++ [c]).count true = u.count true + (if c = true then 1 else 0) := by
  rw [List.count_append]
  cases c <;> simp

theorem exists_append_singleton' {w : List Bool} (hw : w ≠ []) :
    ∃ u c, w = u ++ [c] := by
  revert hw
  induction w with
  | nil => intro hw; exact absurd rfl hw
  | cons a t ih =>
    intro _hw
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      obtain ⟨u, c, hu⟩ := ih (by simp)
      exact ⟨a :: u, c, by simp [hu]⟩

/-- A word with no `true` letters doubles at every step. -/
theorem vals_count_zero : ∀ (w : List Bool) (z : ℤ), w.count true = 0 →
    vals (seqW w) z w.length = (2 : ℤ) ^ w.length * z := by
  intro w
  induction w with
  | nil => intro z _; simp only [List.length_nil, pow_zero, one_mul]; rfl
  | cons c u ih =>
    intro z hcount
    cases c with
    | true => simp at hcount
    | false =>
      have hu : u.count true = 0 := by simpa using hcount
      rw [List.length_cons, vals_cons_succ, ih _ hu]
      show (2 : ℤ) ^ u.length * invStep false z = (2 : ℤ) ^ (u.length + 1) * z
      have hstep : invStep false z = 2 * z := rfl
      rw [hstep, pow_succ]
      ring

theorem endpt_count_zero {w : List Bool} (h : w.count true = 0) :
    endpt w = 2 ^ w.length := by
  show mag (seqW w) (-1) w.length = 2 ^ w.length
  unfold mag
  rw [vals_count_zero w (-1) h]
  have h2 : ((2 : ℤ) ^ w.length) = ((2 ^ w.length : ℕ) : ℤ) := by push_cast; ring
  rw [h2, mul_neg, mul_one, neg_neg, Int.toNat_natCast]

theorem eq_nil_of_count_zero_endpt_one {w : List Bool}
    (hcount : w.count true = 0) (hend : endpt w = 1) : w = [] := by
  by_contra hw
  have hlen : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hw
    | cons a t => simp
  have h2 : 2 ≤ 2 ^ w.length := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) hlen
  rw [endpt_count_zero hcount] at hend
  omega

/-! ## `oddCount` of a word sequence -/

theorem oddCount_eq_sum (s : ℕ → Bool) (n : ℕ) :
    oddCount s n = ∑ k ∈ range n, (if s k = true then 1 else 0) := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [CollatzConjecture.WidthSixDonorClock.oddCount_succ, ih, Finset.sum_range_succ]

theorem oddCount_seqW (w : List Bool) :
    oddCount (seqW w) w.length = w.count true := by
  induction w with
  | nil => simp [oddCount]
  | cons c u ih =>
    rw [List.length_cons, oddCount_eq_sum, Finset.sum_range_succ', seqW_cons_zero]
    have hsum : (∑ k ∈ range u.length,
          (if seqW (c :: u) (k + 1) = true then 1 else 0))
        = oddCount (seqW u) u.length := by
      rw [oddCount_eq_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [seqW_cons_succ])
    rw [hsum, ih]
    cases c <;> simp <;> omega

/-! ## Injectivity of the endpoint at fixed `true`-count -/

/-- Valid words from `-1` with equal `true`-count and equal endpoint are equal:
the last letter is read off from the parity of the endpoint, the predecessor
magnitude is then forced, and one inducts on the total length. -/
theorem eq_of_valid_count_endpt :
    ∀ (m : ℕ) (w w' : List Bool), w.length + w'.length = m →
      ValidUpTo (seqW w) (-1) w.length →
      ValidUpTo (seqW w') (-1) w'.length →
      w.count true = w'.count true →
      endpt w = endpt w' →
      w = w' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w w' hm hv hv' hcount hend
    by_cases hw0 : w = []
    · subst hw0
      have hw' : w' = [] := by
        apply eq_nil_of_count_zero_endpt_one
        · simpa using hcount.symm
        · rw [endpt_nil] at hend; exact hend.symm
      rw [hw']
    by_cases hw0' : w' = []
    · subst hw0'
      have hw : w = [] := by
        apply eq_nil_of_count_zero_endpt_one
        · simpa using hcount
        · rw [endpt_nil] at hend; exact hend
      rw [hw]
    obtain ⟨u, c, rfl⟩ := exists_append_singleton' hw0
    obtain ⟨u', c', rfl⟩ := exists_append_singleton' hw0'
    have hm' : u.length + u'.length + 2 = m := by
      simp only [List.length_append, List.length_singleton] at hm
      omega
    have hvu : ValidUpTo (seqW u) (-1) u.length := valid_append_left hv
    have hvu' : ValidUpTo (seqW u') (-1) u'.length := valid_append_left hv'
    have hcount' := hcount
    rw [count_append_singleton, count_append_singleton] at hcount'
    cases c <;> cases c'
    · -- last letters `false`, `false`: endpoints double the predecessors
      rw [endpt_append_false, endpt_append_false] at hend
      have hcu : u.count true = u'.count true := by simpa using hcount'
      have huu : u = u' := ih (u.length + u'.length) (by omega) u u' rfl hvu hvu' hcu (by omega)
      rw [huu]
    · -- `false` vs `true`: even endpoint vs odd endpoint
      rw [endpt_append_false] at hend
      have htrue := endpt_append_true hv'
      omega
    · -- `true` vs `false`: odd endpoint vs even endpoint
      rw [endpt_append_false] at hend
      have htrue := endpt_append_true hv
      omega
    · -- last letters `true`, `true`: `3N = 2Y + 1` forces the predecessors
      have h1 := endpt_append_true hv
      have h2 := endpt_append_true hv'
      have hcu : u.count true = u'.count true := by
        simp at hcount'
        omega
      have huu : u = u' := ih (u.length + u'.length) (by omega) u u' rfl hvu hvu' hcu (by omega)
      rw [huu]

/-! ## Per-word bound -/

/-- `(b+1) (4/9)^b ≤ 8/9` for `b ≥ 1` (equality at `b = 1`, then decreasing). -/
theorem coeff_le (b : ℕ) (hb : 1 ≤ b) : ((b : ℚ) + 1) * (4 / 9) ^ b ≤ 8 / 9 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hpow : (0 : ℚ) ≤ (4 / 9) ^ b := by positivity
    have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
    have step : (((b + 1 : ℕ) : ℚ) + 1) * (4 / 9) ^ (b + 1)
        ≤ (2 / 3) * (((b : ℚ) + 1) * (4 / 9) ^ b) := by
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg hpow (show (0 : ℚ) ≤ (b : ℚ) - 1 by linarith)]
    calc (((b + 1 : ℕ) : ℚ) + 1) * (4 / 9) ^ (b + 1)
        ≤ (2 / 3) * (((b : ℚ) + 1) * (4 / 9) ^ b) := step
      _ ≤ (2 / 3) * (8 / 9) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 8 / 9 := by norm_num

/-- Per-word bound: a valid word ending in `true`, with `b` letters `true` and
endpoint `N`, has `phi w ≤ (3/4)^b * gEnd N`. Induction strips leading `true`s
(which fix `-1`); the head-`false` case is `sqrt_bound`. -/
theorem phi_le_of_valid_end :
    ∀ (w : List Bool) (b : ℕ), w.count true = b →
      (∃ u, w = u ++ [true]) →
      ValidUpTo (seqW w) (-1) w.length →
      phi w ≤ (3 / 4 : ℚ) ^ b * gEnd (endpt w) := by
  intro w
  induction w with
  | nil =>
    intro b _ hlast _
    obtain ⟨u, hu⟩ := hlast
    have h := congrArg List.length hu
    simp at h
  | cons c u ih =>
    intro b hcount hlast hvalid
    cases c with
    | true =>
      by_cases hu : u = []
      · subst hu
        have hb : b = 1 := by simpa using hcount.symm
        subst hb
        have hphi : phi [true] = 3 / 4 := by simp [phi_eq]
        have hend : endpt [true] = 1 := by
          show endpt (true :: []) = 1
          rw [endpt_cons_true, endpt_nil]
        rw [hphi, hend]
        simp [gEnd]
      · have hlast_u : ∃ u', u = u' ++ [true] := by
          obtain ⟨x, hx⟩ := hlast
          cases x with
          | nil =>
            have hxu : u = [] := by simpa using hx
            exact absurd hxu hu
          | cons a x' =>
            refine ⟨x', ?_⟩
            simp only [List.cons_append, List.cons.injEq] at hx
            exact hx.2
        have hcu : u.count true + 1 = b := by simpa using hcount
        have hih := ih (u.count true) rfl hlast_u (valid_cons_true_tail hvalid)
        have hphi : phi (true :: u) = (3 / 4) * phi u := phi_cons true u
        calc phi (true :: u) = (3 / 4) * phi u := hphi
          _ ≤ (3 / 4) * ((3 / 4 : ℚ) ^ (u.count true) * gEnd (endpt u)) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = (3 / 4 : ℚ) ^ b * gEnd (endpt (true :: u)) := by
              rw [endpt_cons_true, ← hcu, pow_succ]
              ring
    | false =>
      -- Head `false`: apply `sqrt_bound` directly to `false :: u`.
      have hb1 : 1 ≤ b := by
        obtain ⟨x, hx⟩ := hlast
        have h1 : 1 ≤ (false :: u).count true := by
          rw [hx, count_append_singleton]
          simp
        omega
      have hN2 : 2 ≤ endpt (false :: u) :=
        one_lt_mag (by simp) (seqW_cons_zero false u) hvalid
      have hsqrt := sqrt_bound (s := seqW (false :: u))
        (n := (false :: u).length) (seqW_cons_zero false u) hvalid
      rw [oddCount_seqW, hcount] at hsqrt
      have hsqrt' : (3 ^ b * endpt (false :: u)) ^ 2
          ≤ 4 ^ (false :: u).length * (b + 1) := hsqrt
      have hsqrtQ : ((3 : ℚ) ^ b * (endpt (false :: u) : ℚ)) ^ 2
          ≤ (4 : ℚ) ^ (false :: u).length * ((b : ℚ) + 1) := by
        exact_mod_cast hsqrt'
      have hNposQ : (0 : ℚ) < (endpt (false :: u) : ℚ) := by
        exact_mod_cast (by omega : 0 < endpt (false :: u))
      have hNne : (endpt (false :: u) : ℚ) ≠ 0 := ne_of_gt hNposQ
      have hphi_le : phi (false :: u)
          ≤ ((b : ℚ) + 1) / ((3 : ℚ) ^ b * (endpt (false :: u) : ℚ) ^ 2) := by
        rw [phi_eq, hcount, div_le_iff₀ (by positivity : (0 : ℚ)
              < (4 : ℚ) ^ (false :: u).length),
          div_mul_eq_mul_div,
          le_div_iff₀ (mul_pos (by positivity) (pow_pos hNposQ 2))]
        nlinarith [hsqrtQ]
      calc phi (false :: u)
          ≤ ((b : ℚ) + 1) / ((3 : ℚ) ^ b * (endpt (false :: u) : ℚ) ^ 2) :=
            hphi_le
        _ = (3 / 4 : ℚ) ^ b
              * (((b : ℚ) + 1) * (4 / 9) ^ b / (endpt (false :: u) : ℚ) ^ 2) := by
            have h9 : (9 : ℚ) ^ b = ((3 : ℚ) ^ b) ^ 2 := by
              rw [show (9 : ℚ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
                mul_comm 2 b]
            have h3 : ((3 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
            have h4 : ((4 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
            have h32 : (((3 : ℚ) ^ b) ^ 2) ≠ 0 := pow_ne_zero _ h3
            have hN2ne : ((endpt (false :: u) : ℚ) ^ 2) ≠ 0 :=
              pow_ne_zero _ hNne
            rw [div_pow, div_pow, h9]
            field_simp [h3, h4, h32, hN2ne] <;> ring
        _ ≤ (3 / 4 : ℚ) ^ b * ((8 / 9) / (endpt (false :: u) : ℚ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ (pow_pos hNposQ 2),
              div_mul_cancel₀ _ (ne_of_gt (pow_pos hNposQ 2))]
            exact coeff_le b hb1
        _ = (3 / 4 : ℚ) ^ b * gEnd (endpt (false :: u)) := by
            unfold gEnd
            rw [if_neg (by omega : endpt (false :: u) ≠ 1)]

/-! ## Reciprocal-square sum -/

/-- `∑_{n ∈ F} 1/n^2 ≤ 1` for any finite `F ⊆ [2, ∞)`, by telescoping
`1/n^2 ≤ 2 (1/n - 1/(n+1))` over `Ico 2 B ⊇ F`. -/
theorem sum_inv_sq_le (F : Finset ℕ) (hF : ∀ n ∈ F, 2 ≤ n) :
    ∑ n ∈ F, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 := by
  set B := (∑ n ∈ F, n) + 2 with hBdef
  have hB2 : 2 ≤ B := by rw [hBdef]; omega
  have hsub : F ⊆ Finset.Ico 2 B := by
    intro n hn
    rw [Finset.mem_Ico]
    refine ⟨hF n hn, ?_⟩
    have hle : n ≤ ∑ i ∈ F, i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) hn
    rw [hBdef]
    omega
  have hterm : ∀ n ∈ Finset.Ico 2 B,
      (1 : ℚ) / (n : ℚ) ^ 2 ≤ 2 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 1)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn.1
    have hnpos : (0 : ℚ) < n := by linarith
    have hnne : (n : ℚ) ≠ 0 := ne_of_gt hnpos
    have hn1ne : (n : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
    rw [div_le_iff₀ (pow_pos hnpos 2)]
    have heq : (2 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 1))) * (n : ℚ) ^ 2
        = 2 * (n : ℚ) / ((n : ℚ) + 1) := by
      field_simp [hnne, hn1ne]
      ring
    rw [heq, le_div_iff₀ (by linarith : (0 : ℚ) < (n : ℚ) + 1)]
    nlinarith [hnq]
  have htele_gen : ∀ B : ℕ, 2 ≤ B →
      ∑ n ∈ Finset.Ico 2 B, 2 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 1))
        = 1 - 2 / (B : ℚ) := by
    intro B hB2
    induction B, hB2 using Nat.le_induction with
    | base => norm_num
    | succ B hB ih =>
      rw [Finset.sum_Ico_succ_top hB, ih]
      have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
      have hBne : (B : ℚ) ≠ 0 := by positivity
      have hB1ne : (B : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hBne, hB1ne]
      push_cast
      ring
  have htele := htele_gen B hB2
  calc ∑ n ∈ F, (1 : ℚ) / (n : ℚ) ^ 2
      ≤ ∑ n ∈ Finset.Ico 2 B, (1 : ℚ) / (n : ℚ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Ico 2 B, 2 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = 1 - 2 / (B : ℚ) := htele
    _ ≤ 1 := by
        have hnn : (0 : ℚ) ≤ 2 / (B : ℚ) := by positivity
        linarith

/-! ## Main bound -/

/-- **Signed-tree `G` bound.** A finite family of valid words from `-1`, each
with exactly `b` letters `true` and each ending in `true`, has total
`phi`-weight at most `(17/9) (3/4)^b`. -/
theorem sum_phi_valid_le (W : Finset (List Bool)) (b : ℕ)
    (hcount : ∀ w ∈ W, w.count true = b)
    (hlast : ∀ w ∈ W, ∃ u, w = u ++ [true])
    (hvalid : ∀ w ∈ W, ValidUpTo (fun k => w.getD k false) (-1) w.length) :
    ∑ w ∈ W, phi w ≤ 17 / 9 * (3 / 4 : ℚ) ^ b := by
  have hinj : ∀ x ∈ W, ∀ y ∈ W, endpt x = endpt y → x = y := by
    intro w hw w' hw' hend
    exact eq_of_valid_count_endpt _ w w' rfl (hvalid w hw) (hvalid w' hw')
      (by rw [hcount w hw, hcount w' hw']) hend
  have hsum1 : ∑ w ∈ W, phi w
      ≤ (3 / 4 : ℚ) ^ b * ∑ N ∈ W.image endpt, gEnd N := by
    calc ∑ w ∈ W, phi w
        ≤ ∑ w ∈ W, (3 / 4 : ℚ) ^ b * gEnd (endpt w) :=
          Finset.sum_le_sum (fun w hw =>
            phi_le_of_valid_end w b (hcount w hw) (hlast w hw) (hvalid w hw))
      _ = (3 / 4 : ℚ) ^ b * ∑ w ∈ W, gEnd (endpt w) := by
          rw [Finset.mul_sum]
      _ = (3 / 4 : ℚ) ^ b * ∑ N ∈ W.image endpt, gEnd N := by
          rw [Finset.sum_image hinj]
  have hEbound : ∑ N ∈ W.image endpt, gEnd N ≤ 17 / 9 := by
    have hterm : ∀ N ∈ W.image endpt, gEnd N
        ≤ (if N = 1 then (1 : ℚ) else 0)
          + (8 / 9) * (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2) := by
      intro N _
      by_cases hN : N = 1
      · simp [gEnd, hN]
      · simp only [gEnd, if_neg hN, zero_add]
        exact le_of_eq (div_eq_mul_one_div _ _)
    have hfirst : ∑ N ∈ W.image endpt, (if N = 1 then (1 : ℚ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp
    have hsecond : ∑ N ∈ W.image endpt,
        (8 / 9) * (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2) ≤ 8 / 9 := by
      have hfilter_eq : (∑ N ∈ W.image endpt,
            (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2))
          = ∑ N ∈ (W.image endpt).filter (fun N => N ≠ 1), 1 / (N : ℚ) ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun N _ => by
          by_cases hN : N = 1 <;> simp [hN])
      have hge2 : ∀ N ∈ (W.image endpt).filter (fun N => N ≠ 1), 2 ≤ N := by
        intro N hN
        rw [Finset.mem_filter] at hN
        obtain ⟨hNimg, hNne⟩ := hN
        have hNne' : N ≠ 1 := hNne
        obtain ⟨w, _hw, hwN⟩ := Finset.mem_image.mp hNimg
        have hpos := endpt_pos w
        omega
      calc ∑ N ∈ W.image endpt,
            (8 / 9) * (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2)
          = (8 / 9) * ∑ N ∈ W.image endpt,
              (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2) := by
            rw [Finset.mul_sum]
        _ = (8 / 9) * ∑ N ∈ (W.image endpt).filter (fun N => N ≠ 1),
              1 / (N : ℚ) ^ 2 := by rw [hfilter_eq]
        _ ≤ (8 / 9) * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le _ hge2) (by norm_num)
        _ = 8 / 9 := by norm_num
    calc ∑ N ∈ W.image endpt, gEnd N
        ≤ ∑ N ∈ W.image endpt,
            ((if N = 1 then (1 : ℚ) else 0)
              + (8 / 9) * (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ N ∈ W.image endpt, (if N = 1 then (1 : ℚ) else 0))
            + ∑ N ∈ W.image endpt,
              (8 / 9) * (if N = 1 then (0 : ℚ) else 1 / (N : ℚ) ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 8 / 9 := add_le_add hfirst hsecond
      _ = 17 / 9 := by norm_num
  calc ∑ w ∈ W, phi w
      ≤ (3 / 4 : ℚ) ^ b * ∑ N ∈ W.image endpt, gEnd N := hsum1
    _ ≤ (3 / 4 : ℚ) ^ b * (17 / 9) :=
        mul_le_mul_of_nonneg_left hEbound (by positivity)
    _ = 17 / 9 * (3 / 4 : ℚ) ^ b := by ring

end CollatzConjecture.SignedTreeG


namespace CollatzConjecture.CaseBBridge

open WidthSixDonorClock
  (ValidUpTo vals invStep oddCount oddCount_zero oddCount_succ shadow)
open SparseBallot (shortcutWord shortcutWord_length)
open CaseBAssignedGen (AssignedGen shortcutWord_succ_append)

/-! ## Shifting a word by one letter -/

/-- Values along `s` after the first letter are values along the shifted
word started at `invStep (s 0) z`. -/
theorem vals_shift (s : ℕ → Bool) (z : ℤ) (k : ℕ) :
    vals s z (k + 1) = vals (fun i => s (i + 1)) (invStep (s 0) z) k := by
  induction k with
  | zero => simp [vals]
  | succ k ih =>
    show invStep (s (k + 1)) (vals s z (k + 1))
        = invStep (s (k + 1))
            (vals (fun i => s (i + 1)) (invStep (s 0) z) k)
    rw [ih]

/-- `vals_shift` specialised to a cons list (the shifted `getD` word is
definitionally the tail's `getD` word, and the head letter is `a`). -/
theorem vals_cons_succ (a : Bool) (w : List Bool) (z : ℤ) (k : ℕ) :
    vals (fun i => (a :: w).getD i false) z (k + 1)
      = vals (fun i => w.getD i false) (invStep a z) k :=
  vals_shift (fun i => (a :: w).getD i false) z k

/-- Validity of a cons word from validity of its tail at the stepped
starting value, plus the head-letter integrality condition. -/
theorem validUpTo_cons {a : Bool} {w : List Bool} {z : ℤ} {n : ℕ}
    (ha : a = true → z % 3 = 2)
    (h : ValidUpTo (fun k => w.getD k false) (invStep a z) n) :
    ValidUpTo (fun k => (a :: w).getD k false) z (n + 1) := by
  intro k hk htrue
  cases k with
  | zero => exact ha htrue
  | succ k =>
    rw [vals_cons_succ]
    exact h k (by omega) htrue

/-! ## Counting true letters of a list word -/

/-- `oddCount` peels off the first letter (companion to `oddCount_succ`,
which peels off the last). -/
theorem oddCount_shift_succ (s : ℕ → Bool) (n : ℕ) :
    oddCount s (n + 1)
      = (if s 0 = true then 1 else 0) + oddCount (fun k => s (k + 1)) n := by
  induction n with
  | zero =>
    rw [oddCount_succ, oddCount_zero]
    simp [oddCount_zero]
  | succ n ih =>
    rw [oddCount_succ s (n + 1), ih, oddCount_succ (fun k => s (k + 1)) n]
    show ((if s 0 = true then 1 else 0) + oddCount (fun k => s (k + 1)) n)
          + (if s (n + 1) = true then 1 else 0)
        = (if s 0 = true then 1 else 0)
          + (oddCount (fun k => s (k + 1)) n
            + (if s (n + 1) = true then 1 else 0))
    rw [Nat.add_assoc]

/-- The `oddCount` of a list's `getD` word over its full length is the
list's true-count. -/
theorem oddCount_getD (w : List Bool) :
    oddCount (fun k => w.getD k false) w.length = w.count true := by
  induction w with
  | nil => simp [oddCount_zero]
  | cons a w ih =>
    have h := oddCount_shift_succ (fun k => (a :: w).getD k false) w.length
    rw [List.length_cons, h]
    change (if a = true then 1 else 0)
        + oddCount (fun k => w.getD k false) w.length
      = (a :: w).count true
    rw [ih]
    cases a <;> simp [List.count_cons] <;> omega

/-! ## Agreement on a prefix -/

/-- `getD` of an append agrees with `getD` of the left part below its
length. -/
theorem getD_append_left : ∀ (w₁ w₂ : List Bool) (k : ℕ),
    k < w₁.length → (w₁ ++ w₂).getD k false = w₁.getD k false := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ k hk
    simp at hk
  | cons a w₁ ih =>
    intro w₂ k hk
    cases k with
    | zero => rfl
    | succ k =>
      exact ih w₂ k (by rw [List.length_cons] at hk; omega)

/-- `vals` only depends on the letters below the index. -/
theorem vals_eq_of_agree {s₁ s₂ : ℕ → Bool} {z : ℤ} :
    ∀ {k : ℕ}, (∀ i < k, s₁ i = s₂ i) → vals s₁ z k = vals s₂ z k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show invStep (s₁ k) (vals s₁ z k) = invStep (s₂ k) (vals s₂ z k)
    rw [h k (Nat.lt_succ_self k),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- Validity transfers to a word agreeing on the relevant prefix, at any
shorter length. -/
theorem validUpTo_of_agree {s₁ s₂ : ℕ → Bool} {z : ℤ} {n m : ℕ}
    (h : ValidUpTo s₂ z m) (hnm : n ≤ m)
    (hagree : ∀ k < n, s₁ k = s₂ k) :
    ValidUpTo s₁ z n := by
  intro k hk htrue
  rw [vals_eq_of_agree (fun i hi => hagree i (lt_trans hi hk))]
  exact h k (lt_of_lt_of_le hk hnm) (by rwa [hagree k hk] at htrue)

/-! ## The reversed parity word is a valid inverse word -/

/-- The reversed parity word of the `l` shortcut steps from `s`, read as
inverse letters starting at the endpoint `shortcutStep^[l] s`, is valid;
after `k ≤ l` letters the value is the forward iterate
`shortcutStep^[l-k] s`. -/
theorem validUpTo_reverse_shortcutWord (l : ℕ) (s : ℕ) :
    ValidUpTo (fun k => ((shortcutWord l s).reverse).getD k false)
        (shortcutStep^[l] s : ℤ) l
      ∧ ∀ k ≤ l,
          vals (fun k => ((shortcutWord l s).reverse).getD k false)
              (shortcutStep^[l] s : ℤ) k
            = (shortcutStep^[l - k] s : ℤ) := by
  induction l with
  | zero =>
    constructor
    · intro k hk _
      omega
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [vals]
  | succ l ih =>
    obtain ⟨ihV, ihVals⟩ := ih
    -- Peel the first letter of the reversed word: it is the parity of the
    -- last forward step, `shortcutStep^[l] s`.
    have hword : (shortcutWord (l + 1) s).reverse
        = decide (¬Even (shortcutStep^[l] s)) :: (shortcutWord l s).reverse := by
      rw [shortcutWord_succ_append]
      simp [List.reverse_append]
    have hX' : shortcutStep^[l + 1] s
        = shortcutStep (shortcutStep^[l] s) :=
      Function.iterate_succ_apply' _ _ _
    -- The head inverse letter sends the endpoint back to
    -- `shortcutStep^[l] s`, and is integral there when it is `true`.
    have key :
        invStep (decide (¬Even (shortcutStep^[l] s)))
            (shortcutStep^[l + 1] s : ℤ)
          = (shortcutStep^[l] s : ℤ)
        ∧ (decide (¬Even (shortcutStep^[l] s)) = true
            → (shortcutStep^[l + 1] s : ℤ) % 3 = 2) := by
      by_cases he : Even (shortcutStep^[l] s)
      · rw [show decide (¬Even (shortcutStep^[l] s)) = false by simp [he]]
        constructor
        · obtain ⟨u, hu⟩ := he
          have he2 : Even (shortcutStep^[l] s) := ⟨u, hu⟩
          have hstep : shortcutStep (shortcutStep^[l] s) = u := by
            have h1 : shortcutStep (shortcutStep^[l] s)
                = (shortcutStep^[l] s) / 2 := by
              have hdef : ∀ x : ℕ, shortcutStep x
                  = if Even x then x / 2 else (3 * x + 1) / 2 := fun x => rfl
              rw [hdef, if_pos he2]
            omega
          rw [hX', hstep]
          unfold invStep
          rw [if_neg (by decide), hu]
          push_cast
          ring
        · intro h
          exact absurd h (by decide)
      · rw [show decide (¬Even (shortcutStep^[l] s)) = true by simp [he]]
        have hstep2 : 2 * shortcutStep (shortcutStep^[l] s)
            = 3 * shortcutStep^[l] s + 1 := by
          simp only [shortcutStep, if_neg he]
          rw [Nat.even_iff] at he
          omega
        have hz : 2 * (shortcutStep^[l + 1] s : ℤ)
            = 3 * (shortcutStep^[l] s : ℤ) + 1 := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) hstep2
          rw [hX']
          push_cast at h
          linarith
        constructor
        · unfold invStep
          rw [if_pos rfl]
          omega
        · intro _
          omega
    constructor
    · rw [hword]
      exact validUpTo_cons key.2 (by rw [key.1]; exact ihV)
    · intro k hk
      cases k with
      | zero => simp [vals]
      | succ k =>
        have hk' : k ≤ l := by omega
        rw [hword, vals_cons_succ, key.1, ihVals k hk',
          show l + 1 - (k + 1) = l - k by omega]

/-! ## Main bridge lemma -/

/-- If `w` is an assigned word for target `X` (any profitability
predicate and budget), `w₁` is a prefix of `w` with `b` true letters, and
`X ≡ -1 [ZMOD 3^b]`, then `w₁` is a valid inverse word from `-1`. -/
theorem validUpTo_prefix_of_assignedGen {X : ℕ} {P : ℕ → ℕ → Prop}
    {budget b : ℕ} {w w₁ : List Bool}
    (h : AssignedGen X P budget w) (hpre : w₁ <+: w)
    (hcount : w₁.count true = b)
    (hcong : (X : ℤ) ≡ -1 [ZMOD 3 ^ b]) :
    ValidUpTo (fun k => w₁.getD k false) (-1) w₁.length := by
  obtain ⟨l, s, y, m, hw, _, hX, _, _, _, _, _⟩ := h
  -- The whole assigned word is valid from `X`.
  have hmain := validUpTo_reverse_shortcutWord l s
  rw [← hw, hX] at hmain
  have hlenw : w.length = l := by
    rw [hw, List.length_reverse, shortcutWord_length]
  -- Restrict to the prefix `w₁`.
  obtain ⟨t, ht⟩ := hpre
  have hlen₁ : w₁.length ≤ l := by
    rw [← hlenw, ← ht, List.length_append]
    omega
  have hagree : ∀ k < w₁.length, w₁.getD k false = w.getD k false := by
    intro k hk
    rw [← ht]
    exact (getD_append_left w₁ t k hk).symm
  have hValid₁ : ValidUpTo (fun k => w₁.getD k false) (X : ℤ) w₁.length :=
    validUpTo_of_agree hmain.1 hlen₁ hagree
  -- Shadow from `X` to `-1` through the `b` odd inverses of `w₁`.
  have hodd : oddCount (fun k => w₁.getD k false) w₁.length = b := by
    rw [oddCount_getD, hcount]
  exact (shadow hValid₁ hcong w₁.length le_rfl (le_of_eq hodd)).1


end CollatzConjecture.CaseBBridge

namespace CollatzConjecture.TinyAncestorBound

attribute [local instance] Classical.propDecidable

open Finset
open CollatzConjecture.SparseBlockKraftCount (blockB)
open CollatzConjecture.CaseBAssignedGen
  (AssignedGen exists_assigned_gen prefixFree_image_assignedGen
   assignedGen_target_modEq_of_eq assignedGen_spec fiber_card_mul_le_gen)
open CollatzConjecture.QuadraticKraft (phi phi_eq sum_phi_le_one slope_corollary)
open CollatzConjecture.CaseBPhiSplit (sum_phi_split_le exists_split_at_true_count)

/-- Profitability predicate for class `3 + j`. -/
def P (j l o : ℕ) : Prop :=
  (81 * 196609 - 1) * 3 ^ j * 2 ^ l ≤ 8 * 2 ^ j * 3 ^ o

/-- Tiny ancestor of the class-`3+j` target at block index `i`. -/
def Tiny (M r j i : ℕ) : Prop :=
  ∃ z m, 0 < z ∧ 196609 * z ≤ blockB M r i
    ∧ shortcutStep^[m] z = shortcutStep^[3 + j] (9 * blockB M r i - 1)
    ∧ shortcutOddCount m z ≤ M + 6 + j

theorem tiny_ancestor_card_mul_le {M r A0 j : ℕ}
    (hj : j ≤ 4 * M + 100)
    (hr : 17 + 243 * r = 2 ^ (4 * M + 100) * A0)
    (hA0 : 1 ≤ A0) :
    ((Finset.range (3 ^ M)).filter (Tiny M r j)).card * (3 * 196609 ^ 2)
      ≤ 64 * 3 ^ M := by
  classical
  set L := 4 * M + 100 with hL
  set bad := (Finset.range (3 ^ M)).filter (Tiny M r j) with hbad_def
  set X : ℕ → ℕ := fun i => shortcutStep^[3 + j] (9 * blockB M r i - 1) with hX
  -- target formula: `X i = A + 3^(j+6) * 2^(L+1-j) * i`
  set A : ℕ := 3 ^ (j + 1) * 2 ^ (L + 1 - j) * A0 - 1 with hA
  have hXform : ∀ i, X i = A + 3 ^ (j + 6) * 2 ^ (L + 1 - j) * i := by
    intro i
    have hApos : 0 < A0 + 243 * i := by omega
    have hk : 17 + 243 * (r + 2 ^ L * i) = 2 ^ L * (A0 + 243 * i) := by
      have hr' : 17 + 243 * r = 2 ^ L * A0 := hr
      nlinarith [hr']
    have h1 : X i + 1 = 3 ^ (j + 1) * 2 ^ (L + 1 - j) * (A0 + 243 * i) := by
      have h := CollatzConjecture.CaseBTrajectory.step_three_add_add_one
        (k := r + 2 ^ L * i) (L := L) (w := A0 + 243 * i) (r := j)
        hApos hk (by omega)
      exact h
    have hCpos : 0 < 3 ^ (j + 1) * 2 ^ (L + 1 - j) * A0 := by positivity
    have h243 : 3 ^ (j + 6) * 2 ^ (L + 1 - j)
        = 243 * (3 ^ (j + 1) * 2 ^ (L + 1 - j)) := by
      rw [show j + 6 = (j + 1) + 5 by omega, pow_add]
      norm_num
      ring
    have hexp : 3 ^ (j + 1) * 2 ^ (L + 1 - j) * (A0 + 243 * i)
        = 3 ^ (j + 1) * 2 ^ (L + 1 - j) * A0
          + 243 * (3 ^ (j + 1) * 2 ^ (L + 1 - j)) * i := by ring
    have h243i : 3 ^ (j + 6) * 2 ^ (L + 1 - j) * i
        = 243 * (3 ^ (j + 1) * 2 ^ (L + 1 - j)) * i := by rw [h243]
    rw [hA]
    omega
  have hX1 : ∀ i, X i + 1
      = 3 ^ (j + 1) * (2 ^ (L + 1 - j) * (A0 + 243 * i)) := by
    intro i
    have hApos : 0 < A0 + 243 * i := by omega
    have hk : 17 + 243 * (r + 2 ^ L * i) = 2 ^ L * (A0 + 243 * i) := by
      have hr' : 17 + 243 * r = 2 ^ L * A0 := hr
      nlinarith [hr']
    have h1 : X i + 1 = 3 ^ (j + 1) * 2 ^ (L + 1 - j) * (A0 + 243 * i) :=
      CollatzConjecture.CaseBTrajectory.step_three_add_add_one
        (k := r + 2 ^ L * i) (L := L) (w := A0 + 243 * i) (r := j)
        hApos hk (by omega)
    rw [h1]; ring
  -- assigned word for each bad index
  have hex : ∀ i, ∃ w, Tiny M r j i
      → AssignedGen (X i) (P j) (M + 6 + j) w := by
    intro i
    by_cases hi : Tiny M r j i
    · obtain ⟨z, m, hz, hpay, hpath, hodd⟩ := hi
      obtain ⟨w, hw⟩ := exists_assigned_gen (X := X i) (P := P j)
        (budget := M + 6 + j) (y := z) (m := m) hpath
        (CollatzConjecture.CaseBSlope.slope_run hj hr hA0 hz hpay hpath hodd)
        hodd
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose f hf using hex
  set S := bad.image f with hS
  have hbadj : ∀ i ∈ bad, Tiny M r j i ∧ i < 3 ^ M := by
    intro i hi
    rw [hbad_def, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.2, hi.1⟩
  have hword : ∀ w ∈ S, ∃ i ∈ bad, f i = w
      ∧ AssignedGen (X i) (P j) (M + 6 + j) w := by
    intro w hw
    rw [hS, Finset.mem_image] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    exact ⟨i, hi, rfl, hf i (hbadj i hi).1⟩
  have hpf : ∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ (w <+: v) := by
    apply prefixFree_image_assignedGen (T := bad) (f := f)
      (X := X) (budget := fun _ => M + 6 + j)
    intro i hi
    exact hf i (hbadj i hi).1
  -- fibre bound per word
  have hfiber : ∀ w ∈ S, (bad.filter (fun i => f i = w)).card
      * 3 ^ (w.count true) ≤ 3 ^ (j + 6) * 3 ^ M := by
    intro w hw
    obtain ⟨i₀, hi₀, rfl, hw₀⟩ := hword w hw
    obtain ⟨hPw, hbudget⟩ := assignedGen_spec hw₀
    apply fiber_card_mul_le_gen (A := A) (c := 2 ^ (L + 1 - j))
      (e := j + 6) (o := (f i₀).count true) (N := M) (j₀ := i₀)
    · omega
    · exact (by decide : Nat.Coprime 2 3).pow_left _
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (hbadj i hi.1).2
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hibad, hfi⟩ := hi
      have hwi : AssignedGen (X i) (P j) (M + 6 + j) (f i₀) := by
        rw [← hfi]
        exact hf i (hbadj i hibad).1
      have hcong := assignedGen_target_modEq_of_eq hwi hw₀
      rw [hXform i, hXform i₀] at hcong
      exact hcong
  -- per-word rational bound
  set θ : ℚ := 8 * 2 ^ j / ((81 * 196609 - 1) * 3 ^ j) with hθ
  have hθnn : 0 ≤ θ := by positivity
  have hword_bound : ∀ w ∈ S,
      ((bad.filter (fun i => f i = w)).card : ℚ)
        ≤ 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * phi w := by
    intro w hw
    obtain ⟨i₀, hi₀, rfl, hw₀⟩ := hword w hw
    obtain ⟨hPw, hbudget⟩ := assignedGen_spec hw₀
    set o := (f i₀).count true with ho
    set l := (f i₀).length with hl
    have hfiber' := hfiber (f i₀) hw
    have hcard : ((bad.filter (fun i => f i = f i₀)).card : ℚ)
        ≤ 3 ^ (j + 6) * 3 ^ M / 3 ^ o := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ o)]
      have hcast : (((bad.filter (fun i => f i = f i₀)).card
          * 3 ^ o : ℕ) : ℚ) ≤ ((3 ^ (j + 6) * 3 ^ M : ℕ) : ℚ) := by
        exact_mod_cast hfiber'
      push_cast at hcast
      linarith [hcast]
    have hslope : (2 : ℚ) ^ l / 3 ^ o ≤ θ := by
      rw [hθ, div_le_iff₀ (by positivity : (0 : ℚ) < 3 ^ o),
        div_mul_eq_mul_div, le_div_iff₀ (by positivity :
          (0 : ℚ) < (81 * 196609 - 1) * 3 ^ j)]
      have hPcast : ((81 * 196609 - 1) * 3 ^ j * 2 ^ l : ℕ)
          ≤ 8 * 2 ^ j * 3 ^ o := hPw
      have hcast : (((81 * 196609 - 1) * 3 ^ j * 2 ^ l : ℕ) : ℚ)
          ≤ ((8 * 2 ^ j * 3 ^ o : ℕ) : ℚ) := by exact_mod_cast hPcast
      push_cast at hcast
      have heq : (2 : ℚ) ^ l * ((81 * 196609 - 1) * 3 ^ j)
          = 15925328 * 3 ^ j * 2 ^ l := by ring
      rw [heq]
      exact hcast
    have hphi : (1 : ℚ) / 3 ^ o ≤ θ ^ 2 * phi (f i₀) := by
      have h := slope_corollary l o θ hθnn hslope
      rw [phi_eq]
      exact h
    calc ((bad.filter (fun i => f i = f i₀)).card : ℚ)
        ≤ 3 ^ (j + 6) * 3 ^ M / 3 ^ o := hcard
      _ = 3 ^ (j + 6) * 3 ^ M * (1 / 3 ^ o) := by ring
      _ ≤ 3 ^ (j + 6) * 3 ^ M * (θ ^ 2 * phi (f i₀)) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * phi (f i₀) := by ring
  -- every assigned word has at least j+1 trues (slope)
  have hcount_ge : ∀ w ∈ S, j + 1 ≤ w.count true := by
    intro w hw
    obtain ⟨i, hi, rfl, hw₀⟩ := hword w hw
    obtain ⟨hPw, -⟩ := assignedGen_spec hw₀
    by_contra hlt
    push_neg at hlt
    set o := (f i).count true with ho
    set l := (f i).length with hl
    have hol : o ≤ l := List.count_le_length
    have hP : (81 * 196609 - 1) * 3 ^ j * 2 ^ l ≤ 8 * 2 ^ j * 3 ^ o := hPw
    have hkey : (81 * 196609 - 1) * 3 ^ j * 2 ^ o ≤ 8 * 2 ^ j * 3 ^ o :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hol)) hP
    obtain ⟨d, hd⟩ : ∃ d, j = o + d := ⟨j - o, by omega⟩
    have hle : 8 * 2 ^ j * 3 ^ o ≤ 8 * 3 ^ j * 2 ^ o := by
      rw [hd, pow_add, pow_add]
      calc 8 * (2 ^ o * 2 ^ d) * 3 ^ o = 8 * (2 ^ o * 3 ^ o) * 2 ^ d := by ring
        _ ≤ 8 * (2 ^ o * 3 ^ o) * 3 ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
        _ = 8 * (3 ^ o * 3 ^ d) * 2 ^ o := by ring
    have hpos : 0 < 3 ^ j * 2 ^ o := by positivity
    have key2 : (81 * 196609 - 1) * (3 ^ j * 2 ^ o)
        ≤ 8 * (3 ^ j * 2 ^ o) := by linarith [hkey, hle]
    have := Nat.le_of_mul_le_mul_right key2 hpos
    norm_num at this
  -- split assigned words at the (j+1)-st true
  have hexsplit : ∀ w, ∃ w₁ w₂, w ∈ S →
      w = w₁ ++ w₂ ∧ w₁.count true = j + 1 ∧ ∃ u, w₁ = u ++ [true] := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨w₁, w₂, hw12, hc, hlast⟩ :=
        exists_split_at_true_count w (j + 1) (hcount_ge w hw)
      rcases hlast with ⟨h0, -⟩ | ⟨u, hu⟩
      · omega
      · exact ⟨w₁, w₂, fun _ => ⟨hw12, hc, u, hu⟩⟩
    · exact ⟨[], [], fun h => absurd h hw⟩
  choose g₁ g₂ hg using hexsplit
  set W₁ := S.image g₁ with hW₁
  have hphiS : ∑ w ∈ S, phi w ≤ ∑ w₁ ∈ W₁, phi w₁ := by
    have h := sum_phi_split_le S hpf (fun w => (g₁ w, g₂ w))
      (fun w hw => (hg w hw).1)
    simpa [hW₁] using h
  have hW₁bound : ∑ w₁ ∈ W₁, phi w₁ ≤ 17 / 9 * (3 / 4 : ℚ) ^ (j + 1) := by
    apply CollatzConjecture.SignedTreeG.sum_phi_valid_le W₁ (j + 1)
    · intro w₁ hw₁
      rw [hW₁, Finset.mem_image] at hw₁
      obtain ⟨w, hw, rfl⟩ := hw₁
      exact (hg w hw).2.1
    · intro w₁ hw₁
      rw [hW₁, Finset.mem_image] at hw₁
      obtain ⟨w, hw, rfl⟩ := hw₁
      exact (hg w hw).2.2
    · intro w₁ hw₁
      rw [hW₁, Finset.mem_image] at hw₁
      obtain ⟨w, hw, rfl⟩ := hw₁
      obtain ⟨i, hi, rfl, hw₀⟩ := hword w hw
      apply CollatzConjecture.CaseBBridge.validUpTo_prefix_of_assignedGen hw₀
      · exact ⟨g₂ (f i), (hg (f i) hw).1.symm⟩
      · exact (hg (f i) hw).2.1
      · -- X i ≡ -1 [ZMOD 3^(j+1)]
        rw [Int.modEq_iff_dvd]
        have h1 := hX1 i
        refine ⟨-((2 ^ (L + 1 - j) * (A0 + 243 * i) : ℕ) : ℤ), ?_⟩
        have h1cast : (X i : ℤ) + 1
            = 3 ^ (j + 1) * (2 ^ (L + 1 - j) * ((A0 : ℤ) + 243 * i)) := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) h1
          push_cast at h
          linarith [h]
        push_cast
        linarith [h1cast]
  have hphi_bound : ∑ w ∈ S, phi w ≤ 17 / 9 * (3 / 4 : ℚ) ^ (j + 1) :=
    le_trans hphiS hW₁bound
  -- sum over words
  have hcard_eq : bad.card
      = ∑ w ∈ S, (bad.filter (fun i => f i = w)).card := by
    rw [hS]
    exact Finset.card_eq_sum_card_fiberwise
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hsum : (bad.card : ℚ)
      ≤ 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * (17 / 9 * (3 / 4 : ℚ) ^ (j + 1)) := by
    calc (bad.card : ℚ)
        = ∑ w ∈ S, ((bad.filter (fun i => f i = w)).card : ℚ) := by
          rw [hcard_eq]; push_cast; rfl
      _ ≤ ∑ w ∈ S, 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * phi w :=
          Finset.sum_le_sum hword_bound
      _ = 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * ∑ w ∈ S, phi w := by
          rw [Finset.mul_sum]
      _ ≤ 3 ^ (j + 6) * 3 ^ M * θ ^ 2 * (17 / 9 * (3 / 4 : ℚ) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hphi_bound (by positivity)
  -- constant check
  have hconst : 3 ^ (j + 6) * θ ^ 2 * (17 / 9 * (3 / 4 : ℚ) ^ (j + 1))
      * (3 * 196609 ^ 2) ≤ 64 := by
    have hθ2 : θ ^ 2 = 64 * 4 ^ j / ((81 * 196609 - 1) ^ 2 * 9 ^ j) := by
      rw [hθ, div_pow, mul_pow, mul_pow]
      congr 1
      · rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      · congr 1
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have hpow3 : (3 : ℚ) ^ (j + 6) = 729 * 3 ^ j := by
      rw [pow_add]; norm_num; ring
    have h34 : (3 / 4 : ℚ) ^ (j + 1) = 3 / 4 * (3 ^ j / 4 ^ j) := by
      rw [pow_succ, div_pow]; ring
    have hsq : (3 : ℚ) ^ j * 3 ^ j = 9 ^ j := by
      rw [← mul_pow]; norm_num
    have heq : (729 : ℚ) * 3 ^ j * (64 * 4 ^ j / ((81 * 196609 - 1) ^ 2 * 9 ^ j))
          * (17 / 9 * (3 / 4 * (3 ^ j / 4 ^ j))) * (3 * 196609 ^ 2)
        = ((198288 : ℚ) * 196609 ^ 2 * (3 ^ j * 3 ^ j))
          / ((81 * 196609 - 1) ^ 2 * 9 ^ j) := by
      have h4j : ((4 : ℚ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h9j : ((9 : ℚ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h81 : ((81 * 196609 - 1 : ℚ) ^ 2) ≠ 0 := by norm_num
      have hden : ((81 * 196609 - 1 : ℚ) ^ 2 * 9 ^ j) ≠ 0 :=
        mul_ne_zero h81 h9j
      rw [eq_div_iff hden]
      field_simp [h4j]
      ring
    rw [hθ2, hpow3, h34]
    refine le_trans (le_of_eq heq) ?_
    rw [hsq, div_le_iff₀ (by positivity :
        (0 : ℚ) < (81 * 196609 - 1) ^ 2 * 9 ^ j)]
    have hK : (198288 : ℚ) * 196609 ^ 2 ≤ 64 * (81 * 196609 - 1) ^ 2 := by
      norm_num
    nlinarith [hK, pow_pos (show (0 : ℚ) < 9 by norm_num) j]
  have hfinal : (bad.card : ℚ) * (3 * 196609 ^ 2) ≤ 64 * 3 ^ M := by
    calc (bad.card : ℚ) * (3 * 196609 ^ 2)
        ≤ (3 ^ (j + 6) * 3 ^ M * θ ^ 2
            * (17 / 9 * (3 / 4 : ℚ) ^ (j + 1))) * (3 * 196609 ^ 2) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 3 ^ M * (3 ^ (j + 6) * θ ^ 2 * (17 / 9 * (3 / 4 : ℚ) ^ (j + 1))
            * (3 * 196609 ^ 2)) := by ring
      _ ≤ 3 ^ M * 64 :=
          mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = 64 * 3 ^ M := by ring
  have hcast : ((bad.card * (3 * 196609 ^ 2) : ℕ) : ℚ)
      ≤ ((64 * 3 ^ M : ℕ) : ℚ) := by
    push_cast
    push_cast at hfinal
    linarith [hfinal]
  exact_mod_cast hcast

/-- `H ∈ {0, 3}` wrapper: indices `i < 3^N` embedded by `i ↦ 3^H * i`
into the `M = N + H` block. -/
theorem tiny_ancestor_card_mul_le_H {N H r A0 j : ℕ}
    (hH : H = 0 ∨ H = 3)
    (hj : j ≤ 4 * (N + H) + 100)
    (hr : 17 + 243 * r = 2 ^ (4 * (N + H) + 100) * A0)
    (hA0 : 1 ≤ A0) :
    ((Finset.range (3 ^ N)).filter
        (fun i => Tiny (N + H) r j (3 ^ H * i))).card * (3 * 196609 ^ 2)
      ≤ 64 * 3 ^ (N + H) := by
  classical
  have hmain := tiny_ancestor_card_mul_le (M := N + H) hj hr hA0
  have hcard : ((Finset.range (3 ^ N)).filter
        (fun i => Tiny (N + H) r j (3 ^ H * i))).card
      ≤ ((Finset.range (3 ^ (N + H))).filter (Tiny (N + H) r j)).card := by
    apply Finset.card_le_card_of_injOn (fun i => 3 ^ H * i)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      show 3 ^ H * i ∈ (Finset.range (3 ^ (N + H))).filter
        (Tiny (N + H) r j)
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hiN : i < 3 ^ N := hi.1
        calc 3 ^ H * i < 3 ^ H * 3 ^ N :=
              Nat.mul_lt_mul_of_pos_left hiN (by positivity)
          _ = 3 ^ (N + H) := by rw [← pow_add]; congr 1; omega
      · exact hi.2
    · intro i _ i' _ h
      exact Nat.mul_left_cancel (by positivity) h
  calc ((Finset.range (3 ^ N)).filter
          (fun i => Tiny (N + H) r j (3 ^ H * i))).card * (3 * 196609 ^ 2)
      ≤ ((Finset.range (3 ^ (N + H))).filter (Tiny (N + H) r j)).card
          * (3 * 196609 ^ 2) := Nat.mul_le_mul_right _ hcard
    _ ≤ 64 * 3 ^ (N + H) := hmain

#print axioms tiny_ancestor_card_mul_le
#print axioms tiny_ancestor_card_mul_le_H
#print axioms CollatzConjecture.SignedTreeG.sum_phi_valid_le
#print axioms CollatzConjecture.CaseBBridge.validUpTo_prefix_of_assignedGen

end CollatzConjecture.TinyAncestorBound
