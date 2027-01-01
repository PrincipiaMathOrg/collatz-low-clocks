import Mathlib

/-!
# Sharp identification bounds and closure certificates for affine forms

Part `lean-2ac0af1023b0` ("l9 sharpened alpha h bound"), from the campaign note `n-3a09e6e033`
§1 and the prefix certificate of `n-71f03192be`.

A form `F = ⟨A, K⟩` stands for `A + 3 ^ K s` in a child variable `s ∈ ℤ`. One step on the low
bit `b` of `s = b + 2 s'` sends `v = A + 3 ^ K b` to `⟨v / 2, K⟩` (even `v`) or to
`⟨(3 v + 1) / 2, K + 1⟩` (odd `v`); `run w F` runs a bit word, first bit first, and
`T_iterate_value` shows that this tracks the shortcut map `T` exactly. Two forms *identify at
lag `l`* (`Ident l F G`) if one word of length `l` makes them equal. Write `o` for the number of
odd steps, `e = err w F` for the odd-step error, `Δ = gap F G = |K_F - K_G|`,
`K* = max K_F K_G`, `U F G = 3 ^ (K* - K_F) A_F - 3 ^ (K* - K_G) A_G` and `α = A / 3 ^ K`.

## Main results

* `affine`: `2 ^ l A' = 3 ^ o A + 3 ^ K' val w + e` after a run of length `l`.
* `err_lower`, `err_upper`: `3 ^ o - 2 ^ o ≤ e ≤ 2 ^ (l - o) (3 ^ o - 2 ^ o)` (multiplied out).
  Equality holds exactly for the parity words `odd^o even^(l-o)` (`perr_lower_eq_iff`) and
  `even^(l-o) odd^o` (`perr_upper_eq_iff`). Every parity word is realized from every form
  (`exists_parities_eq`), so both bounds are attained from every form, for every `o ≤ l`
  (`exists_err_lower_eq`, `exists_err_upper_eq`).
* `identity_of_run_eq`, `alpha_sub_of_run_eq`: the identification identity
  `3 ^ o_F A_F + e_F = 3 ^ o_G A_G + e_G`, i.e. `α_F - α_G = (e_G - e_F) / 3 ^ M`, proved.
* The sharp pair filters for `Ident l F G`:
  `gap_le_of_ident` (`Δ ≤ l`); `abs_U_le_of_ident` (`Δ ≥ 1`:
  `2 ^ Δ |U| + 2 ^ Δ 2 ^ l ≤ 3 ^ Δ 2 ^ l`, i.e. `|U| ≤ 2 ^ l ((3/2) ^ Δ - 1)`);
  `abs_U_le_of_ident_same_level` (`Δ = 0`, `F ≠ G`: `6 |U| + 2 ≤ 2 ^ l`).
* Sharpness: `gap_filter_attained` gives equality in the `Δ ≥ 1` filter for every gap `d`, lag
  `r + d`, level `K` and parameter `t` (`gapF`, `gapG`; with `r = 0` also `Δ = l`).
  `same_filter_attained` with `sameF_ne_sameG` gives equality in the one-level filter at every
  odd lag `2 n + 1`, `n ≥ 1` (`sameF`, `sameG`). At even lag the filter improves by integrality
  to `6 |U| + 4 ≤ 2 ^ l` (`abs_U_le_of_ident_same_level_even`), attained by `sameFEven`,
  `sameGEven` (`same_filter_attained_even`); so `|U| ≤ ⌊(2 ^ l - 2) / 6⌋` is attained at every
  lag `l ≥ 3`, and distinct one-level forms need lag `≥ 3` (`three_le_of_ident_same_level`).
* The alpha forms: `abs_alpha_sub_le_of_ident`
  (`|α_F - α_G| ≤ 2 ^ l / (2 ^ Δ 3 ^ K_min) - 2 ^ l / 3 ^ K*`),
  `abs_alpha_sub_le_of_ident_same_level` (`≤ (2 ^ l - 2) / (6 · 3 ^ K)`), and the unified
  `abs_alpha_sub_lt_of_ident` (`|α_F - α_G| < 2 ^ l / (2 ^ Δ 3 ^ K_min)`). The note's bounds
  follow: `abs_alpha_sub_lt_note` (`< 2 ^ l (3 ^ -K_F + 3 ^ -K_G)`) and `abs_U_le_note`
  (`|U| ≤ 2 ^ (l + 1) 3 ^ Δ`).
* `Candidate l F G`: the decidable filter (equal, or `Δ ≤ l` and the sharp `U` bound of its
  gap), sound by `candidate_of_ident`.
* Closure certificates for a family `F : ι → Form` with initial merges `Init`: `Merged`
  (merges after one word), `LagConn` (chains of pairs of lag `≤ t`: for the two roots this is
  `h(S) ≤ t`) and `CandConn`. `lagConn_of_merged` (`h ≤` the closure lag along every word),
  `lagConn_descendant` and `not_merged_of_prefix_cert` (the prefix certificate: closure lag
  `≥ k + min_u h(S_u)`), `exists_merged_iff_prefix` (exact at full depth), and the cut
  certificates `not_lagConn_of_cut`, `not_merged_of_cut`, with the worked example
  `merged_zero_one_example`.

## How to use

To show that no word of length `≤ t` merges `x` and `y`, give a colouring `col : ι → β` that is
constant on `Init` and on every `Candidate t` pair, with `col x ≠ col y`, and apply
`not_merged_of_cut`. For finite `ι` with decidable `Init`, both hypotheses are decidable and
can be checked by `decide`. To prune deeper, apply the cut along every prefix `u` of length `k`
and conclude with `not_merged_of_prefix_cert`.

## Relation to the landed file and status

`HorizonIdentificationBound.alpha_pair_bound` (landed for `lean-bf00d49302bf`) takes the
identification identity as a hypothesis and allows any clocks `j ≤ l`. Here the identity is a
theorem, and its conclusion is strengthened and made unconditional (`abs_alpha_sub_lt_note`).
Each filter is attained, so none of them can be improved as a pair bound. This sharpens the
horizon pruning. It does not show that the line-nine NEVER set is finite, and it implies
nothing about `noDivergentOrbit` or `noNontrivialCycle` on its own.
-/

namespace CollatzConjecture.HorizonSharpAlpha

/-- An affine form `A + 3 ^ K * s` in the child variable `s`. -/
@[ext] structure Form where
  /-- The constant term. -/
  A : ℤ
  /-- The exponent of the slope `3 ^ K`. -/
  K : ℕ
  deriving DecidableEq

/-- The value `0` or `1` of a bit. -/
def bv (b : Bool) : ℤ := if b then 1 else 0

/-- The shortcut map on `ℤ`: `n / 2` for even `n`, `(3 n + 1) / 2` for odd `n`. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The value `A + 3 ^ K * s` of a form at `s`. -/
def Form.value (F : Form) (s : ℤ) : ℤ := F.A + 3 ^ F.K * s

/-- Whether the step of `F` on the bit `b` is odd, i.e. `A + 3 ^ K * b` is odd. -/
def oddB (b : Bool) (F : Form) : Bool := decide ((F.A + 3 ^ F.K * bv b) % 2 = 1)

/-- One step of the form on the low bit `b` of `s = b + 2 s'`: with `v = A + 3 ^ K * b`,
an even `v` gives `(v / 2, K)` and an odd `v` gives `((3 v + 1) / 2, K + 1)`. -/
def step (b : Bool) (F : Form) : Form :=
  if oddB b F then ⟨(3 * (F.A + 3 ^ F.K * bv b) + 1) / 2, F.K + 1⟩
  else ⟨(F.A + 3 ^ F.K * bv b) / 2, F.K⟩

/-- Run a bit word on a form, first bit first. -/
def run : List Bool → Form → Form
  | [], F => F
  | b :: w, F => run w (step b F)

/-- The integer `∑ i, b_i 2 ^ i` of a bit word. -/
def val : List Bool → ℤ
  | [] => 0
  | b :: w => bv b + 2 * val w

/-- The parity word of a run: entry `i` is `true` iff step `i` is odd. -/
def parities : List Bool → Form → List Bool
  | [], _ => []
  | b :: w, F => oddB b F :: parities w (step b F)

/-- The odd-step error of a parity word: `perr [] = 0`,
`perr (false :: q) = 2 perr q`, `perr (true :: q) = 3 ^ (#odd in q) + 2 perr q`;
in closed form `∑` over odd steps `j` of `3 ^ (#odd after j) * 2 ^ j`. -/
def perr : List Bool → ℕ
  | [] => 0
  | c :: q => (if c then 3 ^ q.count true else 0) + 2 * perr q

/-- The number of odd steps of a run. -/
def oddCount (w : List Bool) (F : Form) : ℕ := (parities w F).count true

/-- The odd-step error `e` of a run. -/
def err (w : List Bool) (F : Form) : ℕ := perr (parities w F)

@[simp] theorem run_nil (F : Form) : run [] F = F := rfl

@[simp] theorem run_cons (b : Bool) (w : List Bool) (F : Form) :
    run (b :: w) F = run w (step b F) := rfl

theorem run_append (u v : List Bool) (F : Form) : run (u ++ v) F = run v (run u F) := by
  induction u generalizing F with
  | nil => rfl
  | cons b u ih => exact ih (step b F)

theorem three_pow_emod_two (K : ℕ) : (3 : ℤ) ^ K % 2 = 1 := by
  induction K with
  | zero => rfl
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; rfl

theorem oddB_eq_true_iff (b : Bool) (F : Form) :
    oddB b F = true ↔ (F.A + 3 ^ F.K * bv b) % 2 = 1 := by
  simp [oddB]

theorem oddB_eq_false_iff (b : Bool) (F : Form) :
    oddB b F = false ↔ (F.A + 3 ^ F.K * bv b) % 2 = 0 := by
  simp only [oddB, decide_eq_false_iff_not]
  omega

theorem step_of_odd {b : Bool} {F : Form} (h : oddB b F = true) :
    step b F = ⟨(3 * (F.A + 3 ^ F.K * bv b) + 1) / 2, F.K + 1⟩ := by
  simp [step, h]

theorem step_of_even {b : Bool} {F : Form} (h : oddB b F = false) :
    step b F = ⟨(F.A + 3 ^ F.K * bv b) / 2, F.K⟩ := by
  simp [step, h]

theorem two_mul_step_A_of_odd {b : Bool} {F : Form} (h : oddB b F = true) :
    2 * (step b F).A = 3 * (F.A + 3 ^ F.K * bv b) + 1 := by
  have hv := (oddB_eq_true_iff b F).1 h
  rw [step_of_odd h]
  generalize F.A + 3 ^ F.K * bv b = v at hv ⊢
  show 2 * ((3 * v + 1) / 2) = 3 * v + 1
  omega

theorem two_mul_step_A_of_even {b : Bool} {F : Form} (h : oddB b F = false) :
    2 * (step b F).A = F.A + 3 ^ F.K * bv b := by
  have hv := (oddB_eq_false_iff b F).1 h
  rw [step_of_even h]
  generalize F.A + 3 ^ F.K * bv b = v at hv ⊢
  show 2 * (v / 2) = v
  omega

theorem step_K_of_odd {b : Bool} {F : Form} (h : oddB b F = true) :
    (step b F).K = F.K + 1 := by
  rw [step_of_odd h]

theorem step_K_of_even {b : Bool} {F : Form} (h : oddB b F = false) :
    (step b F).K = F.K := by
  rw [step_of_even h]

/-- **Forms track the shortcut map:** `T (F (b + 2 s)) = (step b F) (s)`. -/
theorem T_value (b : Bool) (F : Form) (s : ℤ) :
    T (F.value (bv b + 2 * s)) = (step b F).value s := by
  have e : F.value (bv b + 2 * s) = (F.A + 3 ^ F.K * bv b) + 2 * (3 ^ F.K * s) := by
    unfold Form.value; ring
  rw [e]
  cases h : oddB b F
  · have hv := (oddB_eq_false_iff b F).1 h
    rw [step_of_even h]
    unfold T Form.value
    dsimp only
    generalize F.A + 3 ^ F.K * bv b = v at hv ⊢
    generalize 3 ^ F.K * s = y
    split_ifs <;> omega
  · have hv := (oddB_eq_true_iff b F).1 h
    rw [step_of_odd h]
    unfold T Form.value
    dsimp only
    rw [show (3 : ℤ) ^ (F.K + 1) * s = 3 * (3 ^ F.K * s) by ring]
    generalize F.A + 3 ^ F.K * bv b = v at hv ⊢
    generalize 3 ^ F.K * s = y
    split_ifs <;> omega

/-- **Runs track iterates of the shortcut map:** on the progression
`s ↦ val w + 2 ^ |w| s` the form after `w` is `T ^ |w|` of the original form. -/
theorem T_iterate_value (w : List Bool) (F : Form) (s : ℤ) :
    T^[w.length] (F.value (val w + 2 ^ w.length * s)) = (run w F).value s := by
  induction w generalizing F s with
  | nil => simp [val]
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : val (b :: w) + 2 ^ (w.length + 1) * s = bv b + 2 * (val w + 2 ^ w.length * s) := by
      simp only [val]; ring
    rw [e, T_value, ih]
    rfl

@[simp] theorem length_parities (w : List Bool) (F : Form) :
    (parities w F).length = w.length := by
  induction w generalizing F with
  | nil => rfl
  | cons b w ih => simp [parities, ih]

theorem oddCount_nil (F : Form) : oddCount [] F = 0 := rfl

theorem err_nil (F : Form) : err [] F = 0 := rfl

theorem oddCount_cons (b : Bool) (w : List Bool) (F : Form) :
    oddCount (b :: w) F = oddCount w (step b F) + (if oddB b F then 1 else 0) := by
  simp only [oddCount, parities, List.count_cons]
  cases oddB b F <;> rfl

theorem err_cons (b : Bool) (w : List Bool) (F : Form) :
    err (b :: w) F =
      (if oddB b F then 3 ^ oddCount w (step b F) else 0) + 2 * err w (step b F) := rfl

theorem oddCount_le (w : List Bool) (F : Form) : oddCount w F ≤ w.length :=
  (List.count_le_length).trans (length_parities w F).le

/-- The slope exponent grows by the number of odd steps. -/
theorem run_K (w : List Bool) (F : Form) : (run w F).K = F.K + oddCount w F := by
  induction w generalizing F with
  | nil => rfl
  | cons b w ih =>
    rw [run_cons, ih, oddCount_cons]
    cases h : oddB b F
    · rw [step_K_of_even h]; simp
    · rw [step_K_of_odd h]; simp; ring

/-- **Affine formula of a run:** with `o` odd steps and odd-step error `e`,
`2 ^ |w| A' = 3 ^ o A + 3 ^ K' val w + e`, where `(A', K') = run w F`. -/
theorem affine (w : List Bool) (F : Form) :
    2 ^ w.length * (run w F).A =
      3 ^ oddCount w F * F.A + 3 ^ (run w F).K * val w + err w F := by
  induction w generalizing F with
  | nil => simp [oddCount, err, parities, perr, val]
  | cons b w ih =>
    have ih' := ih (step b F)
    have hK := run_K w (step b F)
    rw [run_cons, List.length_cons, pow_succ, oddCount_cons, err_cons]
    simp only [val]
    cases h : oddB b F
    · have hs := two_mul_step_A_of_even h
      rw [step_K_of_even h] at hK
      rw [hK] at ih' ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      push_cast
      linear_combination 2 * ih' + 3 ^ oddCount w (step b F) * hs
    · have hs := two_mul_step_A_of_odd h
      rw [step_K_of_odd h] at hK
      rw [hK] at ih' ⊢
      simp only [↓reduceIte]
      push_cast
      linear_combination 2 * ih' + 3 ^ oddCount w (step b F) * hs


/-! ## Sharp bounds on the odd-step error -/

@[simp] theorem perr_nil : perr [] = 0 := rfl

theorem perr_cons (c : Bool) (q : List Bool) :
    perr (c :: q) = (if c then 3 ^ q.count true else 0) + 2 * perr q := rfl

theorem count_true_cons_true (q : List Bool) : (true :: q).count true = q.count true + 1 := by
  simp

theorem count_true_cons_false (q : List Bool) : (false :: q).count true = q.count true := by
  simp

/-- **Sharp lower bound** `3 ^ o - 2 ^ o ≤ e` (`o` odd steps). -/
theorem perr_lower (p : List Bool) : 3 ^ p.count true ≤ perr p + 2 ^ p.count true := by
  induction p with
  | nil => simp
  | cons c q ih =>
    cases c
    · rw [count_true_cons_false, perr_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      generalize 3 ^ q.count true = x at ih ⊢
      generalize 2 ^ q.count true = y at ih ⊢
      omega
    · rw [count_true_cons_true, perr_cons, pow_succ, pow_succ]
      simp only [↓reduceIte]
      generalize 3 ^ q.count true = x at ih ⊢
      generalize 2 ^ q.count true = y at ih ⊢
      omega

/-- **Sharp upper bound** `e ≤ 2 ^ (l - o) (3 ^ o - 2 ^ o)` (`o` odd steps among `l`),
multiplied out: `2 ^ o e + 2 ^ l 2 ^ o ≤ 2 ^ l 3 ^ o`. -/
theorem perr_upper (p : List Bool) :
    2 ^ p.count true * perr p + 2 ^ p.length * 2 ^ p.count true ≤
      2 ^ p.length * 3 ^ p.count true := by
  induction p with
  | nil => simp
  | cons c q ih =>
    have hal : 2 ^ q.count true ≤ 2 ^ q.length :=
      Nat.pow_le_pow_right (by norm_num) List.count_le_length
    cases c
    · rw [count_true_cons_false, perr_cons, List.length_cons, pow_succ 2 q.length]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      nlinarith [ih]
    · rw [count_true_cons_true, perr_cons, List.length_cons, pow_succ 2 q.length,
        pow_succ 2 (q.count true), pow_succ 3 (q.count true)]
      simp only [↓reduceIte]
      nlinarith [ih, Nat.mul_le_mul_right (3 ^ q.count true) hal]

/-- Closed form: `e = ∑` over odd steps `i` of `3 ^ (#odd steps after i) * 2 ^ i`. -/
theorem perr_eq_sum (p : List Bool) :
    perr p = ∑ i ∈ Finset.range p.length,
      if p.getD i false then 3 ^ (p.drop (i + 1)).count true * 2 ^ i else 0 := by
  induction p with
  | nil => simp
  | cons c q ih =>
    rw [perr_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
      pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring

theorem perr_append_replicate_false (p : List Bool) (r : ℕ) :
    perr (p ++ List.replicate r false) = perr p := by
  induction p with
  | nil =>
    induction r with
    | zero => rfl
    | succ r ih => rw [List.nil_append] at ih ⊢; rw [List.replicate_succ, perr_cons, ih]; rfl
  | cons c q ih =>
    rw [List.cons_append, perr_cons, perr_cons, ih, List.count_append, List.count_replicate]
    simp

theorem perr_replicate_false (r : ℕ) : perr (List.replicate r false) = 0 := by
  simpa using perr_append_replicate_false [] r

theorem perr_replicate_false_append (r : ℕ) (p : List Bool) :
    perr (List.replicate r false ++ p) = 2 ^ r * perr p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, perr_cons, ih, pow_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    ring

theorem perr_replicate_true (o : ℕ) : perr (List.replicate o true) + 2 ^ o = 3 ^ o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [List.replicate_succ, perr_cons, List.count_replicate]
    simp only [↓reduceIte, beq_self_eq_true, pow_succ]
    omega

/-- The lower bound is attained by the word with all odd steps first. -/
theorem perr_lower_attained (o r : ℕ) :
    perr (List.replicate o true ++ List.replicate r false) + 2 ^ o = 3 ^ o := by
  rw [perr_append_replicate_false, perr_replicate_true]

/-- The upper bound is attained by the word with all odd steps last. -/
theorem perr_upper_attained (r o : ℕ) :
    2 ^ o * perr (List.replicate r false ++ List.replicate o true) + 2 ^ (r + o) * 2 ^ o =
      2 ^ (r + o) * 3 ^ o := by
  rw [perr_replicate_false_append, ← perr_replicate_true o, pow_add]
  ring

theorem eq_replicate_false_of_count_eq_zero {q : List Bool} (h : q.count true = 0) :
    q = List.replicate q.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  have := List.count_eq_zero.1 h
  cases b
  · rfl
  · exact absurd hb this

theorem eq_replicate_true_of_count_eq_length {q : List Bool} (h : q.count true = q.length) :
    q = List.replicate q.length true := by
  rw [List.eq_replicate_iff]
  exact ⟨rfl, fun b hb => (List.count_eq_length.1 h b hb).symm⟩

/-- **Equality in the lower bound** holds exactly for the word with all odd steps first. -/
theorem perr_lower_eq_iff (p : List Bool) :
    perr p + 2 ^ p.count true = 3 ^ p.count true ↔
      p = List.replicate (p.count true) true ++ List.replicate (p.length - p.count true) false := by
  induction p with
  | nil => simp
  | cons c q ih =>
    have hlo := perr_lower q
    have hol : q.count true ≤ q.length := List.count_le_length
    cases c
    · rw [count_true_cons_false, perr_cons, List.length_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      constructor
      · intro h
        have hE : perr q = 0 := by omega
        have h32 : 3 ^ q.count true = 2 ^ q.count true := by omega
        have ho : q.count true = 0 := by
          by_contra hne
          have := Nat.pow_lt_pow_left (show 2 < 3 by norm_num) hne
          omega
        rw [ho, eq_replicate_false_of_count_eq_zero ho]
        simp [List.replicate_succ]
      · intro h
        have ho : q.count true = 0 := by
          rcases Nat.eq_zero_or_pos (q.count true) with h0 | hpos
          · exact h0
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
            rw [hm, List.replicate_succ] at h
            simp at h
        rw [ho, eq_replicate_false_of_count_eq_zero ho, perr_replicate_false]
        rfl
    · rw [count_true_cons_true, perr_cons, List.length_cons, pow_succ, pow_succ]
      simp only [↓reduceIte]
      rw [show q.length + 1 - (q.count true + 1) = q.length - q.count true by omega,
        List.replicate_succ, List.cons_append, List.cons.injEq]
      simp only [true_and]
      rw [← ih]
      omega

/-- **Equality in the upper bound** holds exactly for the word with all odd steps last. -/
theorem perr_upper_eq_iff (p : List Bool) :
    2 ^ p.count true * perr p + 2 ^ p.length * 2 ^ p.count true =
        2 ^ p.length * 3 ^ p.count true ↔
      p = List.replicate (p.length - p.count true) false ++ List.replicate (p.count true) true := by
  induction p with
  | nil => simp
  | cons c q ih =>
    have hup := perr_upper q
    have hol : q.count true ≤ q.length := List.count_le_length
    have hal : 2 ^ q.count true ≤ 2 ^ q.length := Nat.pow_le_pow_right (by norm_num) hol
    cases c
    · rw [count_true_cons_false, perr_cons, List.length_cons, pow_succ 2 q.length]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [show q.length + 1 - q.count true = (q.length - q.count true) + 1 by omega,
        List.replicate_succ, List.cons_append, List.cons.injEq]
      simp only [true_and]
      rw [← ih]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [count_true_cons_true, perr_cons, List.length_cons]
      simp only [↓reduceIte]
      constructor
      · intro h
        rw [pow_succ 2 q.length, pow_succ 2 (q.count true), pow_succ 3 (q.count true)] at h
        have h3 : 0 < 3 ^ q.count true := by positivity
        have hmul : 2 ^ q.count true * 3 ^ q.count true = 2 ^ q.length * 3 ^ q.count true := by
          nlinarith [Nat.mul_le_mul_right (3 ^ q.count true) hal]
        have h22 : 2 ^ q.count true = 2 ^ q.length := Nat.eq_of_mul_eq_mul_right h3 hmul
        have hcl : q.count true = q.length := Nat.pow_right_injective (le_refl 2) h22
        rw [show q.length + 1 - (q.count true + 1) = 0 by omega, hcl,
          eq_replicate_true_of_count_eq_length hcl]
        simp [List.replicate_succ]
      · intro h
        have hcl : q.count true = q.length := by
          by_contra hne
          rw [show q.length + 1 - (q.count true + 1) = (q.length - q.count true - 1) + 1 by
            omega, List.replicate_succ] at h
          simp at h
        have hq := eq_replicate_true_of_count_eq_length hcl
        have key := perr_upper_attained 0 (q.length + 1)
        rw [zero_add, List.replicate_zero, List.nil_append] at key
        rw [hq, List.count_replicate, List.length_replicate]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [List.replicate_succ, perr_cons, List.count_replicate] at key
        simpa using key


/-! ### Bounds for runs; every parity word is realized -/

/-- `3 ^ o - 2 ^ o ≤ e` for every run. -/
theorem err_lower (w : List Bool) (F : Form) : 3 ^ oddCount w F ≤ err w F + 2 ^ oddCount w F :=
  perr_lower _

/-- `e ≤ 2 ^ (l - o) (3 ^ o - 2 ^ o)` for every run, multiplied out. -/
theorem err_upper (w : List Bool) (F : Form) :
    2 ^ oddCount w F * err w F + 2 ^ w.length * 2 ^ oddCount w F ≤
      2 ^ w.length * 3 ^ oddCount w F := by
  have := perr_upper (parities w F)
  rwa [length_parities] at this

/-- Flipping the bit flips the parity of the step. -/
theorem oddB_true_ne_false (F : Form) : oddB true F ≠ oddB false F := by
  have h3 := three_pow_emod_two F.K
  intro h
  simp only [oddB, bv, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
    decide_eq_decide] at h
  omega

/-- **Every parity word is realized** from every form, by a bit word of the same length. -/
theorem exists_parities_eq (F : Form) (p : List Bool) :
    ∃ w : List Bool, w.length = p.length ∧ parities w F = p := by
  induction p generalizing F with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c q ih =>
    have hb : ∃ b, oddB b F = c := by
      by_cases h : oddB false F = c
      · exact ⟨false, h⟩
      · refine ⟨true, ?_⟩
        have := oddB_true_ne_false F
        revert this h
        cases oddB true F <;> cases oddB false F <;> cases c <;> simp
    obtain ⟨b, hb⟩ := hb
    obtain ⟨w, hw, hpw⟩ := ih (step b F)
    exact ⟨b :: w, by simp [hw], by simp [parities, hb, hpw]⟩

/-- The bit word realizing a parity word is unique. -/
theorem eq_of_parities_eq (F : Form) {w w' : List Bool} (hl : w.length = w'.length)
    (h : parities w F = parities w' F) : w = w' := by
  induction w generalizing w' F with
  | nil => cases w' with
    | nil => rfl
    | cons => simp at hl
  | cons b w ih =>
    cases w' with
    | nil => simp at hl
    | cons b' w' =>
      simp only [parities, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hbb : b = b' := by
        have := oddB_true_ne_false F
        cases b <;> cases b'
        · rfl
        · exact absurd h1.symm this
        · exact absurd h1 this
        · rfl
      subst hbb
      rw [ih (step b F) (by simpa using hl) h2]

/-- The lower bound is attained from **every** form, for every `o ≤ l`. -/
theorem exists_err_lower_eq (F : Form) {o l : ℕ} (hol : o ≤ l) :
    ∃ w : List Bool, w.length = l ∧ oddCount w F = o ∧ err w F + 2 ^ o = 3 ^ o := by
  obtain ⟨w, hw, hp⟩ :=
    exists_parities_eq F (List.replicate o true ++ List.replicate (l - o) false)
  refine ⟨w, by simp [hw]; omega, ?_, ?_⟩
  · simp [oddCount, hp, List.count_replicate]
  · rw [err, hp]; exact perr_lower_attained o (l - o)

/-- The upper bound is attained from **every** form, for every `o ≤ l`. -/
theorem exists_err_upper_eq (F : Form) {o l : ℕ} (hol : o ≤ l) :
    ∃ w : List Bool, w.length = l ∧ oddCount w F = o ∧
      2 ^ o * err w F + 2 ^ l * 2 ^ o = 2 ^ l * 3 ^ o := by
  obtain ⟨w, hw, hp⟩ :=
    exists_parities_eq F (List.replicate (l - o) false ++ List.replicate o true)
  refine ⟨w, by simp [hw]; omega, ?_, ?_⟩
  · simp [oddCount, hp, List.count_replicate]
  · rw [err, hp]
    have := perr_upper_attained (l - o) o
    rwa [Nat.sub_add_cancel hol] at this

/-! ## Identification of two forms -/

/-- `F` and `G` become equal under one word of length `l`: their pair lag is at most `l`. -/
def Ident (l : ℕ) (F G : Form) : Prop := ∃ w : List Bool, w.length = l ∧ run w F = run w G

theorem ident_zero_iff {F G : Form} : Ident 0 F G ↔ F = G := by
  constructor
  · rintro ⟨w, hw, h⟩
    rw [List.length_eq_zero_iff] at hw
    subst hw
    exact h
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

theorem Ident.symm {l : ℕ} {F G : Form} (h : Ident l F G) : Ident l G F := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, h.symm⟩

/-- Identification persists: equal forms stay equal, so the pair lag condition is monotone. -/
theorem Ident.mono {l l' : ℕ} {F G : Form} (h : Ident l F G) (hl : l ≤ l') : Ident l' F G := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w ++ List.replicate (l' - l) false, by simp [hw]; omega, ?_⟩
  rw [run_append, run_append, h]

theorem K_add_oddCount_eq {w : List Bool} {F G : Form} (h : run w F = run w G) :
    F.K + oddCount w F = G.K + oddCount w G := by
  rw [← run_K, ← run_K, h]

/-- **Identification identity**: if `run w F = run w G` then
`3 ^ o_F A_F + e_F = 3 ^ o_G A_G + e_G` (and `K_F + o_F = K_G + o_G`). -/
theorem identity_of_run_eq {w : List Bool} {F G : Form} (h : run w F = run w G) :
    3 ^ oddCount w F * F.A + err w F = 3 ^ oddCount w G * G.A + err w G := by
  have hF := affine w F
  have hG := affine w G
  rw [h] at hF
  linarith

/-- The normalized constant term `α = A / 3 ^ K`. -/
def alpha (F : Form) : ℚ := F.A / 3 ^ F.K

theorem div_three_pow_mul (a : ℚ) (K d : ℕ) : a / 3 ^ K * 3 ^ (K + d) = 3 ^ d * a := by
  rw [pow_add]; field_simp

/-- The identification identity in `α` form: `α_F - α_G = (e_G - e_F) / 3 ^ M`,
`M` the common final exponent. -/
theorem alpha_sub_of_run_eq {w : List Bool} {F G : Form} (h : run w F = run w G) :
    alpha F - alpha G = ((err w G : ℚ) - err w F) / 3 ^ (run w F).K := by
  have hKF := run_K w F
  have hKG : (run w F).K = G.K + oddCount w G := by rw [h]; exact run_K w G
  have hid : (3 : ℚ) ^ oddCount w F * F.A + err w F = 3 ^ oddCount w G * G.A + err w G := by
    exact_mod_cast identity_of_run_eq h
  unfold alpha
  rw [eq_div_iff (by positivity), sub_mul]
  nth_rewrite 1 [hKF]
  rw [div_three_pow_mul, hKG, div_three_pow_mul]
  linarith

/-- The level-aligned difference `U = 3 ^ (K* - K_F) A_F - 3 ^ (K* - K_G) A_G`, `K* = max K`;
`α_F - α_G = U / 3 ^ K*`. -/
def U (F G : Form) : ℤ := 3 ^ (max F.K G.K - F.K) * F.A - 3 ^ (max F.K G.K - G.K) * G.A

/-- The level gap `Δ = |K_F - K_G|`. -/
def gap (F G : Form) : ℕ := max F.K G.K - min F.K G.K

theorem gap_comm (F G : Form) : gap F G = gap G F := by
  unfold gap; rw [max_comm, min_comm]

theorem U_comm (F G : Form) : U G F = -U F G := by
  unfold U; rw [max_comm]; ring

theorem U_of_le {F G : Form} (hle : G.K ≤ F.K) : U F G = F.A - 3 ^ (F.K - G.K) * G.A := by
  unfold U; rw [max_eq_left hle]; simp

theorem gap_of_le {F G : Form} (hle : G.K ≤ F.K) : gap F G = F.K - G.K := by
  unfold gap; rw [max_eq_left hle, min_eq_right hle]

theorem alpha_sub_eq (F G : Form) : alpha F - alpha G = U F G / 3 ^ max F.K G.K := by
  obtain ⟨d, hd⟩ : ∃ d, max F.K G.K = F.K + d := ⟨_, (Nat.add_sub_cancel' (le_max_left _ _)).symm⟩
  obtain ⟨d', hd'⟩ : ∃ d, max F.K G.K = G.K + d :=
    ⟨_, (Nat.add_sub_cancel' (le_max_right _ _)).symm⟩
  have e1 : max F.K G.K - F.K = d := by omega
  have e2 : max F.K G.K - G.K = d' := by omega
  have hF : (F.A : ℚ) / 3 ^ F.K * 3 ^ max F.K G.K = 3 ^ d * F.A := by
    rw [hd, div_three_pow_mul]
  have hG : (G.A : ℚ) / 3 ^ G.K * 3 ^ max F.K G.K = 3 ^ d' * G.A := by
    rw [hd', div_three_pow_mul]
  unfold alpha U
  rw [e1, e2, eq_div_iff (by positivity), sub_mul, hF, hG]
  push_cast
  ring

/-- Arithmetic core for a positive level gap (`P = 2^a`, `Q = 3^a`, `p = 2^Δ`, `q = 3^Δ`). -/
theorem core_gap_arith {P Q p q L eF eG u : ℤ} (hP : 1 ≤ P) (hQP : P ≤ Q) (hp : 1 ≤ p)
    (hpq : p ≤ q) (h23 : 3 * p ≤ 2 * q) (hA : 3 * Q ≤ Q * P + 2 * P) (hL : 0 ≤ L)
    (hFlo : Q ≤ eF + P) (hFup : P * eF + L * P ≤ L * Q)
    (hGlo : Q * q ≤ eG + P * p) (hGup : P * p * eG + L * (P * p) ≤ L * (Q * q))
    (hid : Q * u = eG - eF) :
    p * |u| + p * L ≤ q * L := by
  have hQP0 : 0 < Q * P := by nlinarith
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have X1 : 0 ≤ L * Q * (P - 1) * (2 * q - 3 * p) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hL (by linarith)) (by linarith)); linarith
    have X2 : 0 ≤ L * p * (Q * P + 2 * P - 3 * Q) :=
      mul_nonneg (mul_nonneg hL (by linarith)) (by linarith)
    have X3 : 0 ≤ p * P * (Q - P) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hFlo' : p * P * Q ≤ p * P * eF + p * P * P := by
      have := mul_le_mul_of_nonneg_left hFlo (show 0 ≤ p * P by nlinarith)
      linarith
    have key : Q * P * (p * u + p * L) ≤ Q * P * (q * L) := by
      have e : Q * P * (p * u + p * L) = p * P * (eG - eF) + p * L * Q * P := by
        rw [← hid]; ring
      rw [e]
      nlinarith [hGup, hFlo', X1, X2, X3]
    exact le_of_mul_le_mul_left key hQP0
  · rw [abs_of_neg hu]
    have Y1 : 0 ≤ L * Q * P * (2 * q - 3 * p) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hL (by linarith)) (by linarith)); linarith
    have Y2 : 0 ≤ L * p * (Q * P + 2 * P - 2 * Q) :=
      mul_nonneg (mul_nonneg hL (by linarith)) (by linarith)
    have Y3 : 0 ≤ p * P * (Q * q - P * p) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have hFup' : p * (P * eF) + p * (L * P) ≤ p * (L * Q) := by
      have := mul_le_mul_of_nonneg_left hFup (show 0 ≤ p by linarith)
      linarith
    have hGlo' : p * P * (Q * q) ≤ p * P * eG + p * P * (P * p) := by
      have := mul_le_mul_of_nonneg_left hGlo (show 0 ≤ p * P by nlinarith)
      linarith
    have key : Q * P * (p * -u + p * L) ≤ Q * P * (q * L) := by
      have e : Q * P * (p * -u + p * L) = p * P * (eF - eG) + p * L * Q * P := by
        have : Q * -u = eF - eG := by linarith
        rw [← this]; ring
      rw [e]
      nlinarith [hFup', hGlo', Y1, Y2, Y3]
    exact le_of_mul_le_mul_left key hQP0

/-- Arithmetic core on one level (`P = 2^a ≥ 2`, `Q = 3^a`). -/
theorem core_same_arith {P Q L eF eG u : ℤ} (hP : 2 ≤ P) (h23 : 3 * P ≤ 2 * Q)
    (hC : 6 * Q ≤ Q * P + 6 * P) (hL : 0 ≤ L)
    (hFlo : Q ≤ eF + P) (hFup : P * eF + L * P ≤ L * Q)
    (hGlo : Q ≤ eG + P) (hGup : P * eG + L * P ≤ L * Q)
    (hid : Q * u = eG - eF) :
    6 * |u| + 2 ≤ L := by
  have hQP0 : 0 < Q * P := by nlinarith
  have Z1 : 0 ≤ L * (Q * P + 6 * P - 6 * Q) := mul_nonneg hL (by linarith)
  have Z2 : 0 ≤ P * (2 * Q - 3 * P) := mul_nonneg (by linarith) (by linarith)
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hFlo' : 6 * P * Q ≤ 6 * P * eF + 6 * P * P := by
      have := mul_le_mul_of_nonneg_left hFlo (show 0 ≤ 6 * P by linarith)
      linarith
    have key : Q * P * (6 * u + 2) ≤ Q * P * L := by
      have e : Q * P * (6 * u + 2) = 6 * P * (eG - eF) + 2 * Q * P := by rw [← hid]; ring
      rw [e]
      nlinarith [hGup, hFlo', Z1, Z2]
    exact le_of_mul_le_mul_left key hQP0
  · rw [abs_of_neg hu]
    have hGlo' : 6 * P * Q ≤ 6 * P * eG + 6 * P * P := by
      have := mul_le_mul_of_nonneg_left hGlo (show 0 ≤ 6 * P by linarith)
      linarith
    have key : Q * P * (6 * -u + 2) ≤ Q * P * L := by
      have e : Q * P * (6 * -u + 2) = 6 * P * (eF - eG) + 2 * Q * P := by
        have : Q * -u = eF - eG := by linarith
        rw [← this]; ring
      rw [e]
      nlinarith [hFup, hGlo', Z1, Z2]
    exact le_of_mul_le_mul_left key hQP0

/-! ### The oriented pair bounds -/

theorem two_pow_le_three_pow (n : ℕ) : (2 : ℤ) ^ n ≤ 3 ^ n :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem three_mul_two_pow_le {d : ℕ} (hd : 1 ≤ d) : 3 * (2 : ℤ) ^ d ≤ 2 * 3 ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have := two_pow_le_three_pow e
  rw [pow_succ, pow_succ]
  linarith

theorem aux_three (a : ℕ) : 3 * (3 : ℤ) ^ a ≤ 3 ^ a * 2 ^ a + 2 * 2 ^ a := by
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a <;> norm_num
  · have h4 : (4 : ℤ) ≤ 2 ^ a := by
      calc (4 : ℤ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
    have h3 : (0 : ℤ) < 3 ^ a := by positivity
    nlinarith

theorem aux_six {a : ℕ} (ha : 1 ≤ a) : 6 * (3 : ℤ) ^ a ≤ 3 ^ a * 2 ^ a + 6 * 2 ^ a := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a <;> norm_num
  · have h8 : (8 : ℤ) ≤ 2 ^ a := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
    have h3 : (0 : ℤ) < 3 ^ a := by positivity
    nlinarith

/-- The data of an identification with `G.K ≤ F.K`: `o_G = o_F + Δ` and `3 ^ o_F U = e_G - e_F`. -/
theorem oriented_data {w : List Bool} {F G : Form} (h : run w F = run w G) (hle : G.K ≤ F.K) :
    oddCount w G = oddCount w F + (F.K - G.K) ∧
      (3 : ℤ) ^ oddCount w F * U F G = err w G - err w F := by
  have hK := K_add_oddCount_eq h
  have hid := identity_of_run_eq h
  have hoG : oddCount w G = oddCount w F + (F.K - G.K) := by omega
  refine ⟨hoG, ?_⟩
  rw [U_of_le hle]
  rw [hoG, pow_add] at hid
  linear_combination hid

theorem gap_bound_oriented {w : List Bool} {F G : Form} (h : run w F = run w G)
    (hle : G.K ≤ F.K) (hd : 1 ≤ F.K - G.K) :
    2 ^ (F.K - G.K) * |U F G| + 2 ^ (F.K - G.K) * 2 ^ w.length ≤
      3 ^ (F.K - G.K) * 2 ^ w.length := by
  obtain ⟨hoG, hid⟩ := oriented_data h hle
  have hFlo : (3 : ℤ) ^ oddCount w F ≤ err w F + 2 ^ oddCount w F := by
    exact_mod_cast err_lower w F
  have hFup : (2 : ℤ) ^ oddCount w F * err w F + 2 ^ w.length * 2 ^ oddCount w F ≤
      2 ^ w.length * 3 ^ oddCount w F := by
    exact_mod_cast err_upper w F
  have hGlo' := err_lower w G
  have hGup' := err_upper w G
  rw [hoG] at hGlo' hGup'
  have hGlo : (3 : ℤ) ^ oddCount w F * 3 ^ (F.K - G.K) ≤
      err w G + 2 ^ oddCount w F * 2 ^ (F.K - G.K) := by
    rw [← pow_add, ← pow_add]; exact_mod_cast hGlo'
  have hGup : (2 : ℤ) ^ oddCount w F * 2 ^ (F.K - G.K) * err w G +
      2 ^ w.length * (2 ^ oddCount w F * 2 ^ (F.K - G.K)) ≤
      2 ^ w.length * (3 ^ oddCount w F * 3 ^ (F.K - G.K)) := by
    rw [pow_add, pow_add] at hGup'; exact_mod_cast hGup'
  exact core_gap_arith (one_le_pow₀ (by norm_num)) (two_pow_le_three_pow _)
    (one_le_pow₀ (by norm_num)) (two_pow_le_three_pow _) (three_mul_two_pow_le hd)
    (aux_three _) (by positivity) hFlo hFup hGlo hGup hid

theorem same_bound_oriented {w : List Bool} {F G : Form} (h : run w F = run w G)
    (hK : F.K = G.K) (hne : F ≠ G) : 6 * |U F G| + 2 ≤ 2 ^ w.length := by
  have hle : G.K ≤ F.K := hK.ge
  obtain ⟨hoG, hid⟩ := oriented_data h hle
  rw [hK, Nat.sub_self, add_zero] at hoG
  have hFlo : (3 : ℤ) ^ oddCount w F ≤ err w F + 2 ^ oddCount w F := by
    exact_mod_cast err_lower w F
  have hFup : (2 : ℤ) ^ oddCount w F * err w F + 2 ^ w.length * 2 ^ oddCount w F ≤
      2 ^ w.length * 3 ^ oddCount w F := by
    exact_mod_cast err_upper w F
  have hGlo' := err_lower w G
  have hGup' := err_upper w G
  rw [hoG] at hGlo' hGup'
  have hGlo : (3 : ℤ) ^ oddCount w F ≤ err w G + 2 ^ oddCount w F := by exact_mod_cast hGlo'
  have hGup : (2 : ℤ) ^ oddCount w F * err w G + 2 ^ w.length * 2 ^ oddCount w F ≤
      2 ^ w.length * 3 ^ oddCount w F := by
    exact_mod_cast hGup'
  rcases Nat.eq_zero_or_pos (oddCount w F) with ha | ha
  · exfalso
    apply hne
    rw [ha] at hFup hGup hid
    simp only [pow_zero, one_mul, mul_one] at hFup hGup hid
    have e1 : (0 : ℤ) ≤ err w F := Nat.cast_nonneg _
    have e2 : (0 : ℤ) ≤ err w G := Nat.cast_nonneg _
    have hU : U F G = 0 := by linarith
    rw [U_of_le hle, hK, Nat.sub_self, pow_zero, one_mul, sub_eq_zero] at hU
    exact Form.ext hU hK
  · have hP : (2 : ℤ) ≤ 2 ^ oddCount w F := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ oddCount w F := pow_le_pow_right₀ (by norm_num) ha
    exact core_same_arith hP (three_mul_two_pow_le ha) (aux_six ha) (by positivity)
      hFlo hFup hGlo hGup hid

/-! ## The sharp pair filters -/

/-- **Level-gap filter.** Identification at lag `l` forces `Δ = |K_F - K_G| ≤ l`. -/
theorem gap_le_of_ident {l : ℕ} {F G : Form} (h : Ident l F G) : gap F G ≤ l := by
  obtain ⟨w, rfl, h⟩ := h
  have hK := K_add_oddCount_eq h
  have h1 := oddCount_le w F
  have h2 := oddCount_le w G
  unfold gap
  omega

/-- **Sharp `U` filter, positive gap.** If `F`, `G` identify at lag `l` and `Δ ≥ 1`, then
`2 ^ Δ |U| + 2 ^ Δ 2 ^ l ≤ 3 ^ Δ 2 ^ l`, i.e. `|U| ≤ 2 ^ l ((3/2) ^ Δ - 1)`.
Equality holds for `gapF`, `gapG` (`gap_filter_attained`). -/
theorem abs_U_le_of_ident {l : ℕ} {F G : Form} (h : Ident l F G) (hd : 1 ≤ gap F G) :
    2 ^ gap F G * |U F G| + 2 ^ gap F G * 2 ^ l ≤ 3 ^ gap F G * 2 ^ l := by
  obtain ⟨w, rfl, h⟩ := h
  rcases le_total G.K F.K with hle | hle
  · rw [gap_of_le hle] at hd ⊢
    exact gap_bound_oriented h hle hd
  · rw [gap_comm, gap_of_le hle] at hd ⊢
    rw [← abs_neg, ← U_comm]
    exact gap_bound_oriented h.symm hle hd

/-- **Sharp `U` filter, one level.** If `F ≠ G` with `K_F = K_G` identify at lag `l`, then
`6 |U| + 2 ≤ 2 ^ l`. Equality holds for `sameF n`, `sameG n` at `l = 2 n + 1`
(`same_filter_attained`). -/
theorem abs_U_le_of_ident_same_level {l : ℕ} {F G : Form} (h : Ident l F G) (hK : F.K = G.K)
    (hne : F ≠ G) : 6 * |U F G| + 2 ≤ 2 ^ l := by
  obtain ⟨w, rfl, h⟩ := h
  exact same_bound_oriented h hK hne

/-- The coarser `U` filter of the campaign note: `|U| ≤ 2 ^ (l + 1) 3 ^ Δ`. -/
theorem abs_U_le_note {l : ℕ} {F G : Form} (h : Ident l F G) :
    |U F G| ≤ 2 ^ (l + 1) * 3 ^ gap F G := by
  have h2 : (0 : ℤ) < 2 ^ l := by positivity
  have h3 : (1 : ℤ) ≤ 3 ^ gap F G := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℤ) ^ (l + 1) = 2 * 2 ^ l := by ring
  rw [hpow]
  rcases Nat.eq_zero_or_pos (gap F G) with hd | hd
  · by_cases hFG : F = G
    · subst hFG
      unfold U
      simp only [sub_self, abs_zero]
      positivity
    · have hK : F.K = G.K := by unfold gap at hd; omega
      have := abs_U_le_of_ident_same_level h hK hFG
      have h0 : (0 : ℤ) ≤ |U F G| := abs_nonneg _
      nlinarith
  · have := abs_U_le_of_ident h hd
    have hp : (1 : ℤ) ≤ 2 ^ gap F G := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℤ) ≤ |U F G| := abs_nonneg _
    nlinarith

/-! ## The sharp alpha bounds -/

theorem div_bound_aux {V X Y Z L : ℚ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (h : Z * V + Z * L ≤ Y * L) : V / (X * Y) ≤ L / (Z * X) - L / (X * Y) := by
  have hP : 0 < Z * X * Y := by positivity
  have e1 : V / (X * Y) * (Z * X * Y) = Z * V := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have e2 : L / (Z * X) * (Z * X * Y) = Y * L := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have e3 : L / (X * Y) * (Z * X * Y) = Z * L := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  refine le_of_mul_le_mul_right ?_ hP
  rw [sub_mul, e1, e2, e3]
  linarith

/-- **Sharp alpha bound, positive gap**:
`|α_F - α_G| ≤ 2 ^ l / (2 ^ Δ 3 ^ K_min) - 2 ^ l / 3 ^ K_max`, attained. -/
theorem abs_alpha_sub_le_of_ident {l : ℕ} {F G : Form} (h : Ident l F G) (hd : 1 ≤ gap F G) :
    |alpha F - alpha G| ≤
      2 ^ l / (2 ^ gap F G * 3 ^ min F.K G.K) - 2 ^ l / 3 ^ max F.K G.K := by
  have key : (2 : ℚ) ^ gap F G * |(U F G : ℚ)| + 2 ^ gap F G * 2 ^ l ≤ 3 ^ gap F G * 2 ^ l := by
    exact_mod_cast abs_U_le_of_ident h hd
  have hmax : max F.K G.K = min F.K G.K + gap F G := by unfold gap; omega
  rw [alpha_sub_eq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 3 ^ max F.K G.K), hmax,
    pow_add]
  exact div_bound_aux (by positivity) (by positivity) (by positivity) key

/-- **Sharp alpha bound, one level**: `|α_F - α_G| ≤ (2 ^ l - 2) / (6 · 3 ^ K)` for
`F ≠ G`, `K_F = K_G = K`, attained at every odd lag. -/
theorem abs_alpha_sub_le_of_ident_same_level {l : ℕ} {F G : Form} (h : Ident l F G)
    (hK : F.K = G.K) (hne : F ≠ G) :
    |alpha F - alpha G| ≤ (2 ^ l - 2) / (6 * 3 ^ F.K) := by
  have key : 6 * |(U F G : ℚ)| + 2 ≤ 2 ^ l := by
    exact_mod_cast abs_U_le_of_ident_same_level h hK hne
  rw [alpha_sub_eq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 3 ^ max F.K G.K), ← hK,
    max_self, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (0 : ℚ) < 3 ^ F.K := by positivity
  have := mul_le_mul_of_nonneg_right (show 6 * |(U F G : ℚ)| ≤ 2 ^ l - 2 by linarith) h3.le
  linarith

/-- **Unified strict alpha bound**: `|α_F - α_G| < 2 ^ l / (2 ^ Δ 3 ^ K_min)` for every pair
identified at lag `l`. -/
theorem abs_alpha_sub_lt_of_ident {l : ℕ} {F G : Form} (h : Ident l F G) :
    |alpha F - alpha G| < 2 ^ l / (2 ^ gap F G * 3 ^ min F.K G.K) := by
  by_cases hFG : F = G
  · subst hFG
    simp only [sub_self, abs_zero]
    positivity
  rcases Nat.eq_zero_or_pos (gap F G) with hd | hd
  · have hK : F.K = G.K := by unfold gap at hd; omega
    have hle := abs_alpha_sub_le_of_ident_same_level h hK hFG
    rw [hd, pow_zero, one_mul, ← hK, min_self]
    have h3 : (0 : ℚ) < 3 ^ F.K := by positivity
    have h2 : (0 : ℚ) < 2 ^ l := by positivity
    have hlt : ((2 : ℚ) ^ l - 2) / (6 * 3 ^ F.K) < 2 ^ l / 3 ^ F.K := by
      rw [div_lt_div_iff₀ (by positivity) h3]
      nlinarith [mul_pos h2 h3]
    linarith
  · have hle := abs_alpha_sub_le_of_ident h hd
    have hpos : (0 : ℚ) < 2 ^ l / 3 ^ max F.K G.K := by positivity
    linarith

/-- The campaign note's bound `|α_F - α_G| ≤ 2 ^ l (3 ^ -K_F + 3 ^ -K_G)` holds, strictly,
for every pair identified at lag `l`: the identification identity is proved, not assumed. -/
theorem abs_alpha_sub_lt_note {l : ℕ} {F G : Form} (h : Ident l F G) :
    |alpha F - alpha G| < 2 ^ l * (1 / 3 ^ F.K + 1 / 3 ^ G.K) := by
  have h1 := abs_alpha_sub_lt_of_ident h
  have h2 : (2 : ℚ) ^ l / (2 ^ gap F G * 3 ^ min F.K G.K) ≤ 2 ^ l * (1 / 3 ^ min F.K G.K) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h3 : (1 : ℚ) / 3 ^ min F.K G.K ≤ 1 / 3 ^ F.K + 1 / 3 ^ G.K := by
    rcases le_total F.K G.K with hle | hle
    · rw [min_eq_left hle]
      have : (0 : ℚ) ≤ 1 / 3 ^ G.K := by positivity
      linarith
    · rw [min_eq_right hle]
      have : (0 : ℚ) ≤ 1 / 3 ^ F.K := by positivity
      linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ 2 ^ l)
  linarith

/-! ## The decidable candidate filter -/

/-- The **lag-`l` candidate filter** of a pair: equal, or `Δ ≤ l` and the sharp `U` bound of
its level gap. Decidable; every pair identified at lag `l` passes it. -/
def Candidate (l : ℕ) (F G : Form) : Prop :=
  F = G ∨ (gap F G ≤ l ∧
    (1 ≤ gap F G → 2 ^ gap F G * |U F G| + 2 ^ gap F G * 2 ^ l ≤ 3 ^ gap F G * 2 ^ l) ∧
    (gap F G = 0 → 6 * |U F G| + 2 ≤ 2 ^ l))

instance (l : ℕ) (F G : Form) : Decidable (Candidate l F G) := by
  unfold Candidate; infer_instance

/-- **Soundness of the filter**: identified pairs are candidates. -/
theorem candidate_of_ident {l : ℕ} {F G : Form} (h : Ident l F G) : Candidate l F G := by
  by_cases hFG : F = G
  · exact Or.inl hFG
  · refine Or.inr ⟨gap_le_of_ident h, fun hd => abs_U_le_of_ident h hd, fun hd => ?_⟩
    have hK : F.K = G.K := by unfold gap at hd; omega
    exact abs_U_le_of_ident_same_level h hK hFG

/-! ## Sharpness: both filters are attained -/

theorem step_false_of_even' {A : ℤ} {K : ℕ} (h : A % 2 = 0) :
    step false ⟨A, K⟩ = ⟨A / 2, K⟩ := by
  have hb : oddB false ⟨A, K⟩ = false := by
    rw [oddB_eq_false_iff]; simpa [bv] using h
  rw [step_of_even hb]; simp [bv]

theorem step_false_of_odd' {A : ℤ} {K : ℕ} (h : A % 2 = 1) :
    step false ⟨A, K⟩ = ⟨(3 * A + 1) / 2, K + 1⟩ := by
  have hb : oddB false ⟨A, K⟩ = true := by
    rw [oddB_eq_true_iff]; simpa [bv] using h
  rw [step_of_odd hb]; simp [bv]

/-- `n` even steps: `⟨2 ^ n x, K⟩ ↦ ⟨x, K⟩`. -/
theorem run_replicate_false_two_pow_mul (n : ℕ) (x : ℤ) (K : ℕ) :
    run (List.replicate n false) ⟨2 ^ n * x, K⟩ = ⟨x, K⟩ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have e : (2 : ℤ) ^ (n + 1) * x = 2 * (2 ^ n * x) := by ring
    rw [List.replicate_succ, run_cons, e, step_false_of_even' (by omega),
      show 2 * (2 ^ n * x) / 2 = 2 ^ n * x by omega, ih]

/-- `n` odd steps: `⟨2 ^ n x - 1, K⟩ ↦ ⟨3 ^ n x - 1, K + n⟩`. -/
theorem run_replicate_false_two_pow_mul_sub_one (n : ℕ) (x : ℤ) (K : ℕ) :
    run (List.replicate n false) ⟨2 ^ n * x - 1, K⟩ = ⟨3 ^ n * x - 1, K + n⟩ := by
  induction n generalizing x K with
  | zero => simp
  | succ n ih =>
    have e : (2 : ℤ) ^ (n + 1) * x - 1 = 2 * (2 ^ n * x) - 1 := by ring
    rw [List.replicate_succ, run_cons, e, step_false_of_odd' (by omega)]
    have e2 : (3 * (2 * (2 ^ n * x) - 1) + 1) / 2 = 2 ^ n * (3 * x) - 1 := by
      have : 3 * (2 * (2 ^ n * x) - 1) + 1 = 2 * (2 ^ n * (3 * x) - 1) := by ring
      rw [this]; omega
    rw [e2, ih]
    congr 1 <;> ring

/-- The extremal pair of gap `d` at lag `r + d`, level `K` and parameter `t`. -/
def gapF (K d r : ℕ) (t : ℤ) : Form := ⟨2 ^ (r + d) * (3 ^ d * t - 1), K + d⟩

/-- The partner of `gapF`. -/
def gapG (K d r : ℕ) (t : ℤ) : Form := ⟨2 ^ r * (2 ^ d * t - 1), K⟩

theorem ident_gapF_gapG (K d r : ℕ) (t : ℤ) : Ident (r + d) (gapF K d r t) (gapG K d r t) := by
  refine ⟨List.replicate (r + d) false, by simp, ?_⟩
  rw [gapF, gapG, run_replicate_false_two_pow_mul, List.replicate_add, run_append,
    run_replicate_false_two_pow_mul, run_replicate_false_two_pow_mul_sub_one]

theorem gap_gapF_gapG (K d r : ℕ) (t : ℤ) : gap (gapF K d r t) (gapG K d r t) = d := by
  rw [gap_of_le (by simp [gapF, gapG])]
  simp [gapF, gapG]

theorem U_gapF_gapG (K d r : ℕ) (t : ℤ) :
    U (gapF K d r t) (gapG K d r t) = 2 ^ r * (3 ^ d - 2 ^ d) := by
  rw [U_of_le (by simp [gapF, gapG])]
  simp only [gapF, gapG, Nat.add_sub_cancel_left]
  ring

/-- **The positive-gap filter is attained** for every gap `d`, lag `r + d ≥ d`, level `K` and
parameter `t`; with `r = 0` the gap filter `Δ ≤ l` is attained too. -/
theorem gap_filter_attained (K d r : ℕ) (t : ℤ) :
    Ident (r + d) (gapF K d r t) (gapG K d r t) ∧ gap (gapF K d r t) (gapG K d r t) = d ∧
      2 ^ d * |U (gapF K d r t) (gapG K d r t)| + 2 ^ d * 2 ^ (r + d) = 3 ^ d * 2 ^ (r + d) := by
  refine ⟨ident_gapF_gapG K d r t, gap_gapF_gapG K d r t, ?_⟩
  rw [U_gapF_gapG, abs_of_nonneg]
  · ring
  · have := two_pow_le_three_pow d
    have : (0 : ℤ) ≤ 2 ^ r := by positivity
    nlinarith

theorem four_pow_emod_three (k : ℕ) : (4 : ℤ) ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; rfl

theorem four_pow_eq (n : ℕ) : (4 : ℤ) ^ n = 2 ^ (2 * n) := by
  rw [pow_mul]; norm_num

/-- The one-level extremal pair: `(4 ^ (n + 1) - 1) / 3 = 1 + 4 + ⋯ + 4 ^ n` at level `K`. -/
def sameF (n K : ℕ) : Form := ⟨(4 ^ (n + 1) - 1) / 3, K⟩

/-- The partner `4 ^ n` of `sameF n K`. -/
def sameG (n K : ℕ) : Form := ⟨4 ^ n, K⟩

theorem ident_sameF_sameG (n K : ℕ) : Ident (2 * n + 1) (sameF n K) (sameG n K) := by
  refine ⟨List.replicate (2 * n + 1) false, by simp, ?_⟩
  have h3 := four_pow_emod_three (n + 1)
  have hm : 3 * ((4 ^ (n + 1) - 1) / 3) = (4 : ℤ) ^ (n + 1) - 1 := by omega
  have h4 : (4 : ℤ) ^ (n + 1) = 2 * (2 ^ (2 * n) * 2) := by rw [pow_succ, four_pow_eq]; ring
  have hL : run (List.replicate (2 * n + 1) false) (sameF n K) = ⟨2, K + 1⟩ := by
    rw [List.replicate_succ, run_cons, sameF, step_false_of_odd' (by omega)]
    have : (3 * ((4 ^ (n + 1) - 1) / 3) + 1) / 2 = (2 : ℤ) ^ (2 * n) * 2 := by
      rw [hm, h4]; omega
    rw [this, run_replicate_false_two_pow_mul]
  have hR : run (List.replicate (2 * n + 1) false) (sameG n K) = ⟨2, K + 1⟩ := by
    rw [List.replicate_succ', run_append, sameG, four_pow_eq,
      show (2 : ℤ) ^ (2 * n) = 2 ^ (2 * n) * 1 by ring, run_replicate_false_two_pow_mul,
      run_cons, run_nil, step_false_of_odd' (by norm_num)]
    norm_num
  rw [hL, hR]

theorem U_sameF_sameG (n K : ℕ) : 3 * U (sameF n K) (sameG n K) = 4 ^ n - 1 := by
  have h3 := four_pow_emod_three (n + 1)
  have hp : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
  rw [U_of_le (F := sameF n K) (G := sameG n K) (le_refl K)]
  simp only [sameF, sameG, Nat.sub_self, pow_zero, one_mul]
  omega

theorem sameF_ne_sameG {n : ℕ} (hn : 1 ≤ n) (K : ℕ) : sameF n K ≠ sameG n K := by
  intro h
  have hU := U_sameF_sameG n K
  rw [h] at hU
  have h0 : U (sameG n K) (sameG n K) = 0 := by unfold U; ring
  have h4 : (4 : ℤ) ≤ 4 ^ n := by
    calc (4 : ℤ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  omega

/-- **The one-level filter is attained at every odd lag** `2 n + 1`, `n ≥ 1`. -/
theorem same_filter_attained (n K : ℕ) :
    Ident (2 * n + 1) (sameF n K) (sameG n K) ∧ (sameF n K).K = (sameG n K).K ∧
      6 * |U (sameF n K) (sameG n K)| + 2 = 2 ^ (2 * n + 1) := by
  refine ⟨ident_sameF_sameG n K, rfl, ?_⟩
  have hU := U_sameF_sameG n K
  have h1 : (1 : ℤ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℤ) ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num, mul_comm]
  rw [abs_of_nonneg (by omega), h2]
  omega

/-- On one level, distinct forms need lag at least `3` to identify. -/
theorem three_le_of_ident_same_level {l : ℕ} {F G : Form} (h : Ident l F G) (hK : F.K = G.K)
    (hne : F ≠ G) : 3 ≤ l := by
  have hb := abs_U_le_of_ident_same_level h hK hne
  have hU : U F G ≠ 0 := by
    intro h0
    rw [U_of_le hK.ge, hK, Nat.sub_self, pow_zero, one_mul, sub_eq_zero] at h0
    exact hne (Form.ext h0 hK)
  have h1 : 1 ≤ |U F G| := Int.one_le_abs hU
  by_contra hl
  have h4 : (2 : ℤ) ^ l ≤ 4 :=
    calc (2 : ℤ) ^ l ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 := by norm_num
  omega

/-- **Even lag, one level**: by integrality the filter improves to `6 |U| + 4 ≤ 2 ^ (2 m)`,
attained by `sameFEven`, `sameGEven` (`same_filter_attained_even`). -/
theorem abs_U_le_of_ident_same_level_even {m : ℕ} {F G : Form} (h : Ident (2 * m) F G)
    (hK : F.K = G.K) (hne : F ≠ G) : 6 * |U F G| + 4 ≤ 2 ^ (2 * m) := by
  have hb := abs_U_le_of_ident_same_level h hK hne
  have h3 : (2 : ℤ) ^ (2 * m) % 3 = 1 := by rw [← four_pow_eq]; exact four_pow_emod_three m
  omega

/-- The doubled one-level pair, extremal at the even lag `2 n + 2`. -/
def sameFEven (n K : ℕ) : Form := ⟨2 * ((4 ^ (n + 1) - 1) / 3), K⟩

/-- The partner `2 · 4 ^ n` of `sameFEven n K`. -/
def sameGEven (n K : ℕ) : Form := ⟨2 * 4 ^ n, K⟩

theorem sameFEven_ne_sameGEven {n : ℕ} (hn : 1 ≤ n) (K : ℕ) : sameFEven n K ≠ sameGEven n K := by
  intro h
  apply sameF_ne_sameG hn K
  have hA := congrArg Form.A h
  simp only [sameFEven, sameGEven] at hA
  ext
  · simp only [sameF, sameG]; omega
  · rfl

/-- **The even-lag one-level filter is attained at every even lag** `2 n + 2`, `n ≥ 1`
(with `sameFEven_ne_sameGEven`). Together with `same_filter_attained`, the bound
`|U| ≤ ⌊(2 ^ l - 2) / 6⌋` for distinct one-level pairs is attained at every lag `l ≥ 3`. -/
theorem same_filter_attained_even (n K : ℕ) :
    Ident (2 * n + 2) (sameFEven n K) (sameGEven n K) ∧
      (sameFEven n K).K = (sameGEven n K).K ∧
      6 * |U (sameFEven n K) (sameGEven n K)| + 4 = 2 ^ (2 * n + 2) := by
  refine ⟨?_, rfl, ?_⟩
  · obtain ⟨w, hw, hrun⟩ := ident_sameF_sameG n K
    refine ⟨false :: w, by simp [hw], ?_⟩
    rw [run_cons, run_cons, sameFEven, sameGEven, step_false_of_even' (by omega),
      step_false_of_even' (by omega)]
    have e1 : 2 * ((4 ^ (n + 1) - 1) / 3) / 2 = ((4 : ℤ) ^ (n + 1) - 1) / 3 := by omega
    have e2 : 2 * 4 ^ n / 2 = (4 : ℤ) ^ n := by omega
    rw [e1, e2]
    exact hrun
  · have hU := U_sameF_sameG n K
    have hU' : U (sameFEven n K) (sameGEven n K) = 2 * U (sameF n K) (sameG n K) := by
      rw [U_of_le (F := sameFEven n K) (G := sameGEven n K) (le_refl K),
        U_of_le (F := sameF n K) (G := sameG n K) (le_refl K)]
      simp only [sameFEven, sameGEven, sameF, sameG, Nat.sub_self, pow_zero, one_mul]
      ring
    have h1 : (1 : ℤ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ^ (2 * n + 2) = 4 * 4 ^ n := by
      rw [pow_add, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num, mul_comm]
    rw [hU', abs_of_nonneg (by omega), h2]
    omega

/-! ## Closure certificates for a family of forms

A family `F : ι → Form` (the components of a cell) with initial merges `Init`. Running one
word `w` on all forms merges the cells whose forms coincide. `LagConn F Init t x y` says that
`x` and `y` are joined by a chain of initial merges and pairs of pair lag at most `t`: for the
two roots it is the statement `h(S) ≤ t` of the campaign note. -/

section Closure

variable {ι : Type*}

/-- Cells merged after the word `w`: the equivalence generated by the initial merges and by
the pairs whose forms coincide after `w`. -/
def Merged (F : ι → Form) (Init : ι → ι → Prop) (w : List Bool) : ι → ι → Prop :=
  Relation.EqvGen (fun x y => Init x y ∨ run w (F x) = run w (F y))

/-- Cells joined by initial merges and pairs identified at lag `t` (`h ≤ t`). -/
def LagConn (F : ι → Form) (Init : ι → ι → Prop) (t : ℕ) : ι → ι → Prop :=
  Relation.EqvGen (fun x y => Init x y ∨ Ident t (F x) (F y))

/-- Cells joined by initial merges and lag-`t` candidate pairs: the decidable over-approximation
of `LagConn`. -/
def CandConn (F : ι → Form) (Init : ι → ι → Prop) (t : ℕ) : ι → ι → Prop :=
  Relation.EqvGen (fun x y => Init x y ∨ Candidate t (F x) (F y))

variable {F : ι → Form} {Init : ι → ι → Prop}

/-- Merges persist under extension of the word. -/
theorem merged_append {u : List Bool} {x y : ι} (v : List Bool) (h : Merged F Init u x y) :
    Merged F Init (u ++ v) x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b (hab | hab)
  · exact Or.inl hab
  · exact Or.inr (by rw [run_append, run_append, hab])

theorem lagConn_mono {s t : ℕ} (hst : s ≤ t) {x y : ι} (h : LagConn F Init s x y) :
    LagConn F Init t x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b (hab | hab)
  · exact Or.inl hab
  · exact Or.inr (hab.mono hst)

/-- **Closure bounds `h`**: cells merged by a word of length `l` are lag-`l` connected. So
`h(S) ≤` the closure lag along every word. -/
theorem lagConn_of_merged {w : List Bool} {x y : ι} (h : Merged F Init w x y) :
    LagConn F Init w.length x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b (hab | hab)
  · exact Or.inl hab
  · exact Or.inr ⟨w, rfl, hab⟩

/-- Lag connection implies candidate connection. -/
theorem candConn_of_lagConn {t : ℕ} {x y : ι} (h : LagConn F Init t x y) :
    CandConn F Init t x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b (hab | hab)
  · exact Or.inl hab
  · exact Or.inr (candidate_of_ident hab)

/-- **Descendants.** Merging under `u ++ v` makes the pair lag-`|v|` connected in the
descendant family `run u ∘ F`, whose initial merges are the merges after `u`. -/
theorem lagConn_descendant {u v : List Bool} {x y : ι} (h : Merged F Init (u ++ v) x y) :
    LagConn (fun z => run u (F z)) (Merged F Init u) v.length x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b (hab | hab)
  · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl hab))
  · refine Or.inr ⟨v, rfl, ?_⟩
    rw [← run_append, ← run_append]
    exact hab

/-- At lag `0` the descendant connection is the merge after `u`. -/
theorem merged_of_lagConn_zero {u : List Bool} {x y : ι}
    (h : LagConn (fun z => run u (F z)) (Merged F Init u) 0 x y) : Merged F Init u x y := by
  unfold LagConn at h
  induction h with
  | rel a b hab =>
    rcases hab with hab | hab
    · exact hab
    · exact Relation.EqvGen.rel _ _ (Or.inr (ident_zero_iff.1 hab))
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Prefix (descendant) certificate.** If for every prefix `u` of length `k ≤ L` the
descendant family `run u ∘ F` does not connect `x` and `y` at lag `L - k`, then no word of
length at most `L` merges them: the closure lag is at least `k + min_u h(S_u)`. -/
theorem not_merged_of_prefix_cert {k L : ℕ} (hkL : k ≤ L) {x y : ι}
    (hcert : ∀ u : List Bool, u.length = k →
      ¬ LagConn (fun z => run u (F z)) (Merged F Init u) (L - k) x y)
    {w : List Bool} (hw : w.length ≤ L) : ¬ Merged F Init w x y := by
  intro h
  obtain ⟨w', hw'k, hw'L, h'⟩ :
      ∃ w' : List Bool, k ≤ w'.length ∧ w'.length ≤ L ∧ Merged F Init w' x y :=
    ⟨w ++ List.replicate (k - w.length) false, by simp; omega, by simp; omega,
      merged_append _ h⟩
  have h'' : Merged F Init (w'.take k ++ w'.drop k) x y := by
    rw [List.take_append_drop]; exact h'
  refine hcert (w'.take k) (by simp; omega) (lagConn_mono ?_ (lagConn_descendant h''))
  simp; omega

/-- **Exactness at full depth.** Some word of length `L` merges `x` and `y` iff some
descendant along a prefix of length `L` connects them at lag `0`; so the prefix certificate
loses nothing when `k = L`. -/
theorem exists_merged_iff_prefix (L : ℕ) {x y : ι} :
    (∃ w : List Bool, w.length = L ∧ Merged F Init w x y) ↔
      ∃ u : List Bool, u.length = L ∧
        LagConn (fun z => run u (F z)) (Merged F Init u) 0 x y := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    have h' : Merged F Init (w ++ []) x y := by rw [List.append_nil]; exact h
    exact lagConn_descendant h'
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, merged_of_lagConn_zero h⟩

/-- A colouring constant along every generating pair is constant on the generated
equivalence. -/
theorem col_eq_of_eqvGen {α β : Type*} {r : α → α → Prop} (col : α → β)
    (hr : ∀ a b, r a b → col a = col b) {x y : α} (h : Relation.EqvGen r x y) :
    col x = col y := by
  induction h with
  | rel a b hab => exact hr a b hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Cut certificate.** A colouring constant along every initial merge and every lag-`t`
candidate pair separates any two cells it colours differently: they are not lag-`t`
connected (`h > t`). For finite `ι` both hypotheses are decidable. -/
theorem not_lagConn_of_cut {β : Type*} {t : ℕ} (col : ι → β)
    (hInit : ∀ a b, Init a b → col a = col b)
    (hcand : ∀ a b, Candidate t (F a) (F b) → col a = col b) {x y : ι} (hxy : col x ≠ col y) :
    ¬ LagConn F Init t x y := by
  intro h
  refine hxy (col_eq_of_eqvGen col ?_ (candConn_of_lagConn h))
  rintro a b (hab | hab)
  · exact hInit a b hab
  · exact hcand a b hab

/-- **Closure-free certificate.** Under a cut certificate at lag `t`, no word of length at
most `t` merges the separated cells. -/
theorem not_merged_of_cut {β : Type*} {t : ℕ} (col : ι → β)
    (hInit : ∀ a b, Init a b → col a = col b)
    (hcand : ∀ a b, Candidate t (F a) (F b) → col a = col b) {x y : ι} (hxy : col x ≠ col y)
    {w : List Bool} (hw : w.length ≤ t) : ¬ Merged F Init w x y := fun h =>
  not_lagConn_of_cut col hInit hcand hxy (lagConn_mono hw (lagConn_of_merged h))

/-- **Worked example.** With no initial merges, the forms `s` and `1 + s` are merged by no word
of length at most `2`: a cut certificate at lag `2`, checked by `decide`. The word
`[false, false, true]` of length `3` merges them, so the certificate is sharp here. -/
theorem merged_zero_one_example :
    (∀ w : List Bool, w.length ≤ 2 →
      ¬ Merged (ι := Fin 2) ![⟨0, 0⟩, ⟨1, 0⟩] (fun _ _ => False) w 0 1) ∧
    Merged (ι := Fin 2) ![⟨0, 0⟩, ⟨1, 0⟩] (fun _ _ => False) [false, false, true] 0 1 :=
  ⟨fun _ hw => not_merged_of_cut (t := 2) (fun i : Fin 2 => i) (by decide) (by decide)
    (by decide) hw, Relation.EqvGen.rel _ _ (Or.inr (by decide))⟩

end Closure

end CollatzConjecture.HorizonSharpAlpha
