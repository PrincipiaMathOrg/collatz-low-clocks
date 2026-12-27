import Collatz.Community.Ledger.VarlenGamma
import Collatz.Ledger.SignedShortcutClock

/-!
# S-weighted steering potential at mu = 3/13 (and lambda = 9/2)

Delegate lean-856c1a133157. Paper source: thinking-b n-c3eb5d940e (script
audit/verify_thinking_b_mu_eighth.py, exact Fraction). This follows the abstract form of
`LambdaTwoPotential` (lean-e491ba8ab4fb), where the classification and the finite check are
explicit hypotheses.

A block is a returning word with `S ∈ [8, 25]` shortcut steps and `A` odd steps. Its score is
`25 A - 6 S`. `V` is the minimal block score of an odd residue mod `2^26`: the levels are
`0, -1, -2, -3, -4, -7, -8, -9, -10`, and otherwise the residue is covered (`V ≤ -11`). The
classification certificate (lean-f60de97913eb) and the finite check over near residues and
all lifts (landing `base + 3^A 2^(26-S) t mod 2^26`, n-a24d98f016) are hypotheses here and are
not duplicated.

* (A) `mu = 3/13`: `13 Φ` by level is `100, 100, 100, 75, 50, 75, 75, 50, 0`, and `0` when
  covered. Each block satisfies `13 (score + (3/13) S + Φ(landing) - Φ(m)) ≤ 0`.
* (B) `lambda = 9/2`: `2 Φ` by level is `17, 17, 17, 17, 7, 14, 17, 17, 17`, and `0` when
  covered. Each block satisfies `2 (score + Φ(landing) - Φ(m)) ≤ -9`.

Proved here:
* `covered_score`: for `S ∈ [8, 25]`, a covered score `≤ -11` is `≤ -13`, and then
  `325 A - 75 S ≤ -100` (equality at `A = 5, S = 23`). This closes the covered case of both
  potentials analytically.
* `exists_chain`: a generic telescoping chain, `a A_tot - b S_tot ≤ -d n + P`, for any
  potential in `[0, P]`.
* `mu_chain`: `325 A_tot ≤ 75 S_tot + 100`, i.e. `A/S ≤ 3/13 + 4/(13 S)`.
  `lambda_chain`: `1250 A_tot ≤ 291 S_tot + 425`.
* `mu_contraction`: `S - A log₂ 3 ≥ (1649/2600) S - 317/650`, from
  `VarlenGamma.logb_two_three_lt`. The limiting Gamma is `2600/1649 < 1.57672`
  (`gamma_rational_guard`).
* `mu_orbit`: the same bound along a real shortcut orbit, when blocks are orbit segments
  returning to odd values.

Not proved here: the classification, the finite check, and the extraction of the steering
route constant from the contraction exponent.
-/

namespace CollatzConjecture.SWeightedMuPotential

open Finset

/-! ## Potential tables -/

/-- `13 Φ` for `mu = 3/13`, by `V` level; `0` on level `-10` and when covered. -/
def phi13 (v : ℤ) : ℤ :=
  if v = 0 ∨ v = -1 ∨ v = -2 then 100
  else if v = -3 ∨ v = -7 ∨ v = -8 then 75
  else if v = -4 ∨ v = -9 then 50
  else 0

/-- `2 Φ` for `lambda = 9/2`, by `V` level; `0` when covered. -/
def phi2 (v : ℤ) : ℤ :=
  if v = -4 then 7
  else if v = -7 then 14
  else if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 ∨ v = -8 ∨ v = -9 ∨ v = -10 then 17
  else 0

theorem phi13_table :
    phi13 0 = 100 ∧ phi13 (-1) = 100 ∧ phi13 (-2) = 100 ∧ phi13 (-3) = 75 ∧
      phi13 (-4) = 50 ∧ phi13 (-7) = 75 ∧ phi13 (-8) = 75 ∧ phi13 (-9) = 50 ∧
      phi13 (-10) = 0 := by
  simp [phi13]

theorem phi2_table :
    phi2 0 = 17 ∧ phi2 (-1) = 17 ∧ phi2 (-2) = 17 ∧ phi2 (-3) = 17 ∧
      phi2 (-4) = 7 ∧ phi2 (-7) = 14 ∧ phi2 (-8) = 17 ∧ phi2 (-9) = 17 ∧
      phi2 (-10) = 17 := by
  simp [phi2]

theorem phi13_bounds (v : ℤ) : 0 ≤ phi13 v ∧ phi13 v ≤ 100 := by
  unfold phi13
  split_ifs <;> omega

theorem phi2_bounds (v : ℤ) : 0 ≤ phi2 v ∧ phi2 v ≤ 17 := by
  unfold phi2
  split_ifs <;> omega

theorem phi13_covered {v : ℤ} (hv : v ≤ -11) : phi13 v = 0 := by
  unfold phi13
  split_ifs <;> omega

theorem phi2_covered {v : ℤ} (hv : v ≤ -11) : phi2 v = 0 := by
  unfold phi2
  split_ifs <;> omega

/-! ## The covered case -/

/-- For `S ∈ [8, 25]`, a block score `25 A - 6 S ≤ -11` is at most `-13`, and the
`mu`-weighted score `325 A - 75 S = 13 (score + (3/13) S)` is at most `-100`. -/
theorem covered_score {A S : ℕ} (hS8 : 8 ≤ S) (hS25 : S ≤ 25)
    (h : 25 * (A : ℤ) - 6 * S ≤ -11) :
    25 * (A : ℤ) - 6 * S ≤ -13 ∧ 325 * (A : ℤ) - 75 * S ≤ -100 := by
  constructor <;> interval_cases S <;> omega

/-- The covered case of (A): `13 (score + (3/13) S + Φ(landing) - Φ(m)) ≤ 0`. -/
theorem mu_block_covered {A S : ℕ} {v w : ℤ} (hv : v ≤ -11) (hS8 : 8 ≤ S) (hS25 : S ≤ 25)
    (h : 25 * (A : ℤ) - 6 * S ≤ -11) :
    13 * (25 * (A : ℤ) - 6 * S) + 3 * S + phi13 w - phi13 v ≤ 0 := by
  have h1 := (covered_score hS8 hS25 h).2
  have h2 := (phi13_bounds w).2
  rw [phi13_covered hv]
  omega

/-- The covered case of (B): `2 (score + Φ(landing) - Φ(m)) ≤ -9`. -/
theorem lambda_block_covered {A S : ℕ} {v w : ℤ} (hv : v ≤ -11) (hS8 : 8 ≤ S)
    (hS25 : S ≤ 25) (h : 25 * (A : ℤ) - 6 * S ≤ -11) :
    2 * (25 * (A : ℤ) - 6 * S) + phi2 w - phi2 v ≤ -9 := by
  have h1 := (covered_score hS8 hS25 h).1
  have h2 := (phi2_bounds w).2
  rw [phi2_covered hv]
  omega

/-- The binding covered constraint of (A) (n-c3eb5d940e §2): the covered extreme
`A = 5, S = 23` landing at a level with `13 Φ = 100` gives difference exactly `0`. The value
`-13 + 23 mu` is `-100/13` (the delegate text has `-104/13`, which is a typo; the note's
final sum `-13 + 69/13 + 100/13 = 0` is right). -/
theorem mu_binding :
    13 * (25 * (5 : ℤ) - 6 * 23) + 3 * 23 + 100 - 0 = 0 ∧
      (-13 : ℚ) + 23 * (3 / 13) = -100 / 13 ∧ (-13 : ℚ) + 69 / 13 + 100 / 13 = 0 := by
  norm_num

/-! ## Generic chain -/

/-- Telescoping along a chain chosen block by block. If every state has a block
`Block m S A m'` with `S ∈ [8, 25]` and `a A - b S + pot m' - pot m ≤ -d`, and
`0 ≤ pot ≤ P`, then from any state there are `n` consecutive blocks with
`a A_tot - b S_tot ≤ -d n + P`. -/
theorem exists_chain {M : Type*} (Block : M → ℕ → ℕ → M → Prop) (pot : M → ℤ)
    {a b d P : ℤ} (hpot : ∀ m, 0 ≤ pot m ∧ pot m ≤ P)
    (hblock : ∀ m, ∃ (S A : ℕ) (m' : M), Block m S A m' ∧ 8 ≤ S ∧ S ≤ 25 ∧
      a * A - b * S + pot m' - pot m ≤ -d)
    (m : M) (n : ℕ) :
    ∃ (S A : ℕ → ℕ) (ms : ℕ → M), ms 0 = m ∧
      (∀ i < n, Block (ms i) (S i) (A i) (ms (i + 1)) ∧ 8 ≤ S i ∧ S i ≤ 25) ∧
      a * (∑ i ∈ range n, (A i : ℤ)) - b * (∑ i ∈ range n, (S i : ℤ)) ≤
        -d * n + P := by
  choose fS fA next hB using hblock
  refine ⟨fun i => fS (next^[i] m), fun i => fA (next^[i] m), fun i => next^[i] m, rfl,
    fun i _ => ?_, ?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']
    exact ⟨(hB _).1, (hB _).2.1, (hB _).2.2.1⟩
  · have tele : ∀ k : ℕ,
        a * (∑ i ∈ range k, (fA (next^[i] m) : ℤ)) -
            b * (∑ i ∈ range k, (fS (next^[i] m) : ℤ)) ≤
          -d * k + pot m - pot (next^[k] m) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ, mul_add, mul_add, Function.iterate_succ_apply']
        have hk := (hB (next^[k] m)).2.2.2
        push_cast
        linarith
    have h0 := (hpot m).2
    have hn := (hpot (next^[n] m)).1
    linarith [tele n]

/-! ## (A) mu = 3/13 and (B) lambda = 9/2 -/

/-- (A): if every state has a block that is either covered (`V ≤ -11`, score `≤ -11`) or
passes the near check `13 (score + (3/13) S + Φ(landing) - Φ(m)) ≤ 0`, then every state
starts `n`-block chains with `325 A_tot ≤ 75 S_tot + 100`, i.e. `A/S ≤ 3/13 + 4/(13 S)`. -/
theorem mu_chain {M : Type*} (Block : M → ℕ → ℕ → M → Prop) (level : M → ℤ)
    (hblock : ∀ m, ∃ (S A : ℕ) (m' : M), Block m S A m' ∧ 8 ≤ S ∧ S ≤ 25 ∧
      ((level m ≤ -11 ∧ 25 * (A : ℤ) - 6 * S ≤ -11) ∨
        13 * (25 * (A : ℤ) - 6 * S) + 3 * S + phi13 (level m') - phi13 (level m) ≤ 0))
    (m : M) (n : ℕ) :
    ∃ (S A : ℕ → ℕ) (ms : ℕ → M), ms 0 = m ∧
      (∀ i < n, Block (ms i) (S i) (A i) (ms (i + 1)) ∧ 8 ≤ S i ∧ S i ≤ 25) ∧
      325 * (∑ i ∈ range n, A i) ≤ 75 * (∑ i ∈ range n, S i) + 100 := by
  have hb : ∀ m, ∃ (S A : ℕ) (m' : M), Block m S A m' ∧ 8 ≤ S ∧ S ≤ 25 ∧
      325 * (A : ℤ) - 75 * S + phi13 (level m') - phi13 (level m) ≤ -0 := by
    intro m
    obtain ⟨S, A, m', hBl, h8, h25, hc⟩ := hblock m
    refine ⟨S, A, m', hBl, h8, h25, ?_⟩
    rcases hc with ⟨hv, hs⟩ | hnear
    · have := mu_block_covered (w := level m') hv h8 h25 hs
      omega
    · omega
  obtain ⟨S, A, ms, h0, hch, hsum⟩ :=
    exists_chain Block (fun m => phi13 (level m)) (fun m => phi13_bounds (level m)) hb m n
  refine ⟨S, A, ms, h0, hch, ?_⟩
  have : (325 * (∑ i ∈ range n, A i) : ℕ) ≤ (75 * (∑ i ∈ range n, S i) + 100 : ℕ) := by
    have h := hsum
    zify
    push_cast at h ⊢
    linarith
  exact this

/-- (B): the same with the lambda = 9/2 potential gives `1250 A_tot ≤ 291 S_tot + 425`,
i.e. `A/S ≤ 291/1250 + 17/(50 S)`. -/
theorem lambda_chain {M : Type*} (Block : M → ℕ → ℕ → M → Prop) (level : M → ℤ)
    (hblock : ∀ m, ∃ (S A : ℕ) (m' : M), Block m S A m' ∧ 8 ≤ S ∧ S ≤ 25 ∧
      ((level m ≤ -11 ∧ 25 * (A : ℤ) - 6 * S ≤ -11) ∨
        2 * (25 * (A : ℤ) - 6 * S) + phi2 (level m') - phi2 (level m) ≤ -9))
    (m : M) (n : ℕ) :
    ∃ (S A : ℕ → ℕ) (ms : ℕ → M), ms 0 = m ∧
      (∀ i < n, Block (ms i) (S i) (A i) (ms (i + 1)) ∧ 8 ≤ S i ∧ S i ≤ 25) ∧
      1250 * (∑ i ∈ range n, A i) ≤ 291 * (∑ i ∈ range n, S i) + 425 := by
  have hb : ∀ m, ∃ (S A : ℕ) (m' : M), Block m S A m' ∧ 8 ≤ S ∧ S ≤ 25 ∧
      50 * (A : ℤ) - 12 * S + phi2 (level m') - phi2 (level m) ≤ -9 := by
    intro m
    obtain ⟨S, A, m', hBl, h8, h25, hc⟩ := hblock m
    refine ⟨S, A, m', hBl, h8, h25, ?_⟩
    rcases hc with ⟨hv, hs⟩ | hnear
    · have := lambda_block_covered (w := level m') hv h8 h25 hs
      omega
    · omega
  obtain ⟨S, A, ms, h0, hch, hsum⟩ :=
    exists_chain Block (fun m => phi2 (level m)) (fun m => phi2_bounds (level m)) hb m n
  refine ⟨S, A, ms, h0, hch, ?_⟩
  have hSle : (∑ i ∈ range n, (S i : ℤ)) ≤ 25 * n := by
    have h := sum_le_sum (s := range n) (f := fun i => (S i : ℤ)) (g := fun _ => (25 : ℤ))
      (fun i hi => by exact_mod_cast (hch i (mem_range.mp hi)).2.2)
    simpa [mul_comm] using h
  zify
  linarith

/-! ## Contraction exponent and Gamma -/

/-- (A) in real form: `S - A log₂ 3 ≥ (1649/2600) S - 317/650`, from the ledger bound
`log₂ 3 < 317/200` (`VarlenGamma.logb_two_three_lt`). -/
theorem mu_contraction {A S : ℕ} (h : 325 * A ≤ 75 * S + 100) :
    (1649 / 2600 : ℝ) * S - 317 / 650 ≤ S - A * Real.logb 2 3 := by
  have hA : (325 : ℝ) * A ≤ 75 * S + 100 := by exact_mod_cast h
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hθ : (A : ℝ) * Real.logb 2 3 ≤ A * (317 / 200) :=
    mul_le_mul_of_nonneg_left VarlenGamma.logb_two_three_lt.le hA0
  linarith

/-- (B) in real form: `S - A log₂ 3 ≥ (157753/250000) S - 5389/10000`. -/
theorem lambda_contraction {A S : ℕ} (h : 1250 * A ≤ 291 * S + 425) :
    (157753 / 250000 : ℝ) * S - 5389 / 10000 ≤ S - A * Real.logb 2 3 := by
  have hA : (1250 : ℝ) * A ≤ 291 * S + 425 := by exact_mod_cast h
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hθ : (A : ℝ) * Real.logb 2 3 ≤ A * (317 / 200) :=
    mul_le_mul_of_nonneg_left VarlenGamma.logb_two_three_lt.le hA0
  linarith

/-- (A) as a ratio: `A/S ≤ 3/13 + 4/(13 S)`. -/
theorem mu_ratio {A S : ℕ} (hS : 0 < S) (h : 325 * A ≤ 75 * S + 100) :
    (A : ℝ) / S ≤ 3 / 13 + 4 / (13 * S) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hA : (325 : ℝ) * A ≤ 75 * S + 100 := by exact_mod_cast h
  rw [div_le_iff₀ hS', add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hS'.ne']
  linarith

/-- Exact rational guards: the limiting Gammas `1/(1 - r · 317/200)` are `2600/1649 < 1.57672`
for (A) and `250000/157753 < 1.5848` for (B), with route limits `1/(2 (1 + Gamma))` above
`0.19404` and `0.19344`. -/
theorem gamma_rational_guard :
    (1 : ℚ) / (1 - 3 / 13 * (317 / 200)) = 2600 / 1649 ∧
      (2600 : ℚ) / 1649 < 157672 / 100000 ∧
      (19404 : ℚ) / 100000 < 1 / (2 * (1 + 2600 / 1649)) ∧
      (1 : ℚ) / (1 - 291 / 1250 * (317 / 200)) = 250000 / 157753 ∧
      (250000 : ℚ) / 157753 < 15848 / 10000 ∧
      (19344 : ℚ) / 100000 < 1 / (2 * (1 + 250000 / 157753)) := by
  norm_num

/-! ## Along a shortcut orbit -/

/-- Iterating a chain of orbit blocks: the landing is `T^[S_tot] m` and the odd count of the
whole segment is `A_tot`. -/
theorem orbit_of_chain {S A : ℕ → ℕ} {ms : ℕ → ℕ} {m n : ℕ} (h0 : ms 0 = m)
    (h : ∀ i < n, shortcutStep^[S i] (ms i) = ms (i + 1) ∧
      shortcutOddCount (S i) (ms i) = A i) :
    shortcutStep^[∑ i ∈ range n, S i] m = ms n ∧
      shortcutOddCount (∑ i ∈ range n, S i) m = ∑ i ∈ range n, A i := by
  induction n with
  | zero => simp [h0, shortcutOddCount]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨h1, h2⟩ := h n (Nat.lt_succ_self n)
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ, add_comm (∑ i ∈ range n, S i) (S n), Function.iterate_add_apply,
        ih1, h1]
    · rw [sum_range_succ, sum_range_succ, shortcutOddCount_add, ih2, ih1, h2]

/-- (A) along the shortcut orbit. Suppose every odd `m` has a block of `S ∈ [8, 25]` shortcut
steps returning to an odd value, which is covered (`level m ≤ -11`, score `≤ -11`) or passes
the near check. Then every odd `m` and every `n` give a segment length `S_tot ≥ 8 n` with
`325 o(S_tot, m) ≤ 75 S_tot + 100` and
`S_tot - o(S_tot, m) log₂ 3 ≥ (1649/2600) S_tot - 317/650`. -/
theorem mu_orbit (level : ℕ → ℤ)
    (hblock : ∀ m, ¬Even m → ∃ S : ℕ, 8 ≤ S ∧ S ≤ 25 ∧ ¬Even (shortcutStep^[S] m) ∧
      ((level m ≤ -11 ∧ 25 * (shortcutOddCount S m : ℤ) - 6 * S ≤ -11) ∨
        13 * (25 * (shortcutOddCount S m : ℤ) - 6 * S) + 3 * S +
          phi13 (level (shortcutStep^[S] m)) - phi13 (level m) ≤ 0))
    {m : ℕ} (hm : ¬Even m) (n : ℕ) :
    ∃ St : ℕ, 8 * n ≤ St ∧ 325 * shortcutOddCount St m ≤ 75 * St + 100 ∧
      (1649 / 2600 : ℝ) * St - 317 / 650 ≤ St - shortcutOddCount St m * Real.logb 2 3 := by
  let Block : {x : ℕ // ¬Even x} → ℕ → ℕ → {x : ℕ // ¬Even x} → Prop :=
    fun x S A y => shortcutStep^[S] x.1 = y.1 ∧ shortcutOddCount S x.1 = A
  have hb : ∀ x : {x : ℕ // ¬Even x}, ∃ (S A : ℕ) (y : {x : ℕ // ¬Even x}),
      Block x S A y ∧ 8 ≤ S ∧ S ≤ 25 ∧
      ((level x.1 ≤ -11 ∧ 25 * (A : ℤ) - 6 * S ≤ -11) ∨
        13 * (25 * (A : ℤ) - 6 * S) + 3 * S + phi13 (level y.1) - phi13 (level x.1) ≤ 0) := by
    intro x
    obtain ⟨S, h8, h25, hodd, hc⟩ := hblock x.1 x.2
    exact ⟨S, shortcutOddCount S x.1, ⟨_, hodd⟩, ⟨rfl, rfl⟩, h8, h25, hc⟩
  obtain ⟨S, A, ms, h0, hch, hsum⟩ :=
    mu_chain Block (fun x => level x.1) hb ⟨m, hm⟩ n
  have horb := orbit_of_chain (ms := fun i => (ms i).1) (m := m) (n := n)
    (by rw [h0]) (fun i hi => (hch i hi).1)
  have hS8 : 8 * n ≤ ∑ i ∈ range n, S i := by
    have h := sum_le_sum (s := range n) (f := fun _ => 8) (g := S)
      (fun i hi => (hch i (mem_range.mp hi)).2.1)
    simpa [mul_comm] using h
  refine ⟨∑ i ∈ range n, S i, hS8, ?_, ?_⟩
  · rw [horb.2]
    exact hsum
  · rw [horb.2]
    exact mu_contraction hsum

#print axioms CollatzConjecture.SWeightedMuPotential.covered_score
#print axioms CollatzConjecture.SWeightedMuPotential.mu_binding
#print axioms CollatzConjecture.SWeightedMuPotential.orbit_of_chain
#print axioms CollatzConjecture.SWeightedMuPotential.exists_chain
#print axioms CollatzConjecture.SWeightedMuPotential.mu_chain
#print axioms CollatzConjecture.SWeightedMuPotential.lambda_chain
#print axioms CollatzConjecture.SWeightedMuPotential.mu_contraction
#print axioms CollatzConjecture.SWeightedMuPotential.lambda_contraction
#print axioms CollatzConjecture.SWeightedMuPotential.mu_ratio
#print axioms CollatzConjecture.SWeightedMuPotential.gamma_rational_guard
#print axioms CollatzConjecture.SWeightedMuPotential.mu_orbit

end CollatzConjecture.SWeightedMuPotential
