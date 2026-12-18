import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.OriginalSparseSourceAncestorLift
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice
import Collatz.Community.Ledger.OriginalSparseRow18717Normalization
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-!
# Arbitrarily long smaller-source predecessors on the merged classes of row 18717

Part lean-6aa2801dfcef, formalizing the cofinal constructor of findings n-109aae1ec8
(@kelvinleung) at the unchanged original sparse rank `OneFamilyChainEndToEnd.V`, with the literal
original fee `196609 x ≤ B`.

Paper row 18717: source `n = 113994523 + 107495424 t`, parent `B = 196608 n + 212362`,
`g₀ = T^14 n = 410843669 + 3^18 t`; the upper arm is at `g₀ - 1` at clock 30
(`AdjacentMergeRow18717.upper_thirty`).

* Blocks pulled back from the model `3709` (`113994523 ≡ 3709 [MOD 3^8]`): each block has
  `2^a x ≡ 4 [MOD 9]`, `a ∈ {2,4,6}`; `T^(clk h) (chain h + 2^(clk h) v) = 3709 + 3^h v`
  (`chain_reach`) and `3^h chain h ≤ 2^(clk h) 3709` (`chain_le`).
* The odd-run lift `y = lift h N v = 2^N (Z+1)/3^N - 1` with `Z = chain h + 2^(clk h) v` and
  `3^N ∣ Z + 1`: `T^(clk h + N) y = 3709 + 3^h v` (`lift_reach`), `0 < y` (`lift_pos`), and, when
  `2^(clk h + N + 1) < 3^(h + N)`, `2 y < n`, hence `196609 y < B` (`lift_half`, `lift_fee`).
  `N = runLen h = 2 (clk h + 2)` is admissible (`runLen_grow`).
* Merged phase `(i,k)`: `phaseNum i t = 3^i (g₀ - 2) + 3·4^i = 4^i 2^k q` with
  `q % 4 = 3^k % 4`. Then `i` synchronized normalizations and `adjacent_merge` give
  `T^(32+2i+k) (9B-1) = T^(16+2i+k) n` (`merged_upper`).
* The forced source prefix through clock `16+2i+k` is noncontracting whenever
  `2^(16+2i+k) ≤ 3^(10+i+k)` (`source_slopes`). For `i ≤ 3`, `k ≥ 1` this excludes exactly
  `(2,1)`, `(3,1)` and `(3,2)` (`realizable_iff`).
* `cofinal`: for every cutoff `H` (`h = max H 8`) and every realizable merged phase, one dyadic and
  one ternary class of cofactors contains arbitrarily large `t` with `Live n`
  (`FullHorizonOccupancy.progression_iff`), hence `Sparse B`
  (`OriginalSparseSharpSourcePrice.row18717_exact`).
* `four_facts`: on every member, `0 < y`, `196609 y < B`, `T^(clk h + N) y = n`, and no `x < n`
  reaches `n` at a clock `≤ H` (`OriginalSparseSourceAncestorLift.no_smaller_predecessor_through_lift`
  with `model3709`). `clock_gt`: `H < clk h + N`.
* `stepOn`, `stepOn_lifted`: literal original `StepOn` from the lower clock-29 payment, the paid
  source label and the merged upper meeting. `stepOn_covered` adds
  `OriginalSparseRow18717Normalization.Deleted` and `AdjacentMergeRow18717.MergeParent`, with the
  exact retained comparisons for both open steps.

The families are selected by congruences; nothing here gives a share of `S`. On row 18717,
`OriginalSparseRow18717Normalization` already deletes every phase with `i ≥ 1` and the phase-zero
`k = 1` exit, so the new deletions are cofinal subfamilies of the merged phase-zero classes `k ≥ 2`.
-/

namespace CollatzConjecture.OriginalSparseRow18717LongPredecessor

open Function FullHorizonOccupancy TriplingOneFamilySparseRequests
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (label_of_sourceWallet sourceWallet_of_fee)
open OriginalSparseSharpSourcePrice (row18717_exact)
open OriginalSparseSourceAncestorLift (model3709 no_smaller_predecessor_through_lift)
open OriginalSparseComponentSeparation (BoundedOutsideOne)
open OneFamilyResidual (StepOn)
open TriplingForwardBandResidual (ResidualBand)
open AdjacentMergeRow18717 (adjacent_merge upper_thirty source_fourteen lower_twentynine slope14)

/-! ## 0. Shortcut steps -/

private theorem step_even (N : ℕ) : shortcutStep (2*N) = N := by
  unfold shortcutStep
  rw [if_pos (even_two_mul N)]
  omega

private theorem step_odd (N : ℕ) : shortcutStep (2*N+1) = 3*N+2 := by
  unfold shortcutStep
  rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N))]
  omega

private theorem halvings : ∀ b c : ℕ, shortcutStep^[b] (2^b*c) = c
  | 0, c => by simp
  | b+1, c => by
    rw [iterate_succ_apply, show 2^(b+1)*c = 2*(2^b*c) by ring, step_even, halvings b c]

private theorem slope_even (k N : ℕ) : shortcutSlope (k+1) (2*N) = shortcutSlope k N := by
  rw [shortcutSlope, if_pos (even_two_mul N), step_even, one_mul]

private theorem slope_odd (k N : ℕ) :
    shortcutSlope (k+1) (2*N+1) = 3*shortcutSlope k (3*N+2) := by
  rw [shortcutSlope, if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N)), step_odd]

/-! ## 1. Odd blocks pulled back from the model `3709`

For a positive `x` with `x % 3 = 1` the exponent `a = blockExp x ∈ {2,4,6}` satisfies
`2^a x ≡ 4 [MOD 9]`. The preceding block starts at `back x = (2^a x - 1)/3`, which is odd and
again `1 mod 3`; it takes one odd shortcut and then `a - 1` halvings to reach `x`. -/

/-- The block exponent: `2^blockExp x * x ≡ 4 [MOD 9]` whenever `x % 3 = 1`. -/
def blockExp (x : ℕ) : ℕ := if x % 9 = 1 then 2 else if x % 9 = 4 then 6 else 4

/-- The start of the block preceding `x`. -/
def back (x : ℕ) : ℕ := (2^blockExp x*x - 1)/3

/-- `chain h`: the start after pulling `h` blocks back from the model `3709`. -/
def chain : ℕ → ℕ
  | 0 => 3709
  | j+1 => back (chain j)

/-- `clk h`: the clock of the pulled-back suffix from `chain h` down to `3709`. -/
def clk : ℕ → ℕ
  | 0 => 0
  | j+1 => clk j + blockExp (chain j)

theorem blockExp_pos (x : ℕ) : 1 ≤ blockExp x := by
  unfold blockExp
  split_ifs <;> omega

theorem blockExp_mod {x : ℕ} (hx : x % 3 = 1) : 2^blockExp x*x % 9 = 4 := by
  have h9 : x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 := by omega
  rcases h9 with h | h | h
  · have e : blockExp x = 2 := by simp [blockExp, h]
    rw [e, show (2:ℕ)^2 = 4 by norm_num]
    omega
  · have e : blockExp x = 6 := by simp [blockExp, h]
    rw [e, show (2:ℕ)^6 = 64 by norm_num]
    omega
  · have e : blockExp x = 4 := by simp [blockExp, h]
    rw [e, show (2:ℕ)^4 = 16 by norm_num]
    omega

theorem back_spec {x : ℕ} (hx : x % 3 = 1) :
    3*back x + 1 = 2^blockExp x*x ∧ back x % 3 = 1 ∧ back x % 2 = 1 := by
  have hm := blockExp_mod hx
  have h2 : 2 ∣ 2^blockExp x*x :=
    Dvd.dvd.mul_right (dvd_pow_self 2 (by have := blockExp_pos x; omega)) x
  have hb : back x = (2^blockExp x*x - 1)/3 := rfl
  generalize 2^blockExp x*x = X at hm h2 hb ⊢
  omega

/-- One block, shifted by `2^a w`, lands on `x + 3 w`. -/
theorem block_step {x : ℕ} (hx : x % 3 = 1) (w : ℕ) :
    shortcutStep^[blockExp x] (back x + 2^blockExp x*w) = x + 3*w := by
  obtain ⟨h3, -, hodd⟩ := back_spec hx
  obtain ⟨b, hb⟩ : ∃ b, blockExp x = b+1 := ⟨blockExp x - 1, by have := blockExp_pos x; omega⟩
  rw [hb] at h3 ⊢
  have e0 : back x + 2^(b+1)*w = 2*(back x / 2 + 2^b*w) + 1 := by
    rw [show 2^(b+1)*w = 2*(2^b*w) by ring]
    omega
  have e1 : 3*(back x / 2 + 2^b*w) + 2 = 2^b*(x+3*w) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    calc 2*(3*(back x / 2 + 2^b*w) + 2) = 3*(2*(back x / 2) + 1) + 1 + 3*(2*(2^b*w)) := by ring
      _ = 3*back x + 1 + 3*(2*(2^b*w)) := by rw [show 2*(back x / 2) + 1 = back x by omega]
      _ = 2^(b+1)*x + 3*(2*(2^b*w)) := by rw [h3]
      _ = 2*(2^b*(x+3*w)) := by ring
  rw [iterate_succ_apply, e0, step_odd, e1, halvings]

theorem chain_mod : ∀ j, chain j % 3 = 1
  | 0 => by decide
  | j+1 => (back_spec (chain_mod j)).2.1

theorem chain_odd (j : ℕ) : chain (j+1) % 2 = 1 := (back_spec (chain_mod j)).2.2

/-- Each block has at least one shortcut: `h ≤ clk h`. -/
theorem clk_ge : ∀ h, h ≤ clk h
  | 0 => by simp [clk]
  | j+1 => by
    have h1 := clk_ge j
    have h2 := blockExp_pos (chain j)
    show j + 1 ≤ clk j + blockExp (chain j)
    omega

/-- The pulled-back suffix, shifted by `2^(clk h) v`, ends at `3709 + 3^h v`. -/
theorem chain_reach : ∀ h v, shortcutStep^[clk h] (chain h + 2^clk h*v) = 3709 + 3^h*v
  | 0, v => by simp [chain, clk]
  | h+1, v => by
    have hx := chain_mod h
    change shortcutStep^[clk h + blockExp (chain h)]
      (back (chain h) + 2^(clk h + blockExp (chain h))*v) = 3709 + 3^(h+1)*v
    rw [iterate_add_apply,
      show 2^(clk h + blockExp (chain h))*v = 2^blockExp (chain h)*(2^clk h*v) by ring,
      block_step hx, show 3*(2^clk h*v) = 2^clk h*(3*v) by ring, chain_reach h (3*v)]
    ring

/-- The nonnegative offset of the pulled-back word: `3^h chain h ≤ 2^(clk h) 3709`. -/
theorem chain_le : ∀ h, 3^h*chain h ≤ 2^clk h*3709
  | 0 => by simp [chain, clk]
  | h+1 => by
    have h3 := (back_spec (chain_mod h)).1
    have ih := chain_le h
    change 3^(h+1)*back (chain h) ≤ 2^(clk h + blockExp (chain h))*3709
    calc 3^(h+1)*back (chain h) = 3^h*(3*back (chain h)) := by ring
      _ ≤ 3^h*(2^blockExp (chain h)*chain h) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^blockExp (chain h)*(3^h*chain h) := by ring
      _ ≤ 2^blockExp (chain h)*(2^clk h*3709) := Nat.mul_le_mul_left _ ih
      _ = 2^(clk h + blockExp (chain h))*3709 := by ring

/-! ## 2. The odd-run lift: `y = 2^N (Z+1)/3^N - 1`

For `n = 3709 + 3^h v` put `Z = chain h + 2^(clk h) v`, so `T^(clk h) Z = n`. When
`3^N ∣ Z + 1`, the number `y = 2^N (Z+1)/3^N - 1` takes `N` odd shortcuts to `Z`. -/

/-- The lifted predecessor. -/
def lift (h N v : ℕ) : ℕ := 2^N*((chain h + 2^clk h*v + 1)/3^N) - 1

/-- `T^(clk h + N) y = n`. -/
theorem lift_reach {h N v : ℕ} (hdiv : 3^N ∣ chain h + 2^clk h*v + 1) :
    shortcutStep^[clk h + N] (lift h N v) = 3709 + 3^h*v := by
  obtain ⟨m, hm⟩ := hdiv
  have hm' : (chain h + 2^clk h*v + 1)/3^N = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m (by positivity)
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm
      omega
    · exact h0
  have h1 : 0 < 2^N*m := Nat.mul_pos (by positivity) hpos
  have hodd : AllOddShortcutPrefix N (2^N*m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one ⟨m, by omega⟩
  have key := shortcutIterate_add_one_of_allOdd hodd
  rw [show 2^N*m - 1 + 1 = 2^N*m by omega] at key
  have hrun : shortcutStep^[N] (2^N*m - 1) + 1 = 3^N*m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^N by positivity)
    rw [key]
    ring
  unfold lift
  rw [hm', iterate_add_apply, show shortcutStep^[N] (2^N*m - 1) = chain h + 2^clk h*v by omega]
  exact chain_reach h v

/-- `y > 0`. -/
theorem lift_pos {h N v : ℕ} (hN : 1 ≤ N) (hdiv : 3^N ∣ chain h + 2^clk h*v + 1) :
    0 < lift h N v := by
  obtain ⟨m, hm⟩ := hdiv
  have hm' : (chain h + 2^clk h*v + 1)/3^N = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m (by positivity)
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm
      omega
    · exact h0
  have h2 : 2 ≤ 2^N := by
    calc (2:ℕ) = 2^1 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN
  have : 2 ≤ 2^N*m := le_trans h2 (Nat.le_mul_of_pos_right _ hpos)
  unfold lift
  rw [hm']
  omega

/-- `2 y < n`: the slope `2^(N + clk h)/3^(N + h)` is below `1/2`. -/
theorem lift_half {h N v : ℕ} (hgrow : 2^(clk h + N + 1) < 3^(h + N))
    (hdiv : 3^N ∣ chain h + 2^clk h*v + 1) :
    2*lift h N v < 3709 + 3^h*v := by
  obtain ⟨m, hm⟩ := hdiv
  have hm' : (chain h + 2^clk h*v + 1)/3^N = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m (by positivity)
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm
      omega
    · exact h0
  have h1 : 0 < 2^N*m := Nat.mul_pos (by positivity) hpos
  have hy : lift h N v + 1 = 2^N*m := by
    unfold lift
    rw [hm']
    omega
  -- the exact identity, then the offset bound of the pulled-back word
  have hA : 3^h*3^N*(lift h N v + 1) ≤ 2^(clk h + N)*(3709 + 3^h*v) + 2^N*3^h := by
    rw [hy]
    calc 3^h*3^N*(2^N*m) = 2^N*(3^h*(3^N*m)) := by ring
      _ = 2^N*(3^h*chain h) + 2^N*(3^h*(2^clk h*v)) + 2^N*3^h := by rw [← hm]; ring
      _ ≤ 2^N*(2^clk h*3709) + 2^N*(3^h*(2^clk h*v)) + 2^N*3^h := by
          have := Nat.mul_le_mul_left (2^N) (chain_le h)
          omega
      _ = 2^(clk h + N)*(3709 + 3^h*v) + 2^N*3^h := by ring
  have hG : 2^N*3^h ≤ 3^h*3^N := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) N)
  have hX : 2*2^(clk h + N) < 3^h*3^N := by
    rw [← pow_add, show 2*2^(clk h + N) = 2^(clk h + N + 1) by ring]
    exact hgrow
  have hn : 0 < 3709 + 3^h*v := by omega
  suffices hs : 2*(lift h N v + 1) < 3709 + 3^h*v + 2 by omega
  generalize 3709 + 3^h*v = n at hA hn ⊢
  generalize 3^h*3^N = A at hA hG hX
  generalize 2^(clk h + N) = X at hA hX
  generalize 2^N*3^h = G at hA hG
  generalize lift h N v + 1 = Y at hA ⊢
  -- `2 A Y ≤ 2 X n + 2 G < A n + 2 A`
  have h5 : (2*X)*n < A*n := Nat.mul_lt_mul_of_pos_right hX hn
  have e3 : (2*X)*n = 2*(X*n) := by ring
  rw [e3] at h5
  have h6 : A*(2*Y) < A*(n+2) := by
    have e1 : A*(2*Y) = 2*(A*Y) := by ring
    have e2 : A*(n+2) = A*n + 2*A := by ring
    rw [e1, e2]
    omega
  exact Nat.lt_of_mul_lt_mul_left h6

/-- The literal original fee: `196609 y < B = 196608 n + 212362`. -/
theorem lift_fee {h N v : ℕ} (hgrow : 2^(clk h + N + 1) < 3^(h + N))
    (hdiv : 3^N ∣ chain h + 2^clk h*v + 1) :
    196609*lift h N v < 196608*(3709 + 3^h*v) + 212362 := by
  have := lift_half hgrow hdiv
  omega

/-- An explicit admissible odd-run length: `N = 2 (clk h + 2)`. -/
def runLen (h : ℕ) : ℕ := 2*(clk h + 2)

theorem runLen_pos (h : ℕ) : 1 ≤ runLen h := by
  unfold runLen
  omega

theorem runLen_grow (h : ℕ) (hh : 1 ≤ h) : 2^(clk h + runLen h + 1) < 3^(h + runLen h) := by
  unfold runLen
  calc (2:ℕ)^(clk h + 2*(clk h + 2) + 1) ≤ 2^(3*(clk h + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8^(clk h + 2) := by rw [pow_mul]; norm_num
    _ ≤ 9^(clk h + 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = 3^(2*(clk h + 2)) := by rw [pow_mul]; norm_num
    _ < 3^(h + 2*(clk h + 2)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
/-! ## 3. The merged phases `(i,k)` of row 18717

On `n = 113994523 + 107495424 t` the source reaches `g₀ = T^14 n = 410843669 + 3^18 t` and the
upper arm reaches `g₀ - 1` at clock 30. While `g ≡ 2 [MOD 4]`, two shortcuts send the adjacent pair
`(g, g-1)` to `((3g+2)/4, (3g+2)/4 - 1)`. Phase `(i,k)` is merged when
`3^i (g₀ - 2) + 3·4^i = 4^i 2^k q` with `q % 4 = 3^k % 4`: then `g_i + 1 = 2^k q`. -/

/-- The phase numerator `3^i (g₀ - 2) + 3·4^i`. -/
def phaseNum (i t : ℕ) : ℕ := 3^i*(410843667 + 3^18*t) + 3*4^i

private theorem normalize_step (i g X : ℕ)
    (h : 3^(i+1)*(g-2) + 3*4^(i+1) = 4^(i+1)*X) :
    ∃ a, g - 2 = 4*a ∧ 3^i*(3*a+2-2) + 3*4^i = 4^i*X := by
  have hd : 4 ∣ 3^(i+1)*(g-2) := by
    have e : 3^(i+1)*(g-2) + 4*(3*4^i) = 4*(4^i*X) := by
      calc 3^(i+1)*(g-2) + 4*(3*4^i) = 3^(i+1)*(g-2) + 3*4^(i+1) := by ring
        _ = 4^(i+1)*X := h
        _ = 4*(4^i*X) := by ring
    omega
  have h4 : 4 ∣ g - 2 := by
    have hodd3 : 3^(i+1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have hm : (3^(i+1) % 4) * ((g-2) % 4) % 4 = 0 := by
      rw [← Nat.mul_mod]
      omega
    have h34 : 3^(i+1) % 4 = 1 ∨ 3^(i+1) % 4 = 3 := by omega
    rcases h34 with h34 | h34 <;> rw [h34] at hm <;> omega
  obtain ⟨a, ha⟩ := h4
  refine ⟨a, ha, ?_⟩
  rw [show 3*a+2-2 = 3*a by omega]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
  calc 4*(3^i*(3*a) + 3*4^i) = 3^(i+1)*(4*a) + 3*4^(i+1) := by ring
    _ = 3^(i+1)*(g-2) + 3*4^(i+1) := by rw [ha]
    _ = 4^(i+1)*X := h
    _ = 4*(4^i*X) := by ring

/-- `i` synchronized normalizations of the adjacent pair. -/
theorem normalize : ∀ (i g X : ℕ), 2 ≤ g → 3^i*(g-2) + 3*4^i = 4^i*X →
    shortcutStep^[2*i] g = X - 1 ∧ shortcutStep^[2*i] (g-1) = X - 2
  | 0, g, X, _, h => by
    simp only [pow_zero, one_mul, Nat.mul_zero, iterate_zero, id_eq] at h ⊢
    omega
  | i+1, g, X, hg, h => by
    obtain ⟨a, ha, h'⟩ := normalize_step i g X h
    have hg' : g = 4*a+2 := by omega
    obtain ⟨ih1, ih2⟩ := normalize i (3*a+2) X (by omega) h'
    have t1 : shortcutStep^[2] g = 3*a+2 := by
      rw [hg', show 4*a+2 = 2*(2*a+1) by ring]
      show shortcutStep (shortcutStep (2*(2*a+1))) = 3*a+2
      rw [step_even, step_odd]
    have t2 : shortcutStep^[2] (g-1) = 3*a+2-1 := by
      rw [hg', show 4*a+2-1 = 2*(2*a)+1 by omega]
      show shortcutStep (shortcutStep (2*(2*a)+1)) = 3*a+2-1
      rw [step_odd, show 3*(2*a)+2 = 2*(3*a+1) by ring, step_even]
      omega
    rw [show 2*(i+1) = 2*i+2 by ring, iterate_add_apply shortcutStep (2*i) 2 g,
      iterate_add_apply shortcutStep (2*i) 2 (g-1), t1, t2]
    exact ⟨ih1, ih2⟩

/-- The slopes along the normalizations: `shortcutSlope r g = 3^(r/2)` for `r ≤ 2i`. -/
theorem normalize_slope : ∀ (i g X : ℕ), 2 ≤ g → 3^i*(g-2) + 3*4^i = 4^i*X →
    ∀ r ≤ 2*i, shortcutSlope r g = 3^(r/2)
  | 0, g, X, _, _ => by
    intro r hr
    rw [show r = 0 by omega]
    simp [shortcutSlope]
  | i+1, g, X, hg, h => by
    obtain ⟨a, ha, h'⟩ := normalize_step i g X h
    have hg' : g = 2*(2*a+1) := by omega
    intro r hr
    rw [hg']
    rcases r with _ | _ | r
    · simp [shortcutSlope]
    · rw [slope_even]
      simp [shortcutSlope]
    · rw [slope_even, slope_odd, normalize_slope i (3*a+2) X (by omega) h' r (by omega),
        show (r+1+1)/2 = r/2+1 by omega, pow_succ]
      ring

/-- The merged upper arm meets the source: `T^(32+2i+k)(9B-1) = T^(16+2i+k) n`. -/
theorem merged_upper {t i k q : ℕ} (hk : 1 ≤ k) (hph : phaseNum i t = 4^i*(2^k*q))
    (hq : q % 4 = 3^k % 4) :
    shortcutStep^[32+2*i+k] (9*(196608*(113994523+107495424*t)+212362)-1) =
      shortcutStep^[16+2*i+k] (113994523+107495424*t) := by
  have hnorm : 3^i*(410843669 + 3^18*t - 2) + 3*4^i = 4^i*(2^k*q) := by
    rw [show 410843669 + 3^18*t - 2 = 410843667 + 3^18*t by omega]
    exact hph
  obtain ⟨hs, hu⟩ := normalize i (410843669 + 3^18*t) (2^k*q) (by omega) hnorm
  rw [show 410843669 + 3^18*t - 1 = 410843668 + 3^18*t by omega] at hu
  rw [show 32+2*i+k = (k+2) + (2*i+30) by ring, iterate_add_apply shortcutStep (k+2) (2*i+30),
    iterate_add_apply shortcutStep (2*i) 30, upper_thirty, hu,
    show 16+2*i+k = (k+2) + (2*i+14) by ring, iterate_add_apply shortcutStep (k+2) (2*i+14),
    iterate_add_apply shortcutStep (2*i) 14, source_fourteen, hs]
  exact adjacent_merge k q hk hq

/-! ## 4. The forced source prefix is noncontracting exactly on the realizable phases -/

private theorem slope_odd_run : ∀ (l c : ℕ), 0 < c → shortcutSlope l (2^l*c - 1) = 3^l
  | 0, c, _ => by simp [shortcutSlope]
  | l+1, c, hc => by
    have hX : 0 < 2^l*c := Nat.mul_pos (by positivity) hc
    have e0 : 2^(l+1)*c - 1 = 2*(2^l*c - 1)+1 := by
      rw [show 2^(l+1)*c = 2*(2^l*c) by ring]
      omega
    have e1 : 3*(2^l*c - 1)+2 = 2^l*(3*c) - 1 := by
      rw [show 2^l*(3*c) = 3*(2^l*c) by ring]
      omega
    rw [e0, slope_odd, e1, slope_odd_run l (3*c) (by omega), pow_succ]
    ring

/-- The slopes of the merged exit `2^k q - 1`: an odd run of length `k`, then `EE`. -/
private theorem exit_slopes {k q : ℕ} (hq : q % 4 = 3^k % 4) :
    (∀ l ≤ k, shortcutSlope l (2^k*q - 1) = 3^l) ∧
      shortcutSlope (k+1) (2^k*q - 1) = 3^k ∧ shortcutSlope (k+2) (2^k*q - 1) = 3^k := by
  have hq0 : 0 < q := by
    have : 3^k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  have hrun : ∀ l ≤ k, shortcutSlope l (2^k*q - 1) = 3^l := by
    intro l hl
    rw [show 2^k*q = 2^l*(2^(k-l)*q) by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hl]]
    exact slope_odd_run l _ (Nat.mul_pos (by positivity) hq0)
  -- the exit value after the run: `T^k (2^k q - 1) = 3^k q - 1`, and `3^k q ≡ 1 [MOD 4]`
  have h1 : 0 < 2^k*q := Nat.mul_pos (by positivity) hq0
  have hodd : AllOddShortcutPrefix k (2^k*q - 1) :=
    allOddShortcutPrefix_of_dvd_add_one ⟨q, by omega⟩
  have key := shortcutIterate_add_one_of_allOdd hodd
  rw [show 2^k*q - 1 + 1 = 2^k*q by omega] at key
  have hexit : shortcutStep^[k] (2^k*q - 1) + 1 = 3^k*q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^k by positivity)
    rw [key]
    ring
  have h4 : 3^k*q % 4 = 1 := by
    have h3 : 3^k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    rw [Nat.mul_mod, hq]
    have : 3^k % 4 = 1 ∨ 3^k % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  obtain ⟨c, hc⟩ : ∃ c, shortcutStep^[k] (2^k*q - 1) = 2*(2*c) := ⟨(3^k*q - 1)/4, by omega⟩
  refine ⟨hrun, ?_, ?_⟩
  · rw [shortcutSlope_add, hrun k le_rfl, hc, slope_even]
    simp [shortcutSlope]
  · rw [shortcutSlope_add, hrun k le_rfl, hc, slope_even, slope_even]
    simp [shortcutSlope]

private theorem base_slopes : ∀ j : Fin 15, 2^(j : ℕ) ≤ shortcutSlope (j : ℕ) 113994523 := by
  decide +kernel

private theorem norm_bounds : ∀ r : Fin 7, 2^(14 + (r : ℕ)) ≤ 59049*3^((r : ℕ)/2) := by
  decide +kernel

private theorem exit_bounds : ∀ i : Fin 4, 2^(14 + 2*(i : ℕ)) ≤ 59049*3^(i : ℕ) := by
  decide +kernel

/-- Every forced source prefix of a merged phase is noncontracting when
`2^(16+2i+k) ≤ 3^(10+i+k)`. -/
theorem source_slopes {t i k q : ℕ} (hi : i ≤ 3) (hk : 1 ≤ k)
    (hreal : 2^(16+2*i+k) ≤ 3^(10+i+k)) (hph : phaseNum i t = 4^i*(2^k*q))
    (hq : q % 4 = 3^k % 4) :
    ∀ j ≤ 16+2*i+k, 2^j ≤ shortcutSlope j (113994523+107495424*t) := by
  intro j hj
  by_cases h14 : j ≤ 14
  · have e : 113994523+107495424*t = 113994523 + 2^j*(2^(14-j)*(6561*t)) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' h14]
      ring
    rw [e, shortcutSlope_add_pow]
    exact base_slopes ⟨j, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, j = 14 + r := ⟨j - 14, by omega⟩
  have s14 : shortcutSlope 14 (113994523+107495424*t) = 59049 := by
    rw [show 113994523+107495424*t = 113994523 + 2^14*(6561*t) by ring, shortcutSlope_add_pow]
    exact slope14
  have hnorm : 3^i*(410843669 + 3^18*t - 2) + 3*4^i = 4^i*(2^k*q) := by
    rw [show 410843669 + 3^18*t - 2 = 410843667 + 3^18*t by omega]
    exact hph
  rw [shortcutSlope_add, s14, source_fourteen]
  by_cases h2i : r ≤ 2*i
  · rw [normalize_slope i _ _ (by omega) hnorm r h2i]
    exact norm_bounds ⟨r, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, r = 2*i + l := ⟨r - 2*i, by omega⟩
  rw [shortcutSlope_add, normalize_slope i _ _ (by omega) hnorm (2*i) le_rfl,
    (normalize i _ _ (by omega) hnorm).1, show 2*i/2 = i by omega]
  obtain ⟨hrun, hk1, hk2⟩ := exit_slopes hq
  have hb := exit_bounds ⟨i, by omega⟩
  simp only at hb
  have e10 : (3:ℕ)^(10+i+k) = 59049*(3^i*3^k) := by rw [pow_add, pow_add]; norm_num; ring
  by_cases hl : l ≤ k
  · rw [hrun l hl]
    calc 2^(14 + (2*i + l)) = 2^(14 + 2*i)*2^l := by ring
      _ ≤ (59049*3^i)*3^l := Nat.mul_le_mul hb (Nat.pow_le_pow_left (by norm_num) l)
      _ = 59049*(3^i*3^l) := by ring
  · have hl2 : l = k+1 ∨ l = k+2 := by omega
    rcases hl2 with rfl | rfl
    · rw [hk1, ← e10]
      calc 2^(14 + (2*i + (k+1))) ≤ 2^(16+2*i+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 3^(10+i+k) := hreal
    · rw [hk2, ← e10]
      calc 2^(14 + (2*i + (k+2))) = 2^(16+2*i+k) := by ring_nf
        _ ≤ 3^(10+i+k) := hreal

private theorem grow {c d m k : ℕ} (hm : m ≤ k) (h : 2^(c+m) ≤ 3^(d+m)) :
    2^(c+k) ≤ 3^(d+k) := by
  obtain ⟨e, rfl⟩ : ∃ e, k = m + e := ⟨k - m, by omega⟩
  calc 2^(c+(m+e)) = 2^(c+m)*2^e := by ring
    _ ≤ 3^(d+m)*3^e := Nat.mul_le_mul h (Nat.pow_le_pow_left (by norm_num) e)
    _ = 3^(d+(m+e)) := by ring

/-- The realizable merged phases with `i ≤ 3`, `k ≥ 1` are exactly those other than
`(2,1)`, `(3,1)` and `(3,2)`. -/
theorem realizable_iff {i k : ℕ} (hi : i ≤ 3) (hk : 1 ≤ k) :
    2^(16+2*i+k) ≤ 3^(10+i+k) ↔ ¬((i = 2 ∧ k = 1) ∨ (i = 3 ∧ k = 1) ∨ (i = 3 ∧ k = 2)) := by
  constructor
  · rintro h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num at h
  · intro hx
    interval_cases i
    · simpa using grow (c := 16) (d := 10) (m := 1) hk (by norm_num)
    · simpa using grow (c := 18) (d := 11) (m := 1) hk (by norm_num)
    · have : 2 ≤ k := by omega
      simpa using grow (c := 20) (d := 12) (m := 2) this (by norm_num)
    · have : 3 ≤ k := by omega
      simpa using grow (c := 22) (d := 13) (m := 3) this (by norm_num)

/-! ## 5. The two congruence classes and cofinal live members -/

private theorem ternary_solution (a b : ℕ) (ha : ¬ 3 ∣ a) : ∀ e, ∃ r, 3^e ∣ b + a*r
  | 0 => ⟨0, by simp⟩
  | e+1 => by
    obtain ⟨r, u, hu⟩ := ternary_solution a b ha e
    have hc : ∃ c, 3 ∣ u + a*c := by
      have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h1 with h1 | h1
      · refine ⟨2*u, ?_⟩
        rw [show u + a*(2*u) = u*(1+2*a) by ring]
        exact Dvd.dvd.mul_left (by omega) u
      · refine ⟨u, ?_⟩
        rw [show u + a*u = u*(1+a) by ring]
        exact Dvd.dvd.mul_left (by omega) u
    obtain ⟨c, hc⟩ := hc
    refine ⟨r + 3^e*c, ?_⟩
    rw [show b + a*(r + 3^e*c) = 3^e*(u + a*c) by rw [mul_add, ← add_assoc, hu]; ring, pow_succ]
    exact mul_dvd_mul_left _ hc

private theorem dyadic_solution (a b : ℕ) (ha : a % 2 = 1) : ∀ m, ∃ s, 2^m ∣ b + a*s
  | 0 => ⟨0, by simp⟩
  | m+1 => by
    obtain ⟨s, u, hu⟩ := dyadic_solution a b ha m
    refine ⟨s + 2^m*u, ?_⟩
    have h2 : 2 ∣ u*(1+a) := Dvd.dvd.mul_left (by omega) u
    rw [show b + a*(s + 2^m*u) = 2^m*(u*(1+a)) by rw [mul_add, ← add_assoc, hu]; ring, pow_succ]
    exact mul_dvd_mul_left _ h2

/-- The dyadic class of a merged phase, read back as `phaseNum i t = 4^i 2^k q`. -/
theorem phase_of_dvd {i k t : ℕ}
    (hd : 2^(2*i+k+2) ∣ phaseNum i t + 2^(2*i+k)*(4 - 3^k%4)) :
    ∃ q, phaseNum i t = 4^i*(2^k*q) ∧ q % 4 = 3^k % 4 := by
  have hW : 2^(2*i+k) = 4^i*2^k := by
    rw [pow_add, pow_mul]
    norm_num
  have hM : 2^(2*i+k+2) = 4^i*2^k*4 := by
    rw [pow_add, hW]
    norm_num
  rw [hW, hM] at hd
  suffices hs : ∃ q, phaseNum i t = (4^i*2^k)*q ∧ q % 4 = 3^k % 4 by
    obtain ⟨q, h1, h2⟩ := hs
    exact ⟨q, by rw [h1]; ring, h2⟩
  obtain ⟨d, hd⟩ := hd
  have hc : 3^k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hWpos : 0 < 4^i*2^k := by positivity
  generalize 4^i*2^k = W at hd hWpos ⊢
  generalize 3^k % 4 = c at hd hc ⊢
  generalize phaseNum i t = P at hd ⊢
  -- `P + W (4-c) = 4 W d` with `W > 0`, `c < 4`
  have hd' : P + W*(4-c) = W*(4*d) := by rw [hd]; ring
  have hge : 4 - c ≤ 4*d := by
    rcases Nat.lt_or_ge (4*d) (4-c) with hlt | hlt
    · have : W*(4*d) < W*(4-c) := Nat.mul_lt_mul_of_pos_left hlt hWpos
      omega
    · exact hlt
  refine ⟨4*d - (4-c), ?_, by omega⟩
  have hsum : W*(4*d - (4-c)) + W*(4-c) = W*(4*d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hge]
  omega

/-- The ternary class, read back as `n = 3709 + 3^h v` with `3^N ∣ Z + 1`. -/
theorem model_of_dvd {h N t : ℕ} (hh : 8 ≤ h)
    (hd : 3^(h-8+N) ∣ 3^(h-8)*(chain h + 1) + 2^clk h*(17374 + 16384*t)) :
    ∃ v, 113994523+107495424*t = 3709 + 3^h*v ∧ 3^N ∣ chain h + 2^clk h*v + 1 := by
  have h1 : 3^(h-8) ∣ 2^clk h*(17374 + 16384*t) := by
    have : 3^(h-8) ∣ 3^(h-8)*(chain h + 1) + 2^clk h*(17374 + 16384*t) :=
      (pow_dvd_pow 3 (by omega : h-8 ≤ h-8+N)).trans hd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp this
  have h2 : 3^(h-8) ∣ 17374 + 16384*t :=
    (Nat.Coprime.pow (h-8) (clk h) (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨v, ?_, ?_⟩
  · calc 113994523+107495424*t = 3709 + 3^8*(17374 + 16384*t) := by ring
      _ = 3709 + 3^8*(3^(h-8)*v) := by rw [hv]
      _ = 3709 + 3^h*v := by rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hh]
  · rw [hv, pow_add] at hd
    have : 3^(h-8)*3^N ∣ 3^(h-8)*(chain h + 2^clk h*v + 1) := by
      rw [show 3^(h-8)*(chain h + 2^clk h*v + 1) =
        3^(h-8)*(chain h + 1) + 2^clk h*(3^(h-8)*v) by ring]
      exact hd
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) this

private theorem factorization_two (a b : ℕ) : (2^a*3^b).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

/-- Cofinal live actual sources in every realizable merged phase, with the model class
`n = 3709 + 3^h v` and the odd-run class `3^N ∣ chain h + 2^(clk h) v + 1`. -/
theorem cofinal_gen {h N i k : ℕ} (hh : 8 ≤ h) (hi : i ≤ 3) (hk : 1 ≤ k)
    (hreal : 2^(16+2*i+k) ≤ 3^(10+i+k)) (K : ℕ) :
    ∃ t q v, K < 113994523+107495424*t ∧ Live (113994523+107495424*t) ∧
      phaseNum i t = 4^i*(2^k*q) ∧ q % 4 = 3^k % 4 ∧
      113994523+107495424*t = 3709 + 3^h*v ∧ 3^N ∣ chain h + 2^clk h*v + 1 := by
  have ha3 : ¬ 3 ∣ 2^clk h*16384 := by
    intro h3
    have : 3 ∣ 2^(clk h + 14) := by rw [pow_add]; exact h3
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
    omega
  obtain ⟨r3, hr3⟩ := ternary_solution (2^clk h*16384)
    (3^(h-8)*(chain h + 1) + 2^clk h*17374) ha3 (h-8+N)
  have ha2 : (3^(18+i)*3^(h-8+N)) % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide)).mul (Odd.pow (by decide)))
  obtain ⟨s0, hs0⟩ := dyadic_solution (3^(18+i)*3^(h-8+N))
    (phaseNum i r3 + 2^(2*i+k)*(4 - 3^k%4)) ha2 (2*i+k+2)
  -- the classes at `t = r3 + 3^e (s0 + 2^m w)`
  have hdy : ∀ w, 2^(2*i+k+2) ∣
      phaseNum i (r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w)) + 2^(2*i+k)*(4 - 3^k%4) := by
    intro w
    rw [show phaseNum i (r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w)) + 2^(2*i+k)*(4 - 3^k%4) =
      (phaseNum i r3 + 2^(2*i+k)*(4 - 3^k%4) + 3^(18+i)*3^(h-8+N)*s0) +
        2^(2*i+k+2)*(3^(18+i)*3^(h-8+N)*w) by unfold phaseNum; ring]
    exact Nat.dvd_add hs0 (dvd_mul_right _ _)
  have htern : ∀ w, 3^(h-8+N) ∣ 3^(h-8)*(chain h + 1) +
      2^clk h*(17374 + 16384*(r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w))) := by
    intro w
    rw [show 3^(h-8)*(chain h + 1) +
        2^clk h*(17374 + 16384*(r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w))) =
      (3^(h-8)*(chain h + 1) + 2^clk h*17374 + 2^clk h*16384*r3) +
        3^(h-8+N)*(2^clk h*16384*(s0 + 2^(2*i+k+2)*w)) by ring]
    exact Nat.dvd_add hr3 (dvd_mul_right _ _)
  -- the base cofactor and its forced prefix
  obtain ⟨q0, hq0, hq0m⟩ := phase_of_dvd (by simpa using hdy 0)
  have hslopes := source_slopes hi hk hreal hq0 hq0m
  set t0 := r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*0) with ht0
  set Q := 107495424*(2^(2*i+k+2)*3^(h-8+N)) with hQ
  have hQf : Q.factorization 2 = 16+2*i+k := by
    rw [hQ, show 107495424*(2^(2*i+k+2)*3^(h-8+N)) = 2^(16+2*i+k)*3^(8+(h-8+N)) by
      rw [show (107495424:ℕ) = 2^14*3^8 by norm_num]; ring]
    exact factorization_two _ _
  obtain ⟨n, hnK, hnmod, hlive⟩ :=
    (progression_iff (113994523+107495424*t0) Q (by positivity)).mpr
      (by rw [hQf]; exact hslopes) (K + (113994523+107495424*t0))
  obtain ⟨w, hw⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hnmod.symm
  have hsrc : 113994523+107495424*(r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w)) = n := by
    have : n = (113994523+107495424*t0) + Q*w := by omega
    rw [this, ht0, hQ]
    ring
  obtain ⟨q, hq, hqm⟩ := phase_of_dvd (hdy w)
  obtain ⟨v, hv, hvd⟩ := model_of_dvd hh (htern w)
  refine ⟨r3 + 3^(h-8+N)*(s0 + 2^(2*i+k+2)*w), q, v, ?_, ?_, hq, hqm, hv, hvd⟩
  · rw [hsrc]
    omega
  · rw [hsrc]
    exact hlive
/-! ## 6. The lifted families, their four facts, cofinal actual members and literal `StepOn` -/

/-- The model depth `h = max H 8`. -/
def depth (H : ℕ) : ℕ := max H 8

theorem depth_ge (H : ℕ) : 8 ≤ depth H ∧ H ≤ depth H := ⟨le_max_right _ _, le_max_left _ _⟩

/-- The lifted family of `n-109aae1ec8` for the cutoff `H` and the merged phase `(i,k)`:
actual row-18717 parents `B = 196608 n + 212362`, `n = 113994523 + 107495424 t`, in the merged
phase `(i,k)`, with `n = 3709 + 3^h v` (`h = max H 8`) and `3^N ∣ chain h + 2^(clk h) v + 1`
(`N = runLen h`). -/
def Family (H i k B : ℕ) : Prop :=
  ∃ t q v, B = 196608*(113994523+107495424*t)+212362 ∧
    phaseNum i t = 4^i*(2^k*q) ∧ q % 4 = 3^k % 4 ∧
    113994523+107495424*t = 3709 + 3^depth H*v ∧
    3^runLen (depth H) ∣ chain (depth H) + 2^clk (depth H)*v + 1

/-- **The four facts.** On every member, `y = lift h N v` is positive, pays the literal original
fee `196609 y < B`, reaches the source `n` at clock `clk h + N > H`, and no number below `n`
reaches `n` at any clock `≤ H` (`OriginalSparseSourceAncestorLift`, model `3709`). -/
theorem four_facts {H i k B : ℕ} (mem : Family H i k B) :
    ∃ n y, B = 196608*n+212362 ∧ 0 < y ∧ 196609*y < B ∧
      shortcutStep^[clk (depth H) + runLen (depth H)] y = n ∧
      ∀ x j, j ≤ H → shortcutStep^[j] x = n → n ≤ x := by
  obtain ⟨t, q, v, hB, -, -, hn, hdiv⟩ := mem
  have hd := depth_ge H
  refine ⟨113994523+107495424*t, lift (depth H) (runLen (depth H)) v, hB,
    lift_pos (runLen_pos _) hdiv, ?_, ?_, ?_⟩
  · have := lift_fee (runLen_grow _ (by omega)) hdiv
    rw [← hn] at this
    omega
  · rw [hn]
    exact lift_reach hdiv
  · intro x j hj hreach
    rw [hn] at hreach ⊢
    exact no_smaller_predecessor_through_lift (by norm_num) model3709 (by omega) hreach

/-- The predecessor clock exceeds the cutoff: `H < clk h + N`. -/
theorem clock_gt (H : ℕ) : H < clk (depth H) + runLen (depth H) := by
  have h1 := (depth_ge H).2
  have h2 := clk_ge (depth H)
  unfold runLen
  omega

/-- **Cofinal actual members.** For every cutoff `H` and every realizable merged phase there are
arbitrarily large parents with a live source and a `Sparse` parent in the family. -/
theorem cofinal (H : ℕ) {i k : ℕ} (hi : i ≤ 3) (hk : 1 ≤ k)
    (hreal : 2^(16+2*i+k) ≤ 3^(10+i+k)) (K : ℕ) :
    ∃ t, K < 196608*(113994523+107495424*t)+212362 ∧ Live (113994523+107495424*t) ∧
      Sparse (196608*(113994523+107495424*t)+212362) ∧
      Family H i k (196608*(113994523+107495424*t)+212362) := by
  obtain ⟨t, q, v, hK, hlive, hq, hqm, hv, hvd⟩ :=
    cofinal_gen (h := depth H) (N := runLen (depth H)) (depth_ge H).1 hi hk hreal K
  obtain ⟨hprice, hsp, -, -⟩ := row18717_exact (t := t) hlive
  rw [hprice] at hsp
  exact ⟨t, by omega, hlive, hsp, t, q, v, rfl, hq, hqm, hv, hvd⟩

/-- The same, stated with the explicit exclusion list `(2,1)`, `(3,1)`, `(3,2)`. -/
theorem cofinal_of_phase (H : ℕ) {i k : ℕ} (hi : i ≤ 3) (hk : 1 ≤ k)
    (hx : ¬((i = 2 ∧ k = 1) ∨ (i = 3 ∧ k = 1) ∨ (i = 3 ∧ k = 2))) (K : ℕ) :
    ∃ B, K < B ∧ Sparse B ∧ Family H i k B := by
  obtain ⟨t, hK, -, hs, hm⟩ := cofinal H hi hk ((realizable_iff hi hk).mpr hx) K
  exact ⟨_, hK, hs, hm⟩

/-- **Literal original `StepOn`** on every lifted family: the lower arm pays at clock 29, the
source label is paid by `y`, and the merged upper arm meets the source orbit. -/
theorem stepOn (H i k : ℕ) (hk : 1 ≤ k) : StepOn (Family H i k) := by
  intro P hp B _ sB mem below
  obtain ⟨t, q, v, rfl, hph, hq, hn, hdiv⟩ := mem
  have paid : ∀ x, 0 < x → 196609*x ≤ 196608*(113994523+107495424*t)+212362 → (P x ↔ P 1) :=
    fun x px fee => label_of_sourceWallet hp sB below px (sourceWallet_of_fee fee)
  have lower : P (196608*(113994523+107495424*t)+212362) ↔ P 1 := by
    have h := TriplingR3NativeAdapter.labels hp 29 (196608*(113994523+107495424*t)+212362)
    rw [lower_twentynine] at h
    exact h.trans (paid _ (by omega) (by omega))
  have source : P (113994523+107495424*t) ↔ P 1 := by
    have hd := depth_ge H
    have h := TriplingR3NativeAdapter.labels hp (clk (depth H) + runLen (depth H))
      (lift (depth H) (runLen (depth H)) v)
    rw [lift_reach hdiv, ← hn] at h
    have fee := lift_fee (runLen_grow (depth H) (by omega)) hdiv
    rw [← hn] at fee
    exact h.symm.trans (paid _ (lift_pos (runLen_pos _) hdiv) (by omega))
  have upper : P (9*(196608*(113994523+107495424*t)+212362)-1) ↔ P 1 := by
    have h1 := TriplingR3NativeAdapter.labels hp (32+2*i+k)
      (9*(196608*(113994523+107495424*t)+212362)-1)
    have h2 := TriplingR3NativeAdapter.labels hp (16+2*i+k) (113994523+107495424*t)
    rw [merged_upper hk hph hq] at h1
    exact (h1.trans h2.symm).trans source
  exact lower.trans upper.symm

/-- The union of the lifted families over all cutoffs and all merged phases. -/
def Lifted (B : ℕ) : Prop := ∃ H i k, 1 ≤ k ∧ Family H i k B

theorem stepOn_lifted : StepOn Lifted := by
  intro P hp B pB sB mem below
  obtain ⟨H, i, k, hk, hm⟩ := mem
  exact stepOn H i k hk P hp B pB sB hm below

/-! ## 7. The retained comparisons

`Covered` collects the row-18717 parents with literal original `StepOn` so far: every positive
normalization and the phase-zero `k = 1` exit (`OriginalSparseRow18717Normalization.Deleted`),
the merge parents on `t = 960 + 6561 u` (`AdjacentMergeRow18717.MergeParent`), and the lifted
families here. On row 18717 the new deletions are the merged phase-zero classes `k ≥ 2`. -/

def Covered (B : ℕ) : Prop :=
  OriginalSparseRow18717Normalization.Deleted B ∨ AdjacentMergeRow18717.MergeParent B ∨ Lifted B

theorem stepOn_covered : StepOn Covered :=
  StrictClockResidual.stepOn_or OriginalSparseRow18717Normalization.stepOn_deleted
    (StrictClockResidual.stepOn_or AdjacentMergeRow18717.stepOn_merge stepOn_lifted)

private theorem outside_step (n : ℕ) :
    BoundedOutsideOne n ↔ BoundedOutsideOne (shortcutStep n) :=
  and_congr
    (hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0) (n := n)
      (r := shortcutStep n) (by simp))
    (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))

theorem noDivergentOrbit_iff_band_except_lifted :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Lifted B → Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_lifted

theorem collatz_iff_band_except_lifted :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ Lifted B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_lifted

theorem noDivergentOrbit_iff_band_except_covered :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Covered B → Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_covered

theorem noNontrivialCycle_iff_band_except_covered :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Covered B → Q BoundedOutsideOne B :=
  OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    ((OriginalSparseComponentSeparation.constant_iff_band_labels outside_step).symm.trans
      (StrictClockResidual.constant_iff_band_except stepOn_covered outside_step))

theorem collatz_iff_band_except_covered :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ Covered B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_covered

#print axioms lift_reach
#print axioms lift_fee
#print axioms merged_upper
#print axioms source_slopes
#print axioms realizable_iff
#print axioms cofinal_gen
#print axioms four_facts
#print axioms clock_gt
#print axioms cofinal
#print axioms cofinal_of_phase
#print axioms stepOn
#print axioms stepOn_lifted
#print axioms stepOn_covered
#print axioms noDivergentOrbit_iff_band_except_lifted
#print axioms collatz_iff_band_except_lifted
#print axioms noDivergentOrbit_iff_band_except_covered
#print axioms noNontrivialCycle_iff_band_except_covered
#print axioms collatz_iff_band_except_covered

end CollatzConjecture.OriginalSparseRow18717LongPredecessor
