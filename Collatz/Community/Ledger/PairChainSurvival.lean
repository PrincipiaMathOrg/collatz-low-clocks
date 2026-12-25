import Mathlib
import Collatz.Community.Ledger.PairChainMerge
import Collatz.Community.Ledger.TowerMersenneGate

/-!
# Pair-chain survival, crossings before merges, and certificates on natural numbers

Fix `j ≥ 1` and `U ≥ 1`, write `T = shortcutStep`, `x = U - 1`, `y = 3^j U - 1`. An
*equal-clock gap-`j` merge at time `p`* is `T^p y = T^p x` with `oddCount p x = oddCount p y + j`;
by `PairChainMerge.merge_iff` it is the pair chain `PairChainDescent.step` sitting at `(0, 0)`.
These merges are what `TowerMersenneGate.gate_of_cert` needs.

**1. At least `j / √(j² + 3p)` of the residues mod `2^p` are not merged by time `p`**
(`uncovered_lower`, `uncovered_share_lower`). Along the chain `m` moves by `±1` exactly at odd-`b`
steps, so `m` and `m³ - 3 m Q` (`Q` = number of odd-`b` steps) are martingales killed at `m = 0`.
With the AM-GM bound `3 a² x ≤ x³ + 2 a³` this gives at least `2^n j / √(j² + 3n)` coin words of
length `n` keeping `m ≥ 1` (`count_lower`, any start `(j, b)`), and by the parity bijection
(`PairChainMerge.agree`, `PairChainMerge.flip`) the residues `U = 1, …, 2^p` run through all coin
words (`resid_sum`). So no time-bounded family of merge certificates covers a share
`1 - o(p^{-1/2})`; numerically the true share is about `C_j / √p`.

**2. For `j ≥ 2` a merge needs an earlier closure of the odd-count gap and an earlier crossing.**
Call the gap *closed at `i`* when `oddCount i x = oddCount i y + j`, and a *crossing* a closed gap
with `T^i x` odd and `T^i y` even (`Crossing`; it is the swap move of the chain,
`isSwap_iff_crossing`).
* `merge_after_closure`: the first closure is never the merge.
* `lt_of_closed`: up to the first crossing, every closure is a strict reversal `T^i y < T^i x`.
* `exists_crossing_of_merge` (`merge_after_swap`): every merge is preceded by a crossing, at which
  `T^i y < T^i x`.
* `gap_one_merge`: all three fail for `j = 1` on the class `U ≡ 3 (mod 4)` (merge at time `2`,
  no closure and no crossing before), so `j ≥ 2` is needed.
The proofs are explicit invariant regions of the chain (`G`, `H`).

**3. Certificates are exactly actual merges** (`exists_cert_iff`). Some `certOk j c n p` with
`U ≡ c (mod 2^n)` exists iff the pair of `U` itself merges with gap `j`. On the tower the actual
pair therefore pays the gate directly (`gate_of_merge`).

**4. Certificates do not reach every natural tower member.** Natural orbits end in
`1 → 2 → 1`. Two orbits that first meet with the wrong gap, or sit apart in `{0, 1, 2}`, never
merge with gap `j` (`meet_forever`, `small_apart`, `noMerge_sound`); `noMerge` is the Boolean run
and `no_cert_of_noMerge` turns a `true` run into "no certificate matches `U`". At the tower member
`h = 230`, `w = 1433` (`tower_1433`) the run succeeds for all `229` indices (`unpaid_1433`, kernel
check), so **no merge certificate of any index `3 ≤ j ≤ h + 1` pays the gate there**
(`no_cert_1433`). In a census of the smallest tower members (`300` at `h = 230`, `150` at
`h = 300`, `80` at `h = 400`), `13 %`, `12 %` and `10 %` are of this kind; the smallest are
`w = 1433, 2162, 3134` at `h = 230`. A cover of the tower by certificates of 2-adic
measure one therefore still misses natural members, and the gate there must be paid otherwise
(for instance by the descent of `2^(h+2) w - 1` itself, `TowerMersenneGate.gate_iff`).
-/

namespace CollatzConjecture
namespace PairChainSurvival

open Function PairChainDescent PairChainMerge

/-- Odd-step indicator: `1` when `b` is odd, i.e. when the `m`-coordinate moves. -/
def o (s : ℕ × ℤ) : ℕ := if s.2 % 2 = 0 then 0 else 1

theorem o_le (s : ℕ × ℤ) : o s ≤ 1 := by unfold o; split_ifs <;> omega

theorem step_fst_even (s : ℕ × ℤ) (h : s.2 % 2 = 0) (c : Bool) : (step s c).1 = s.1 := by
  obtain ⟨m, b⟩ := s
  simp only at h
  cases c <;> simp [step, h]

theorem step_fst_odd_true (s : ℕ × ℤ) (h : s.2 % 2 = 1) : (step s true).1 = s.1 + 1 := by
  obtain ⟨m, b⟩ := s
  simp only at h
  have : ¬ b % 2 = 0 := by omega
  simp [step, this]

theorem step_fst_odd_false (s : ℕ × ℤ) (h : s.2 % 2 = 1) (hm : 1 ≤ s.1) :
    (step s false).1 = s.1 - 1 := by
  obtain ⟨m, b⟩ := s
  simp only at h hm
  have : ¬ b % 2 = 0 := by omega
  simp [step, this, hm]

/-- `W F n s Q`: the sum, over the `2^n` coin words of length `n` read from the state `s`, of `F`
at the final state and final odd-step count (started at `Q`), restricted to the words along
which the `m`-coordinate stays `≥ 1` at every time `0, …, n`. -/
noncomputable def W (F : ℕ × ℤ → ℕ → ℝ) : ℕ → ℕ × ℤ → ℕ → ℝ
  | 0, s, Q => if 1 ≤ s.1 then F s Q else 0
  | n + 1, s, Q =>
      if 1 ≤ s.1 then W F n (step s false) (Q + o s) + W F n (step s true) (Q + o s) else 0

theorem W_add (F G : ℕ × ℤ → ℕ → ℝ) (n : ℕ) : ∀ s Q,
    W (fun s Q => F s Q + G s Q) n s Q = W F n s Q + W G n s Q := by
  induction n with
  | zero => intro s Q; simp only [W]; split_ifs <;> simp
  | succ n ih => intro s Q; simp only [W]; split_ifs <;> simp [ih]; ring

theorem W_smul (F : ℕ × ℤ → ℕ → ℝ) (a : ℝ) (n : ℕ) : ∀ s Q,
    W (fun s Q => a * F s Q) n s Q = a * W F n s Q := by
  induction n with
  | zero => intro s Q; simp only [W]; split_ifs <;> simp
  | succ n ih => intro s Q; simp only [W]; split_ifs <;> simp [ih]; ring

theorem W_mono (F G : ℕ × ℤ → ℕ → ℝ) (n : ℕ) : ∀ s Q,
    (∀ s' Q', Q' ≤ Q + n → F s' Q' ≤ G s' Q') → W F n s Q ≤ W G n s Q := by
  induction n with
  | zero => intro s Q h; simp only [W]; split_ifs; exacts [h s Q (by omega), le_refl _]
  | succ n ih =>
    intro s Q h
    simp only [W]
    split_ifs
    · have ho := o_le s
      apply add_le_add <;> apply ih <;> intro s' Q' hQ' <;> exact h s' Q' (by omega)
    · exact le_refl _

theorem W_Q (F : ℕ × ℤ → ℝ) (n : ℕ) : ∀ s Q Q',
    W (fun s _ => F s) n s Q = W (fun s _ => F s) n s Q' := by
  induction n with
  | zero => intro s Q Q'; simp only [W]
  | succ n ih => intro s Q Q'; simp only [W]; rw [ih _ (Q + o s) (Q' + o s), ih _ (Q + o s) (Q' + o s)]

theorem W_one (F : ℕ × ℤ → ℕ → ℝ) (s : ℕ × ℤ) (Q : ℕ) : W F 1 s Q =
    if 1 ≤ s.1 then
      (if 1 ≤ (step s false).1 then F (step s false) (Q + o s) else 0) +
        (if 1 ≤ (step s true).1 then F (step s true) (Q + o s) else 0)
    else 0 := rfl

/-- Extending every word at its end: `n + 1` steps are `n` steps followed by one. -/
theorem W_succ_end (F : ℕ × ℤ → ℕ → ℝ) (n : ℕ) : ∀ s Q,
    W F (n + 1) s Q = W (fun s' Q' => W F 1 s' Q') n s Q := by
  induction n with
  | zero =>
    intro s Q
    show W F 1 s Q = W (fun s' Q' => W F 1 s' Q') 0 s Q
    have e : W (fun s' Q' => W F 1 s' Q') 0 s Q = if 1 ≤ s.1 then W F 1 s Q else 0 := rfl
    rw [e]
    split_ifs with h
    · rfl
    · rw [W_one, ite_eq_right h]
  | succ n ih =>
    intro s Q
    rw [W]
    conv_rhs => rw [W]
    rw [ih, ih]

/-- `m` is a martingale along the chain (killed when it reaches `0`). -/
theorem W_m (n : ℕ) : ∀ s Q, W (fun s _ => (s.1 : ℝ)) n s Q = 2 ^ n * s.1 := by
  induction n with
  | zero =>
    intro s Q
    simp only [W]
    split_ifs with h
    · simp
    · have : s.1 = 0 := by omega
      simp [this]
  | succ n ih =>
    intro s Q
    simp only [W]
    split_ifs with hm
    · rw [ih, ih]
      rcases Int.emod_two_eq_zero_or_one s.2 with h | h
      · rw [step_fst_even s h, step_fst_even s h]; ring
      · rw [step_fst_odd_true s h, step_fst_odd_false s h hm]
        push_cast [Nat.cast_sub hm]; ring
    · have : s.1 = 0 := by omega
      simp [this]

/-- `m³ - 3 m Q` is a martingale along the chain (killed when `m` reaches `0`). -/
theorem W_cub (n : ℕ) : ∀ s Q,
    W (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n s Q = 2 ^ n * ((s.1 : ℝ) ^ 3 - 3 * s.1 * Q) := by
  induction n with
  | zero =>
    intro s Q
    simp only [W]
    split_ifs with h
    · simp
    · have : s.1 = 0 := by omega
      simp [this]
  | succ n ih =>
    intro s Q
    simp only [W]
    split_ifs with hm
    · rw [ih, ih]
      rcases Int.emod_two_eq_zero_or_one s.2 with h | h
      · have ho : o s = 0 := by simp [o, h]
        rw [ho, step_fst_even s h, step_fst_even s h]; push_cast; ring
      · have ho : o s = 1 := by simp [o, h]
        rw [ho, step_fst_odd_true s h, step_fst_odd_false s h hm]
        push_cast [Nat.cast_sub hm]; ring
    · have : s.1 = 0 := by omega
      simp [this]

theorem W_one_nonneg (n : ℕ) : ∀ s Q, 0 ≤ W (fun _ _ => (1 : ℝ)) n s Q := by
  induction n with
  | zero => intro s Q; simp only [W]; split_ifs <;> norm_num
  | succ n ih => intro s Q; simp only [W]; split_ifs; exacts [add_nonneg (ih _ _) (ih _ _), le_refl _]

/-- **Word count.** From any state `(j, b)` with `j ≥ 1`, the number `N` of coin words of length
`n` keeping `m ≥ 1` throughout satisfies `j² 4^n ≤ N² (j² + 3n)`, i.e. `N ≥ 2^n j / √(j² + 3n)`. -/
theorem count_lower (j : ℕ) (hj : 1 ≤ j) (b : ℤ) (n : ℕ) :
    (j : ℝ) ^ 2 * 4 ^ n ≤ (W (fun _ _ => 1) n (j, b) 0) ^ 2 * ((j : ℝ) ^ 2 + 3 * n) := by
  set N := W (fun _ _ => (1 : ℝ)) n (j, b) 0 with hN
  have hm : W (fun s _ => (s.1 : ℝ)) n (j, b) 0 = 2 ^ n * j := W_m n (j, b) 0
  have hc : W (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n (j, b) 0 = 2 ^ n * (j : ℝ) ^ 3 := by
    rw [W_cub]; simp
  -- the cubic moment
  have h3 : W (fun s _ => (s.1 : ℝ) ^ 3) n (j, b) 0 ≤ 2 ^ n * ((j : ℝ) ^ 3 + 3 * n * j) := by
    have e : W (fun s _ => (s.1 : ℝ) ^ 3) n (j, b) 0 =
        W (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n (j, b) 0 +
          W (fun s Q => 3 * ((s.1 : ℝ) * Q)) n (j, b) 0 := by
      rw [← W_add]; congr 1; funext s Q; ring
    have hle : W (fun s Q => 3 * ((s.1 : ℝ) * Q)) n (j, b) 0 ≤
        W (fun s _ => (3 * n : ℝ) * (s.1 : ℝ)) n (j, b) 0 := by
      apply W_mono
      intro s' Q' hQ'
      have hq : (Q' : ℝ) ≤ n := by exact_mod_cast (by omega : Q' ≤ n)
      have h0 : (0 : ℝ) ≤ s'.1 := Nat.cast_nonneg _
      nlinarith
    have e2 : W (fun s _ => (3 * n : ℝ) * (s.1 : ℝ)) n (j, b) 0 =
        (3 * n) * W (fun s _ => (s.1 : ℝ)) n (j, b) 0 := W_smul (fun s _ => (s.1 : ℝ)) _ n _ _
    rw [e, hc]; rw [e2, hm] at hle; nlinarith
  -- AM-GM against the level `a = √(j² + 3n)`
  set D : ℝ := (j : ℝ) ^ 2 + 3 * n with hD
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hDpos : 0 < D := by positivity
  set a := Real.sqrt D with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr hDpos
  have ha2 : a ^ 2 = D := Real.sq_sqrt hDpos.le
  have hamgm : W (fun s _ => (3 * a ^ 2 : ℝ) * (s.1 : ℝ)) n (j, b) 0 ≤
      W (fun s _ => (s.1 : ℝ) ^ 3 + 2 * a ^ 3 * 1) n (j, b) 0 := by
    apply W_mono
    intro s' Q' _
    have h0 : (0 : ℝ) ≤ s'.1 := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sq_nonneg ((s'.1 : ℝ) - a)) (by positivity : (0 : ℝ) ≤ s'.1 + 2 * a)]
  have eL : W (fun s _ => (3 * a ^ 2 : ℝ) * (s.1 : ℝ)) n (j, b) 0 =
      (3 * a ^ 2) * W (fun s _ => (s.1 : ℝ)) n (j, b) 0 := W_smul (fun s _ => (s.1 : ℝ)) _ n _ _
  have eR : W (fun s _ => (s.1 : ℝ) ^ 3 + 2 * a ^ 3 * 1) n (j, b) 0 =
      W (fun s _ => (s.1 : ℝ) ^ 3) n (j, b) 0 + 2 * a ^ 3 * N := by
    rw [W_add (fun s _ => (s.1 : ℝ) ^ 3) (fun _ _ => 2 * a ^ 3 * 1)]
    congr 1
    exact W_smul (fun _ _ => (1 : ℝ)) _ n _ _
  rw [eL, eR, hm] at hamgm
  have hNnn : 0 ≤ N := W_one_nonneg n _ _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- 3 a² 2^n j ≤ 2^n (j³ + 3 n j) + 2 a³ N, and j³ + 3 n j = j a²
  have key : (2 : ℝ) ^ n * j ≤ a * N := by
    have e3 : (j : ℝ) ^ 3 + 3 * n * j = j * a ^ 2 := by rw [ha2, hD]; ring
    have : 3 * a ^ 2 * (2 ^ n * j) ≤ 2 ^ n * (j * a ^ 2) + 2 * a ^ 3 * N := by
      rw [← e3]; linarith
    have ha2pos : 0 < a ^ 2 := by positivity
    nlinarith
  have hsq : ((2 : ℝ) ^ n * j) ^ 2 ≤ (a * N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) key 2
  have e4 : ((2 : ℝ) ^ n * j) ^ 2 = (j : ℝ) ^ 2 * 4 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
  have e5 : (a * N) ^ 2 = N ^ 2 * D := by rw [mul_pow, ha2]; ring
  rw [e4, e5] at hsq
  exact hsq

/-- **Parity bijection.** The residues `U = V + 1`, `V < 2^p`, run through every coin word of length
`p` exactly once, so sums over them are word sums `W`. -/
theorem resid_sum (j : ℕ) : ∀ (p : ℕ) (F : ℕ × ℤ → ℝ),
    ∑ V ∈ Finset.range (2 ^ p),
      (if ∀ i ≤ p, 1 ≤ (adv^[i] (start j (V + 1))).m then
        F (proj (adv^[p] (start j (V + 1)))) else 0) =
      W (fun s _ => F s) p (j, 0) 0 := by
  intro p
  induction p with
  | zero =>
    intro F
    simp [W, start, proj]
  | succ p ih =>
    intro F
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, W_succ_end]
    have hQ : (fun s' Q' => W (fun s _ => F s) 1 s' Q') =
        (fun s' (_ : ℕ) => W (fun s _ => F s) 1 s' 0) := by
      funext s' Q'; exact W_Q F 1 s' Q' 0
    have ih' := ih (fun s => W (fun s _ => F s) 1 s 0)
    rw [hQ, ← ih']
    apply Finset.sum_congr rfl
    intro V _
    have hU : 1 ≤ V + 1 := by omega
    have e1 : 2 ^ p + V + 1 = (V + 1) + 2 ^ p * 1 := by ring
    rw [e1]
    obtain ⟨fp, fc⟩ := flip j (V + 1) p 1 hU
    have ag : ∀ i ≤ p, (adv^[i] (start j ((V + 1) + 2 ^ p * 1))).m = (adv^[i] (start j (V + 1))).m :=
      fun i hi => (agree j (V + 1) p 1 hU i hi).1
    set x := adv^[p] (start j (V + 1)) with hx
    set y := adv^[p] (start j ((V + 1) + 2 ^ p * 1)) with hy
    have px : proj (adv^[p + 1] (start j (V + 1))) = step (proj x) (coin x) := by
      rw [Function.iterate_succ_apply', proj_adv]
    have py : proj (adv^[p + 1] (start j ((V + 1) + 2 ^ p * 1))) = step (proj x) (!coin x) := by
      rw [Function.iterate_succ_apply', ← hy, proj_adv, fp, fc]; simp
    have mx : (adv^[p + 1] (start j (V + 1))).m = (step (proj x) (coin x)).1 := by
      rw [← px]; rfl
    have my : (adv^[p + 1] (start j ((V + 1) + 2 ^ p * 1))).m = (step (proj x) (!coin x)).1 := by
      rw [← py]; rfl
    have split : ∀ (U : ℕ), (∀ i ≤ p + 1, 1 ≤ (adv^[i] (start j U)).m) ↔
        ((∀ i ≤ p, 1 ≤ (adv^[i] (start j U)).m) ∧ 1 ≤ (adv^[p + 1] (start j U)).m) := by
      intro U
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h (p + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_ge i (p + 1) with h | h
        · exact h1 i (by omega)
        · have : i = p + 1 := by omega
          subst this; exact h2
    have sameA : (∀ i ≤ p, 1 ≤ (adv^[i] (start j ((V + 1) + 2 ^ p * 1))).m) ↔
        (∀ i ≤ p, 1 ≤ (adv^[i] (start j (V + 1))).m) := by
      constructor
      · intro h i hi; rw [← ag i hi]; exact h i hi
      · intro h i hi; rw [ag i hi]; exact h i hi
    simp only [split, sameA, mx, my, px, py]
    by_cases hA : ∀ i ≤ p, 1 ≤ (adv^[i] (start j (V + 1))).m
    · have hm : 1 ≤ (proj x).1 := hA p le_rfl
      rw [ite_eq_left hA]
      simp only [and_iff_right hA]
      rw [W_one, ite_eq_left hm]
      cases coin x
      · rfl
      · exact add_comm _ _
    · simp [hA]

/-- **The uncovered share is at least `j / √(j² + 3p)`.** Among the residues `U = 1, …, 2^p`
(a complete system mod `2^p`), let `A` be those for which `U - 1` and `3^j U - 1` have no
equal-clock merge with odd-count gap `j` at any time `i ≤ p`. Then `j² 4^p ≤ |A|² (j² + 3p)`. -/
theorem uncovered_lower (j p : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) ^ 2 * 4 ^ p ≤
      (((Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p,
          ¬ (shortcutStep^[i] (3 ^ j * (V + 1) - 1) = shortcutStep^[i] V ∧
             shortcutOddCount i V = shortcutOddCount i (3 ^ j * (V + 1) - 1) + j))).card : ℝ) ^ 2 *
        ((j : ℝ) ^ 2 + 3 * p) := by
  set N := W (fun _ _ => (1 : ℝ)) p (j, 0) 0
  have hN : N = ((Finset.range (2 ^ p)).filter
      (fun V => ∀ i ≤ p, 1 ≤ (adv^[i] (start j (V + 1))).m)).card := by
    have := resid_sum j p (fun _ => 1)
    rw [Finset.card_filter]
    push_cast
    rw [this]
  have hsub : (Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p, 1 ≤ (adv^[i] (start j (V + 1))).m) ⊆
      (Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p,
          ¬ (shortcutStep^[i] (3 ^ j * (V + 1) - 1) = shortcutStep^[i] V ∧
             shortcutOddCount i V = shortcutOddCount i (3 ^ j * (V + 1) - 1) + j)) := by
    intro V hV
    simp only [Finset.mem_filter] at hV ⊢
    refine ⟨hV.1, fun i hi hmerge => ?_⟩
    have hU : 1 ≤ V + 1 := by omega
    have := (merge_iff j (V + 1) i hU).2 (by simpa using hmerge)
    have h1 := hV.2 i hi
    have : (adv^[i] (start j (V + 1))).m = 0 := by
      have := congrArg Prod.fst this; simpa [proj] using this
    omega
  have hle : N ≤ (((Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p,
          ¬ (shortcutStep^[i] (3 ^ j * (V + 1) - 1) = shortcutStep^[i] V ∧
             shortcutOddCount i V = shortcutOddCount i (3 ^ j * (V + 1) - 1) + j))).card : ℝ) := by
    rw [hN]; exact_mod_cast Finset.card_le_card hsub
  have hNnn : 0 ≤ N := W_one_nonneg p _ _
  have hc := count_lower j hj 0 p
  have hD : (0 : ℝ) ≤ (j : ℝ) ^ 2 + 3 * p := by positivity
  calc (j : ℝ) ^ 2 * 4 ^ p ≤ N ^ 2 * ((j : ℝ) ^ 2 + 3 * p) := hc
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      exact pow_le_pow_left₀ hNnn hle 2

/-- The same bound as a share: at least `j / √(j² + 3p)` of the residues mod `2^p` are uncovered
by time `p`. -/
theorem uncovered_share_lower (j p : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) / Real.sqrt ((j : ℝ) ^ 2 + 3 * p) ≤
      (((Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p,
          ¬ (shortcutStep^[i] (3 ^ j * (V + 1) - 1) = shortcutStep^[i] V ∧
             shortcutOddCount i V = shortcutOddCount i (3 ^ j * (V + 1) - 1) + j))).card : ℝ) /
        2 ^ p := by
  set c := (((Finset.range (2 ^ p)).filter (fun V => ∀ i ≤ p,
          ¬ (shortcutStep^[i] (3 ^ j * (V + 1) - 1) = shortcutStep^[i] V ∧
             shortcutOddCount i V = shortcutOddCount i (3 ^ j * (V + 1) - 1) + j))).card : ℝ)
  have h := uncovered_lower j p hj
  set D : ℝ := (j : ℝ) ^ 2 + 3 * p with hD
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hDpos : 0 < D := by positivity
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hcnn : 0 ≤ c := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_le_div_iff₀ hsD h2]
  -- j · 2^p ≤ c · √D, from (j 2^p)² ≤ (c √D)²
  have e4 : ((j : ℝ) * 2 ^ p) ^ 2 = (j : ℝ) ^ 2 * 4 ^ p := by
    rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul]; norm_num
  have e5 : (c * Real.sqrt D) ^ 2 = c ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hDpos.le]
  have hsq : ((j : ℝ) * 2 ^ p) ^ 2 ≤ (c * Real.sqrt D) ^ 2 := by rw [e4, e5]; exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

/-! ## For `j ≥ 2` the first closure of the odd-count gap is never a merge

`m = 0` exactly when the odd-count gap has closed, `oddCount (U - 1) = oddCount (3^j U - 1) + j`.
For `j ≥ 2` the set `G j` below holds along the chain from `(j, 0)` as long as `m ≥ 1`, and it
forces `b ≤ -3` (odd) at the step into `m = 0`, so the chain lands at `(0, (b + 1)/2) ≠ (0, 0)`.
(For `j = 1` the first closure can be a merge: `U = 2`, `1` and `5` meet at time `3`.) -/

/-- The region visited before the first closure (for `j ≥ 2`). In the shifted coordinate
`b̃ = b + 3^m - 1` it reads: `b̃ ∈ {3^j - 1, (3^j - 1)/2}` at `m = j`, else `4 b̃ ≤ 3^m + 1`
for `m ≥ 2`, and `b̃ ≤ 0` at `m = 1`. -/
def G (j : ℕ) (s : ℕ × ℤ) : Prop :=
  (s.1 = j ∧ (s.2 = 0 ∨ 2 * s.2 = 1 - 3 ^ j)) ∨
  (2 ≤ s.1 ∧ 4 * s.2 ≤ 5 - 3 ^ (s.1 + 1)) ∨
  (s.1 = 1 ∧ s.2 ≤ -2)

theorem three_pow_odd (m : ℕ) : (3 : ℤ) ^ m % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (by decide))

theorem G_step (j : ℕ) (hj : 2 ≤ j) (s : ℕ × ℤ) (c : Bool) (hs : G j s) (hm : 1 ≤ s.1)
    (hm' : 1 ≤ (step s c).1) : G j (step s c) := by
  obtain ⟨m, b⟩ := s
  simp only at hm
  have hP : (3 : ℤ) ≤ 3 ^ m := by
    calc (3 : ℤ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hodd := three_pow_odd m
  have h1 : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have h2 : (3 : ℤ) ^ (m + 1 + 1) = 9 * 3 ^ m := by ring
  have hmj : m = j → (3 : ℤ) ^ j = 3 ^ m := fun h => by rw [h]
  have hm1 : m = 1 → (3 : ℤ) ^ m = 3 := fun h => by rw [h]; norm_num
  have hm2 : m = 2 → (3 : ℤ) ^ m = 9 := fun h => by rw [h]; norm_num
  simp only [G] at hs ⊢
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · cases c with
    | false =>
      have hstep : step (m, b) false = (m, 3 * b / 2) := by simp [step, hb]
      rw [hstep]
      simp only
      rw [h1]
      by_cases e1 : m = 1
      · have := hm1 e1; omega
      · by_cases e2 : m = j
        · have := hmj e2; omega
        · omega
    | true =>
      have hstep : step (m, b) true = (m, (b + 1 - 3 ^ m) / 2) := by simp [step, hb]
      rw [hstep]
      simp only
      rw [h1]
      by_cases e1 : m = 1
      · have := hm1 e1; omega
      · by_cases e2 : m = j
        · have := hmj e2; omega
        · omega
  · have hb' : ¬ b % 2 = 0 := by omega
    cases c with
    | true =>
      have hstep : step (m, b) true = (m + 1, 3 * (b - 3 ^ m) / 2) := by
        simp [step, hb']
      rw [hstep]
      simp only
      rw [h2]
      by_cases e1 : m = 1
      · have := hm1 e1; omega
      · by_cases e2 : m = j
        · have := hmj e2; omega
        · omega
    | false =>
      have hstep : step (m, b) false = (m - 1, (b + 1) / 2) := by
        simp [step, hb', hm]
      rw [hstep] at hm' ⊢
      simp only at hm' ⊢
      rw [Nat.sub_add_cancel hm]
      by_cases e2 : m = 2
      · have := hm2 e2
        by_cases e3 : m = j
        · have := hmj e3; omega
        · omega
      · by_cases e3 : m = j
        · have := hmj e3; omega
        · omega

theorem step_ne_zero (j : ℕ) (hj : 2 ≤ j) (s : ℕ × ℤ) (c : Bool) (hs : G j s) (hm : 1 ≤ s.1) :
    step s c ≠ (0, 0) := by
  obtain ⟨m, b⟩ := s
  simp only [G] at hs hm
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · cases c <;> simp [step, hb] <;> omega
  · have hb' : ¬ b % 2 = 0 := by omega
    cases c
    · simp only [step, hb', hm, ite_false, ite_true, Bool.false_eq_true, ne_eq, Prod.mk.injEq,
        not_and]
      intro h0
      omega
    · simp [step, hb']

theorem G_iter (j : ℕ) (hj : 2 ≤ j) (U : ℕ) : ∀ p : ℕ,
    (∀ i ≤ p, 1 ≤ (adv^[i] (start j U)).m) → G j (proj (adv^[p] (start j U))) := by
  intro p
  induction p with
  | zero => intro _; exact Or.inl ⟨rfl, Or.inl rfl⟩
  | succ p ih =>
    intro h
    have hG := ih (fun i hi => h i (by omega))
    have hm : 1 ≤ (proj (adv^[p] (start j U))).1 := h p (by omega)
    have hm' : 1 ≤ (step (proj (adv^[p] (start j U))) (coin (adv^[p] (start j U)))).1 := by
      have := h (p + 1) le_rfl
      rw [Function.iterate_succ_apply'] at this
      rw [← proj_adv]; exact this
    rw [Function.iterate_succ_apply', proj_adv]
    exact G_step j hj _ _ hG hm hm'

/-- **No merge before the first closure (`j ≥ 2`).** If `m ≥ 1` at every time `< p`, the chain is
not at `(0, 0)` at time `p`. -/
theorem no_merge_before_closure (j : ℕ) (hj : 2 ≤ j) (U p : ℕ)
    (h : ∀ i < p, 1 ≤ (adv^[i] (start j U)).m) : proj (adv^[p] (start j U)) ≠ (0, 0) := by
  cases p with
  | zero =>
    simp only [Function.iterate_zero, id, start, proj, ne_eq, Prod.mk.injEq, not_and]
    intro h0; omega
  | succ p =>
    have hG := G_iter j hj U p (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply', proj_adv]
    exact step_ne_zero j hj _ _ hG (h p (by omega))

/-- **For `j ≥ 2` an equal-clock merge needs an earlier closure of the odd-count gap.** If
`T^p(3^j U - 1) = T^p(U - 1)` with `oddCount p (U - 1) = oddCount p (3^j U - 1) + j`, then the
same odd-count relation already held at some time `i < p`. So the first closure of the gap is
never the merge. -/
theorem merge_after_closure (j : ℕ) (hj : 2 ≤ j) (U p : ℕ) (hU : 1 ≤ U)
    (hmerge : shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
      shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j) :
    ∃ i < p, shortcutOddCount i (U - 1) = shortcutOddCount i (3 ^ j * U - 1) + j := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h : ∀ i < p, 1 ≤ (adv^[i] (start j U)).m := by
    intro i hi
    by_contra h0
    have hm0 : (adv^[i] (start j U)).m = 0 := by omega
    obtain ⟨_, _, hkX, hkY⟩ := orbit_eq j U hU i
    have hI := iter_inv (start_inv j U) i
    apply hne i hi
    rw [← hkX, ← hkY]
    cases hσ : (adv^[i] (start j U)).σ
    · have := (hI.1 hσ).2; rw [hm0] at this; push_cast at this; omega
    · have := (hI.2 hσ).2; rw [hm0] at this; push_cast at this; omega
  exact no_merge_before_closure j hj U p h ((merge_iff j U p hU).2 hmerge)


/-! ## For `j ≥ 2` every merge comes after a swap

A *swap* is the `m = 0` move on odd `b` with coin `false` (the only move that flips `σ`).
Before the first swap the chain stays in `H j = G j ∪ {(0, b) : b ≤ -1}`, which misses `(0, 0)`.
In orbit terms (`merge_after_swap`): before a gap-`j` merge there is a time `i` at which the
odd-count gap is closed, `T^i(3^j U - 1) < T^i(U - 1)`, `T^i(U - 1)` is odd and `T^i(3^j U - 1)`
is even. -/

/-- The region before the first swap (for `j ≥ 2`). -/
def H (j : ℕ) (s : ℕ × ℤ) : Prop := G j s ∨ (s.1 = 0 ∧ s.2 ≤ -1)

/-- The swap move: `m = 0`, `b` odd, coin `false`. -/
def IsSwap (s : ℕ × ℤ) (c : Bool) : Prop := s.1 = 0 ∧ s.2 % 2 = 1 ∧ c = false

theorem H_step (j : ℕ) (hj : 2 ≤ j) (s : ℕ × ℤ) (c : Bool) (hs : H j s) (hns : ¬ IsSwap s c) :
    H j (step s c) := by
  rcases hs with hG | ⟨h0, hb⟩
  · have hm : 1 ≤ s.1 := by
      rcases hG with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    by_cases hm' : 1 ≤ (step s c).1
    · exact Or.inl (G_step j hj s c hG hm hm')
    · right
      obtain ⟨m, b⟩ := s
      simp only [G] at hG hm
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · exfalso; apply hm'
        cases c <;> simp [step, hb] <;> omega
      · have hb' : ¬ b % 2 = 0 := by omega
        cases c
        · have hstep : step (m, b) false = (m - 1, (b + 1) / 2) := by simp [step, hb', hm]
          rw [hstep] at hm' ⊢
          simp only at hm' ⊢
          constructor
          · omega
          · omega
        · exfalso; apply hm'
          simp [step, hb']
  · obtain ⟨m, b⟩ := s
    simp only at h0 hb
    subst h0
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · right
      cases c
      · have hstep : step (0, b) false = (0, 3 * b / 2) := by simp [step, hb2]
        rw [hstep]; simp only; constructor
        · trivial
        · omega
      · have hstep : step (0, b) true = (0, (b + 1 - 3 ^ 0) / 2) := by simp [step, hb2]
        rw [hstep]; simp only; constructor
        · trivial
        · norm_num; omega
    · have hb' : ¬ b % 2 = 0 := by omega
      cases c
      · exact absurd ⟨rfl, hb2, rfl⟩ hns
      · left
        have hstep : step (0, b) true = (0 + 1, 3 * (b - 3 ^ 0) / 2) := by simp [step, hb']
        rw [hstep]
        simp only [G]
        right; right
        constructor
        · trivial
        · norm_num; omega

theorem H_iter (j : ℕ) (hj : 2 ≤ j) (U : ℕ) : ∀ p : ℕ,
    (∀ i < p, ¬ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U)))) →
      H j (proj (adv^[p] (start j U))) := by
  intro p
  induction p with
  | zero => intro _; exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
  | succ p ih =>
    intro h
    have hH := ih (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply', proj_adv]
    exact H_step j hj _ _ hH (h p (by omega))

/-- **No merge before the first swap (`j ≥ 2`).** -/
theorem no_merge_before_swap (j : ℕ) (hj : 2 ≤ j) (U p : ℕ)
    (h : ∀ i < p, ¬ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U)))) :
    proj (adv^[p] (start j U)) ≠ (0, 0) := by
  intro h0
  have hH := H_iter j hj U p h
  rw [h0] at hH
  rcases hH with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩
  · simp at h1; omega
  · simp at h1
  · simp at h1
  · simp at h2

/-- `σ` flips exactly at swaps, so it is `false` up to the first swap. -/
theorem sigma_false (j U : ℕ) : ∀ p : ℕ,
    (∀ i < p, ¬ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U)))) →
      (adv^[p] (start j U)).σ = false := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro h
    have hσ := ih (fun i hi => h i (by omega))
    have hns := h p (by omega)
    rw [Function.iterate_succ_apply']
    set s := adv^[p] (start j U)
    simp only [IsSwap, proj, coin, hσ] at hns
    simp only [adv, hσ, Bool.false_xor, decide_eq_false_iff_not]
    intro ⟨h1, h2, h3⟩
    apply hns
    refine ⟨h1, h2, ?_⟩
    simp only [Bool.false_eq_true, ite_false] at h3 ⊢
    simp [h3]

/-- **Every gap-`j` merge (`j ≥ 2`) is preceded by a crossing at a closure.** If
`T^p(3^j U - 1) = T^p(U - 1)` with `oddCount p (U - 1) = oddCount p (3^j U - 1) + j`, then at some
time `i < p` the odd-count gap is closed, `T^i(3^j U - 1) < T^i(U - 1)`, `T^i(U - 1)` is odd and
`T^i(3^j U - 1)` is even. -/
theorem merge_after_swap (j : ℕ) (hj : 2 ≤ j) (U p : ℕ) (hU : 1 ≤ U)
    (hmerge : shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
      shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j) :
    ∃ i < p, shortcutOddCount i (U - 1) = shortcutOddCount i (3 ^ j * U - 1) + j ∧
      shortcutStep^[i] (3 ^ j * U - 1) < shortcutStep^[i] (U - 1) ∧
      shortcutStep^[i] (U - 1) % 2 = 1 ∧ shortcutStep^[i] (3 ^ j * U - 1) % 2 = 0 := by
  classical
  have hex : ∃ i, i < p ∧ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U))) := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    exact no_merge_before_swap j hj U p (fun i hi => hne i hi) ((merge_iff j U p hU).2 hmerge)
  let i := Nat.find hex
  have hi : i < p ∧ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U))) :=
    Nat.find_spec hex
  have hmin : ∀ k < i, ¬ IsSwap (proj (adv^[k] (start j U))) (coin (adv^[k] (start j U))) := by
    intro k hk hsw
    exact Nat.find_min hex hk ⟨by omega, hsw⟩
  refine ⟨i, hi.1, ?_⟩
  have hσ := sigma_false j U i hmin
  have hH := H_iter j hj U i hmin
  obtain ⟨hX, hY, hkX, hkY⟩ := orbit_eq j U hU i
  have hI := (iter_inv (start_inv j U) i).1 hσ
  obtain ⟨hm0, hbo, hc⟩ := hi.2
  simp only [proj] at hm0 hbo
  simp only [coin, hσ, Bool.false_eq_true, ite_false, decide_eq_false_iff_not] at hc
  have hb : (adv^[i] (start j U)).b ≤ -1 := by
    rcases hH with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩
    · simp only [proj] at h1; omega
    · simp only [proj] at h1; omega
    · simp only [proj] at h1; omega
    · simpa [proj] using h2
  obtain ⟨hrel, hgap⟩ := hI
  rw [hm0] at hrel hgap
  simp only [pow_zero, one_mul, Nat.cast_zero] at hrel hgap
  rw [hX, hY] at hrel
  rw [hX] at hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hkX, ← hkY]; omega
  · omega
  · omega
  · omega

/-! ## The swap theorems in orbit terms, and why `j ≥ 2` is needed

Write `x = U - 1`, `y = 3^j U - 1`. The *odd-count gap is closed at time `i`* when
`oddCount i x = oddCount i y + j`. A *crossing* at time `i` is a closed gap with `T^i x` odd and
`T^i y` even; before the first swap of the chain these are exactly the swap moves
(`isSwap_iff_crossing`). For `j ≥ 2`:

* `lt_of_closed`: up to the first crossing, every closure of the gap is a strict order reversal
  `T^i y < T^i x`. In particular none of them is a merge.
* `exists_crossing_of_merge`: every equal-clock gap-`j` merge is preceded by a crossing, at which
  `T^i y < T^i x`.

Both fail for `j = 1` on the whole class `U ≡ 3 (mod 4)` (`gap_one_merge`): there the pair merges
at time `2`, with the gap closed for the first time at the merge and no crossing before. -/

/-- A crossing at time `i`: the odd-count gap is closed, `T^i (U - 1)` is odd and
`T^i (3^j U - 1)` is even. -/
def Crossing (j U i : ℕ) : Prop :=
  shortcutOddCount i (U - 1) = shortcutOddCount i (3 ^ j * U - 1) + j ∧
    shortcutStep^[i] (U - 1) % 2 = 1 ∧ shortcutStep^[i] (3 ^ j * U - 1) % 2 = 0

/-- While `σ = false`, a swap move of the chain is exactly a crossing of the orbits. -/
theorem isSwap_iff_crossing (j U i : ℕ) (hU : 1 ≤ U) (hσ : (adv^[i] (start j U)).σ = false) :
    IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U))) ↔ Crossing j U i := by
  obtain ⟨hX, hY, hkX, hkY⟩ := orbit_eq j U hU i
  obtain ⟨hrel, hgap⟩ := (iter_inv (start_inv j U) i).1 hσ
  simp only [IsSwap, proj, coin, hσ, Bool.false_eq_true, ite_false, decide_eq_false_iff_not,
    Crossing]
  rw [hX] at hrel ⊢
  rw [hY] at hrel
  rw [hkX, hkY] at hgap
  constructor
  · rintro ⟨hm0, hb, hc⟩
    rw [hm0] at hrel hgap
    simp only [pow_zero, one_mul, Nat.cast_zero] at hrel hgap
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hm0 : (adv^[i] (start j U)).m = 0 := by omega
    rw [hm0] at hrel
    simp only [pow_zero, one_mul] at hrel
    refine ⟨hm0, by omega, by omega⟩

/-- No crossing before `p` means no swap move before `p`. -/
theorem no_swap_of_no_crossing (j U p : ℕ) (hU : 1 ≤ U) (h : ∀ i < p, ¬ Crossing j U i) :
    ∀ i < p, ¬ IsSwap (proj (adv^[i] (start j U))) (coin (adv^[i] (start j U))) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hsw
    have hσ := sigma_false j U i (fun k hk => ih k hk (by omega))
    exact h i hi ((isSwap_iff_crossing j U i hU hσ).1 hsw)

/-- **Up to the first crossing, every closure is a strict reversal (`j ≥ 2`).** If no crossing
happens before time `p` and the odd-count gap is closed at `p`, then
`T^p (3^j U - 1) < T^p (U - 1)`. -/
theorem lt_of_closed (j : ℕ) (hj : 2 ≤ j) (U p : ℕ) (hU : 1 ≤ U)
    (hno : ∀ i < p, ¬ Crossing j U i)
    (hgap : shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j) :
    shortcutStep^[p] (3 ^ j * U - 1) < shortcutStep^[p] (U - 1) := by
  have hns := no_swap_of_no_crossing j U p hU hno
  have hσ := sigma_false j U p hns
  have hH := H_iter j hj U p hns
  obtain ⟨hX, hY, hkX, hkY⟩ := orbit_eq j U hU p
  obtain ⟨hrel, hg⟩ := (iter_inv (start_inv j U) p).1 hσ
  rw [hkX, hkY] at hg
  have hm0 : (adv^[p] (start j U)).m = 0 := by omega
  have hb : (adv^[p] (start j U)).b ≤ -1 := by
    rcases hH with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩
    · simp only [proj] at h1; omega
    · simp only [proj] at h1; omega
    · simp only [proj] at h1; omega
    · simpa [proj] using h2
  rw [hm0, hX, hY] at hrel
  simp only [pow_zero, one_mul] at hrel
  omega

/-- **Every gap-`j` merge is preceded by a crossing (`j ≥ 2`)**, at which the order is reversed. -/
theorem exists_crossing_of_merge (j : ℕ) (hj : 2 ≤ j) (U p : ℕ) (hU : 1 ≤ U)
    (hmerge : shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
      shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j) :
    ∃ i < p, Crossing j U i ∧ shortcutStep^[i] (3 ^ j * U - 1) < shortcutStep^[i] (U - 1) := by
  obtain ⟨i, hi, h1, h2, h3, h4⟩ := merge_after_swap j hj U p hU hmerge
  exact ⟨i, hi, ⟨h1, h3, h4⟩, h2⟩

/-- **`j ≥ 2` is needed** in `lt_of_closed` and `exists_crossing_of_merge`: for `j = 1` and every
`U = 4t + 3`, the pair merges at time `2` with gap `1`, the gap is open at times `0` and `1`
(so there is no crossing before the merge), and `T^i (U - 1) < T^i (3U - 1)` for `i < 2`. -/
theorem gap_one_merge (t : ℕ) :
    shortcutStep^[2] (3 ^ 1 * (4 * t + 3) - 1) = shortcutStep^[2] (4 * t + 3 - 1) ∧
    shortcutOddCount 2 (4 * t + 3 - 1) = shortcutOddCount 2 (3 ^ 1 * (4 * t + 3) - 1) + 1 ∧
    (∀ i < 2, shortcutOddCount i (4 * t + 3 - 1) ≠ shortcutOddCount i (3 ^ 1 * (4 * t + 3) - 1) + 1) ∧
    (∀ i < 2, shortcutStep^[i] (4 * t + 3 - 1) < shortcutStep^[i] (3 ^ 1 * (4 * t + 3) - 1)) := by
  have ex : 4 * t + 3 - 1 = 2 * (2 * t + 1) := by omega
  have ey : 3 ^ 1 * (4 * t + 3) - 1 = 2 * (2 * (3 * t + 2)) := by omega
  have a1 : shortcutStep (2 * (2 * t + 1)) = 2 * t + 1 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have a2 : shortcutStep (2 * t + 1) = 3 * t + 2 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have b1 : shortcutStep (2 * (2 * (3 * t + 2))) = 2 * (3 * t + 2) := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have b2 : shortcutStep (2 * (3 * t + 2)) = 3 * t + 2 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have o0 : ∀ n, shortcutOddCount 0 n = 0 := fun n => by simp [shortcutOddCount]
  have ox1 : shortcutOddCount 1 (2 * (2 * t + 1)) = 0 := by
    rw [shortcutOddCount_succ_last, o0, Function.iterate_zero_apply]; omega
  have ox2 : shortcutOddCount 2 (2 * (2 * t + 1)) = 1 := by
    rw [shortcutOddCount_succ_last, ox1, Function.iterate_one, a1]; omega
  have oy1 : shortcutOddCount 1 (2 * (2 * (3 * t + 2))) = 0 := by
    rw [shortcutOddCount_succ_last, o0, Function.iterate_zero_apply]; omega
  have oy2 : shortcutOddCount 2 (2 * (2 * (3 * t + 2))) = 0 := by
    rw [shortcutOddCount_succ_last, oy1, Function.iterate_one, b1]; omega
  rw [ex, ey]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [a1, a2, b1, b2]
  · rw [ox2, oy2]
  · intro i hi
    interval_cases i
    · rw [o0, o0]; omega
    · rw [ox1, oy1]; omega
  · intro i hi
    interval_cases i
    · simp; omega
    · simp [a1, b1]; omega

/-! ## Merge certificates are exactly the merges of the actual pair

`TowerMersenneGate.certOk j c n p` is a finite check on the residue `c` mod `2^n`, and
`TowerMersenneGate.merge` lifts it to every `U ≡ c (mod 2^n)`. Conversely the actual pair is its
own certificate (`c = U`, `n = U + p`). So *some certificate of index `j` pays `U` iff the orbits of
`U - 1` and `3^j U - 1` themselves merge with equal clocks and gap `j`* (`exists_cert_iff`), and on
the tower the gate is paid by a certificate iff it is paid by the actual pair (`gate_of_merge`).

Natural orbits end in the cycle `1 → 2 → 1`, which a 2-adic merge argument does not see. If two
orbits first meet with the wrong gap, or reach `{1, 2}` (or `0`) apart, they never merge with gap
`j` (`noMerge_sound`). `noMerge` is the corresponding Boolean run, and `no_cert_1433` checks it
for all `229` indices at the tower member `h = 230`, `w = 1433`: **no merge certificate of any
index `3 ≤ j ≤ h + 1` pays the gate there**, so certificates alone do not reach every member of
the tower. -/

open TowerMersenneGate in
/-- **Certificates are exactly actual merges.** For `U ≥ 1`, some certificate `(j, c, n, p)` with
`U ≡ c (mod 2^n)` exists iff `T^p (3^j U - 1) = T^p (U - 1)` with odd counts differing by `j`
for some `p`. -/
theorem exists_cert_iff (j U : ℕ) (hU : 1 ≤ U) :
    (∃ c n p, certOk j c n p = true ∧ U % 2 ^ n = c) ↔
      ∃ p, shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
        shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j := by
  constructor
  · rintro ⟨c, n, p, hc, hUc⟩
    refine ⟨p, merge hc hUc, ?_⟩
    have hc' := hc
    simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
    obtain ⟨⟨⟨⟨hc0, -⟩, hpn⟩, -⟩, hodd⟩ := hc'
    obtain ⟨t, rfl⟩ : ∃ t, U = c + 2 ^ n * t :=
      ⟨U / 2 ^ n, by rw [← hUc]; exact (Nat.mod_add_div U _).symm⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = p + d := ⟨n - p, by omega⟩
    have h3 : 1 ≤ 3 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have eA : 3 ^ j * (c + 2 ^ (p + d) * t) - 1 = (3 ^ j * c - 1) + 2 ^ p * (3 ^ j * 2 ^ d * t) := by
      have : 3 ^ j * (c + 2 ^ (p + d) * t) = 3 ^ j * c + 2 ^ p * (3 ^ j * 2 ^ d * t) := by
        rw [pow_add]; ring
      rw [this]; omega
    have eB : c + 2 ^ (p + d) * t - 1 = (c - 1) + 2 ^ p * (2 ^ d * t) := by
      have : c + 2 ^ (p + d) * t = c + 2 ^ p * (2 ^ d * t) := by rw [pow_add]; ring
      rw [this]; omega
    rw [eA, eB, shortcutOddCount_add_pow, shortcutOddCount_add_pow]
    exact hodd
  · rintro ⟨p, hT, hodd⟩
    refine ⟨U, U + p, p, ?_, ?_⟩
    · have hlt : U < 2 ^ (U + p) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨by omega, hlt⟩, by omega⟩, hT⟩, hodd⟩
    · exact Nat.mod_eq_of_lt
        (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))

open TowerMersenneGate in
/-- **The actual pair pays the tower gate.** On the tower (`h ≥ 230`, `2^h w = 17 + 243 k`), an
equal-clock gap-`j` merge of `U - 1` and `3^j U - 1` for `U = 3^(h+2-j) w`, `3 ≤ j ≤ h + 1`, gives
the gate `P B ↔ P (9B - 1)` at `B = 10 + 144 k` for every shortcut-invariant `P` with Below. -/
theorem gate_of_merge {h w k j p : ℕ} (hh : 230 ≤ h) (hj : 3 ≤ j) (hjh : j ≤ h + 1)
    (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hmerge : shortcutStep^[p] (3 ^ j * (3 ^ (h + 2 - j) * w) - 1) =
        shortcutStep^[p] (3 ^ (h + 2 - j) * w - 1) ∧
      shortcutOddCount p (3 ^ (h + 2 - j) * w - 1) =
        shortcutOddCount p (3 ^ j * (3 ^ (h + 2 - j) * w) - 1) + j)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hU : 1 ≤ 3 ^ (h + 2 - j) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c, n, q, hc, hUc⟩ := (exists_cert_iff j _ hU).2 ⟨p, hmerge⟩
  exact gate_of_cert hh hj hjh hw hv hc hUc hp below

/-- Two orbits that meet stay together, and their odd counts then differ by a constant. -/
theorem meet_forever {a b t : ℕ} (h : shortcutStep^[t] a = shortcutStep^[t] b) (d : ℕ) :
    shortcutStep^[t + d] a = shortcutStep^[t + d] b ∧
      shortcutOddCount (t + d) a + shortcutOddCount t b =
        shortcutOddCount (t + d) b + shortcutOddCount t a := by
  induction d with
  | zero => exact ⟨h, by simp only [Nat.add_zero]; omega⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [← add_assoc, iterate_succ_apply', iterate_succ_apply', h1]
    · rw [← add_assoc, shortcutOddCount_succ_last, shortcutOddCount_succ_last, h1]; omega

/-- Distinct points of `{0, 1, 2}` never meet: `0` is fixed and `1 ↔ 2` alternate. -/
theorem small_apart {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hxy : x ≠ y) (d : ℕ) :
    shortcutStep^[d] x ≤ 2 ∧ shortcutStep^[d] y ≤ 2 ∧ shortcutStep^[d] x ≠ shortcutStep^[d] y := by
  induction d with
  | zero => exact ⟨hx, hy, hxy⟩
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [iterate_succ_apply', iterate_succ_apply']
    generalize shortcutStep^[d] x = u at h1 h3
    generalize shortcutStep^[d] y = v at h2 h3
    have s0 : shortcutStep 0 = 0 := by rw [shortcutStep_of_mod_two_eq_zero (by norm_num)]
    have s1 : shortcutStep 1 = 2 := by rw [shortcutStep_of_mod_two_eq_one (by norm_num)]
    have s2 : shortcutStep 2 = 1 := by rw [shortcutStep_of_mod_two_eq_zero (by norm_num)]
    interval_cases u <;> interval_cases v <;> simp_all

/-- The shortcut step as a Boolean program, for kernel evaluation. -/
def st (n : ℕ) : ℕ := bif Nat.beq (n % 2) 0 then n / 2 else (3 * n + 1) / 2

theorem st_eq (n : ℕ) : st n = shortcutStep n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [shortcutStep_of_mod_two_eq_zero h]; simp [st, h]
  · rw [shortcutStep_of_mod_two_eq_one h]; simp [st, h]

/-- `noMerge j f x y kx ky` runs the two orbits for at most `f` steps from the current points
`x`, `y` with odd counts `kx`, `ky`. It answers `true` when they meet with `kx ≠ ky + j`, or sit
apart in `{0, 1, 2}`; then they never merge with gap `j` (`noMerge_sound`). -/
def noMerge (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, x, y, kx, ky =>
    bif Nat.beq x y then !(Nat.beq kx (ky + j))
    else bif Nat.ble x 2 && Nat.ble y 2 then true
    else noMerge j f (st x) (st y) (kx + x % 2) (ky + y % 2)

theorem noMerge_run (j a b : ℕ) : ∀ (f t : ℕ), (∀ i < t, shortcutStep^[i] a ≠ shortcutStep^[i] b) →
    noMerge j f (shortcutStep^[t] a) (shortcutStep^[t] b) (shortcutOddCount t a)
      (shortcutOddCount t b) = true →
    ∀ q, ¬ (shortcutStep^[q] a = shortcutStep^[q] b ∧
      shortcutOddCount q a = shortcutOddCount q b + j) := by
  intro f
  induction f with
  | zero => intro t _ h; simp [noMerge] at h
  | succ f ih =>
    intro t hbefore h q ⟨hq, hk⟩
    by_cases hm : shortcutStep^[t] a = shortcutStep^[t] b
    · have hnb : Nat.beq (shortcutStep^[t] a) (shortcutStep^[t] b) = true := by
        rw [hm]; exact Nat.beq_refl _
      simp only [noMerge, hnb, Bool.cond_true, Bool.not_eq_true'] at h
      have hne : shortcutOddCount t a ≠ shortcutOddCount t b + j := by
        intro he; rw [he] at h; simp at h
      by_cases hqt : q < t
      · exact hbefore q hqt hq
      · obtain ⟨d, rfl⟩ : ∃ d, q = t + d := ⟨q - t, by omega⟩
        have := (meet_forever hm d).2
        omega
    · have hnb : Nat.beq (shortcutStep^[t] a) (shortcutStep^[t] b) = false := by
        rw [Bool.eq_false_iff]; intro hb; exact hm (Nat.eq_of_beq_eq_true hb)
      by_cases hs : shortcutStep^[t] a ≤ 2 ∧ shortcutStep^[t] b ≤ 2
      · by_cases hqt : q < t
        · exact hbefore q hqt hq
        · obtain ⟨d, rfl⟩ : ∃ d, q = t + d := ⟨q - t, by omega⟩
          have := (small_apart hs.1 hs.2 hm d).2.2
          rw [add_comm t d, iterate_add_apply, iterate_add_apply] at hq
          exact this hq
      · have hsb : (Nat.ble (shortcutStep^[t] a) 2 && Nat.ble (shortcutStep^[t] b) 2) = false := by
          rw [Bool.eq_false_iff]; intro hb
          simp only [Bool.and_eq_true] at hb
          exact hs ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩
        simp only [noMerge, hnb, hsb, Bool.cond_false] at h
        rw [st_eq, st_eq, ← iterate_succ_apply' shortcutStep t a, ← iterate_succ_apply' shortcutStep t b,
          ← shortcutOddCount_succ_last, ← shortcutOddCount_succ_last] at h
        refine ih (t + 1) ?_ h q ⟨hq, hk⟩
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hbefore i hi
        · exact hm

/-- **Soundness of `noMerge`**: a `true` run from the start excludes every gap-`j` merge. -/
theorem noMerge_sound (j f a b : ℕ) (h : noMerge j f a b 0 0 = true) (q : ℕ) :
    ¬ (shortcutStep^[q] a = shortcutStep^[q] b ∧ shortcutOddCount q a = shortcutOddCount q b + j) := by
  have o0 : ∀ n, shortcutOddCount 0 n = 0 := fun n => by simp [shortcutOddCount]
  exact noMerge_run j a b f 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by simpa [o0] using h) q

/-- The check at a tower member: every index `3 ≤ j ≤ h + 1` fails. -/
def unpaid (h w f : ℕ) : Bool :=
  (List.range (h - 1)).all fun i =>
    noMerge (i + 3) f (3 ^ (h - 1 - i) * w - 1) (3 ^ (i + 3) * (3 ^ (h - 1 - i) * w) - 1) 0 0


open TowerMersenneGate in
/-- **A `true` run excludes every certificate.** If `noMerge j f (U - 1) (3^j U - 1) 0 0 = true`,
no certificate `(j, c, n, p)` has `U ≡ c (mod 2^n)`. -/
theorem no_cert_of_noMerge (j f U : ℕ) (hU : 1 ≤ U)
    (h : noMerge j f (U - 1) (3 ^ j * U - 1) 0 0 = true) (c n p : ℕ) (hc : certOk j c n p = true) :
    U % 2 ^ n ≠ c := by
  intro hUc
  obtain ⟨q, hq⟩ := (exists_cert_iff j U hU).1 ⟨c, n, p, hc, hUc⟩
  exact noMerge_sound j f _ _ h q ⟨hq.1.symm, hq.2⟩

/-- `h = 230`, `w = 1433` is a tower member. -/
theorem tower_1433 : 2 ^ 230 * 1433 = 17 + 243 * ((2 ^ 230 * 1433 - 17) / 243) := by norm_num

/-- The run for all `229` indices at `h = 230`, `w = 1433` (each pair is decided within `2113`
steps, when `3^232 · 1433 - 1` enters the cycle). -/
theorem unpaid_1433 : unpaid 230 1433 2200 = true := by decide +kernel

open TowerMersenneGate in
/-- **Certificates do not reach every tower member.** At `h = 230`, `w = 1433` no merge
certificate of any index `3 ≤ j ≤ h + 1` matches: for every `(j, c, n, p)` with
`certOk j c n p = true`, `3^(h+2-j) w mod 2^n ≠ c`. So `TowerMersenneGate.gate_of_cert` (and every
lemma that pays the gate through it, such as `gate_of_merge`) never applies at this member. -/
theorem no_cert_1433 (j : ℕ) (hj : 3 ≤ j) (hjh : j ≤ 230 + 1) (c n p : ℕ)
    (hc : certOk j c n p = true) : (3 ^ (230 + 2 - j) * 1433) % 2 ^ n ≠ c := by
  have hU : 1 ≤ 3 ^ (230 + 2 - j) * 1433 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hall0 : ∀ i ∈ List.range (230 - 1), noMerge (i + 3) 2200 (3 ^ (230 - 1 - i) * 1433 - 1)
      (3 ^ (i + 3) * (3 ^ (230 - 1 - i) * 1433) - 1) 0 0 = true := by
    have := unpaid_1433
    unfold unpaid at this
    exact List.all_eq_true.mp this
  have hall := hall0 (j - 3) (List.mem_range.mpr (by omega))
  have e1 : 230 - 1 - (j - 3) = 230 + 2 - j := by omega
  have e2 : j - 3 + 3 = j := by omega
  rw [e1, e2] at hall
  exact no_cert_of_noMerge j 2200 _ hU hall c n p hc

end PairChainSurvival
end CollatzConjecture
