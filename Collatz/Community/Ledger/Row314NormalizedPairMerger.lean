import Collatz.Community.Ledger.Row314CommonRank

/-! Finite normalized-pair merger count theorem and reflected box-DP engine for the row-314
common-rank criteria (`lean-30e51f4240c2`, source `n-35f9845af6`).

1. `State` and `succ`: normalized affine-pair state `(k, c)` representing `y = 3^k * x + c` with
   odd smaller slope and `c ≥ 0` when `k = 0`, matching `merger_states.py` and
   `bounded_merger_probabilities.c` verbatim.
2. `step_affine_pair`: for every positive odd-stride affine pair `(a, d, b, e)` in state `st`,
   splitting `u = 2 * v + r` (`r ∈ {0, 1}`) produces two positive odd-stride child pairs in states
   `succ st false` and `succ st true` (up to symmetry of the two arms).
3. `mergeCount_split` & `dp_lower_bound`: using the odd-stride measure-preserving parity split on
   `List.range (2 ^ j)`, any box-DP table sequence `L` initialized at `L 0 ⟨0, 0⟩ ≤ 2 ^ bits`
   (zero elsewhere) with downward-rounded updates `L (j + 1) st ≤ (L j (succ st false) + L j (succ st true)) / 2`
   (zero on box escape) satisfies `L j st * 2 ^ j ≤ mergeCount a d b e j * 2 ^ bits`.
4. `odd_congruence_bound`: restricting the free cofactor to `u = r + M * t` modulo any odd `M`
   preserves odd stride and state `st`, so the exact same lower bound holds on every odd congruence.
5. `paid_of_merged_at` & `row314_paid_count_bound`: every ordinary row-314 merger satisfies
   `Row314CommonRank.Paid W` at EVERY rank `W`, transferring the lower bound directly to `Paid W`.
6. `QTree`, `boxDP`, and `boxDP_sound`: O(log N)-lookup 4-ary tree reflected box DP, proved to
   satisfy `dp_lower_bound` for every `(maxK, bound, bits, depth)` with
   `(maxK + 1) * (2 * bound + 1) ≤ 4 ^ (treeDepth + 1)`, plus an unconditional kernel-checked
   instantiation at `(maxK = 6, bound = 64, bits = 30, depth = 16)` on the 24-state H1 direct
   Independent population (`independent-h1-direct-merger-states.json`). -/

namespace CollatzConjecture.Row314NormalizedPairMerger

open Function
open Row314CommonRank (Paid parent)
open OriginalPaidRayResidual (Merged)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Normalized affine pair state `(k, c)`: `y = 3^k * x + c` with smaller odd slope on `x`,
and `c ≥ 0` when `k = 0`. -/
structure State where
  k : ℕ
  c : ℤ
deriving DecidableEq, Repr

def canonical (k : ℕ) (c : ℤ) : State :=
  ⟨k, if k = 0 then (c.natAbs : ℤ) else c⟩

def parityBit (z : ℤ) : ℕ := (z % 2).toNat

/-- Exact one-step normalized transition matching `merger_states.py` and
`bounded_merger_probabilities.c`. `s = false` is the even-`x` branch, `s = true` is the odd-`x`
branch. -/
def succ (st : State) (s : Bool) : State :=
  let sb : ℕ := if s then 1 else 0
  let t : ℕ := parityBit (st.c + (sb : ℤ))
  if st.k = 0 ∧ s = true ∧ t = 0 then
    ⟨1, (1 - 3 * st.c) / 2⟩
  else
    let l : ℕ := st.k + t - sb
    let p3t : ℤ := if t = 1 then 3 else 1
    let delta : ℤ := p3t * st.c + (t : ℤ) - (3 ^ l : ℤ) * (sb : ℤ)
    canonical l (delta / 2)

/-- Positive odd-stride affine pair `(a + d * u, b + e * u)` in normalized state `st`. -/
def ValidPair (a d b e : ℕ) (st : State) : Prop :=
  0 < a ∧ 0 < b ∧ d % 2 = 1 ∧ e = 3 ^ st.k * d ∧
  (b : ℤ) = (3 ^ st.k : ℤ) * (a : ℤ) + st.c ∧
  (st.k = 0 → 0 ≤ st.c)

private theorem pow3_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem pow3_int_mod2 (k : ℕ) : ((3 : ℤ) ^ k) % 2 = 1 := by
  have h : (3 ^ k : ℕ) % 2 = 1 := pow3_odd k
  exact_mod_cast h

private theorem shortcutStep_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem shortcutStep_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, hne]

private theorem parityBit_spec (z : ℤ) :
    (parityBit z = 0 ∧ z % 2 = 0) ∨ (parityBit z = 1 ∧ z % 2 = 1) := by
  unfold parityBit
  have h1 : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  have h2 : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
  rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h
  · left; exact ⟨by rw [h]; rfl, h⟩
  · right; exact ⟨by rw [h]; rfl, h⟩

/-- Restricting the free cofactor `u = r + M * t` modulo any odd `M` preserves `ValidPair` and
its normalized state `st`. -/
theorem odd_congruence_pair {a d b e r M : ℕ} {st : State}
    (hv : ValidPair a d b e st) (hM : M % 2 = 1) :
    ValidPair (a + d * r) (d * M) (b + e * r) (e * M) st := by
  obtain ⟨ha, hb, hd, he, hc, hnn⟩ := hv
  refine ⟨by omega, by omega, ?_, ?_, ?_, hnn⟩
  · rw [Nat.mul_mod, hd, hM]
  · rw [he]; ring
  · push_cast
    have hez : (e : ℤ) = (3 : ℤ) ^ st.k * (d : ℤ) := by exact_mod_cast he
    rw [hc, hez]
    ring

/-- Exact one-step affine branch lemma: on the sub-progression `u = 2 * v + r` (`r < 2`),
applying one shortcut step to both arms yields a valid positive odd-stride affine pair (possibly
swapped) in state `succ st (decide ((a + d * r) % 2 = 1))`. -/
theorem step_branch {a d b e r : ℕ} {st : State} (hv : ValidPair a d b e st) :
    let s := decide ((a + d * r) % 2 = 1)
    ∃ a' d' b' e' : ℕ, ValidPair a' d' b' e' (succ st s) ∧
      ((∀ v, shortcutStep (a + d * (2 * v + r)) = a' + d' * v ∧
             shortcutStep (b + e * (2 * v + r)) = b' + e' * v) ∨
       (∀ v, shortcutStep (b + e * (2 * v + r)) = a' + d' * v ∧
             shortcutStep (a + d * (2 * v + r)) = b' + e' * v)) := by
  intro s
  obtain ⟨ha, hb, hd, he, hc, hnn⟩ := hv
  set x0 := a + d * r
  set y0 := b + e * r
  have hx0pos : 0 < x0 := by dsimp [x0]; omega
  have hy0pos : 0 < y0 := by dsimp [y0]; omega
  have hy0_eq : (y0 : ℤ) = (3 : ℤ) ^ st.k * (x0 : ℤ) + st.c := by
    dsimp [x0, y0]
    push_cast
    have hez : (e : ℤ) = (3 : ℤ) ^ st.k * (d : ℤ) := by exact_mod_cast he
    rw [hc, hez]; ring
  set sb : ℕ := if s then 1 else 0
  have hsb_bin : sb = 0 ∨ sb = 1 := by dsimp [sb]; split <;> simp
  have hsb_eq : x0 % 2 = sb := by
    dsimp [sb, s, x0]
    cases h : (a + d * r) % 2 == 1 <;> simp_all <;> omega
  set t : ℕ := parityBit (st.c + (sb : ℤ))
  have ht_bin : t = 0 ∨ t = 1 := by
    rcases parityBit_spec (st.c + (sb : ℤ)) with ⟨ht0, _⟩ | ⟨ht1, _⟩
    · left; exact ht0
    · right; exact ht1
  have ht_eq : y0 % 2 = t := by
    have hp3 := pow3_int_mod2 st.k
    have hx0z : (x0 : ℤ) % 2 = (sb : ℤ) := by exact_mod_cast hsb_eq
    have hy0z : (y0 : ℤ) % 2 = (st.c + (sb : ℤ)) % 2 := by
      rw [hy0_eq, Int.add_emod, Int.mul_emod, hp3, hx0z, one_mul]
      have hsb_lt : (sb : ℤ) < 2 := by omega
      have hsb_ge : 0 ≤ (sb : ℤ) := Nat.cast_nonneg sb
      rw [Int.emod_eq_of_lt hsb_ge hsb_lt, Int.add_comm, Int.emod_add_emod]
    rcases parityBit_spec (st.c + (sb : ℤ)) with ⟨ht0, hm0⟩ | ⟨ht1, hm1⟩
    · have : (y0 : ℤ) % 2 = 0 := by rw [hy0z, hm0]
      have : y0 % 2 = 0 := by exact_mod_cast this
      dsimp [t]; omega
    · have : (y0 : ℤ) % 2 = 1 := by rw [hy0z, hm1]
      have : y0 % 2 = 1 := by exact_mod_cast this
      dsimp [t]; omega
  -- Define raw child endpoints `(ax, dx)` and `(ay, dy)`
  set ax := if sb = 0 then x0 / 2 else (3 * x0 + 1) / 2
  set dx := if sb = 0 then d else 3 * d
  set ay := if t = 0 then y0 / 2 else (3 * y0 + 1) / 2
  set dy := if t = 0 then e else 3 * e
  have hax_pos : 0 < ax := by
    dsimp [ax]; split_ifs <;> omega
  have hay_pos : 0 < ay := by
    dsimp [ay]; split_ifs <;> omega
  have hdx_odd : dx % 2 = 1 := by
    dsimp [dx]; split_ifs <;> omega
  have hdy_odd : dy % 2 = 1 := by
    have he_odd : e % 2 = 1 := by rw [he, Nat.mul_mod, pow3_odd, hd]
    dsimp [dy]; split_ifs <;> omega
  have hstep_x : ∀ v, shortcutStep (a + d * (2 * v + r)) = ax + dx * v := by
    intro v
    have heq : a + d * (2 * v + r) = x0 + 2 * (d * v) := by dsimp [x0]; ring
    rw [heq]
    dsimp [ax, dx]
    by_cases h0 : sb = 0
    · simp only [h0, ↓reduceIte]
      rw [shortcutStep_even (by omega), Nat.add_mul_div_left _ _ (by decide)]
    · have h1 : sb = 1 := by omega
      simp only [h0, ↓reduceIte]
      rw [shortcutStep_odd (by omega)]
      have hlin : 3 * (x0 + 2 * (d * v)) + 1 = (3 * x0 + 1) + 2 * ((3 * d) * v) := by ring
      rw [hlin, Nat.add_mul_div_left _ _ (by decide)]
  have hstep_y : ∀ v, shortcutStep (b + e * (2 * v + r)) = ay + dy * v := by
    intro v
    have heq : b + e * (2 * v + r) = y0 + 2 * (e * v) := by dsimp [y0]; ring
    rw [heq]
    dsimp [ay, dy]
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]
      rw [shortcutStep_even (by omega), Nat.add_mul_div_left _ _ (by decide)]
    · have h1 : t = 1 := by omega
      simp only [h0, ↓reduceIte]
      rw [shortcutStep_odd (by omega)]
      have hlin : 3 * (y0 + 2 * (e * v)) + 1 = (3 * y0 + 1) + 2 * ((3 * e) * v) := by ring
      rw [hlin, Nat.add_mul_div_left _ _ (by decide)]
  have h2ax : 2 * (ax : ℤ) = (if sb = 1 then 3 else 1) * (x0 : ℤ) + (sb : ℤ) := by
    dsimp [ax]
    by_cases h0 : sb = 0
    · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 1) by decide, Nat.cast_zero, one_mul, add_zero]
      have hnat : 2 * (x0 / 2) = x0 := by omega
      exact_mod_cast hnat
    · have h1 : sb = 1 := by omega
      simp only [h1, ↓reduceIte, Nat.cast_one]
      have hnat : 2 * ((3 * x0 + 1) / 2) = 3 * x0 + 1 := by omega
      exact_mod_cast hnat
  have h2ay : 2 * (ay : ℤ) = (if t = 1 then 3 else 1) * (y0 : ℤ) + (t : ℤ) := by
    dsimp [ay]
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 1) by decide, Nat.cast_zero, one_mul, add_zero]
      have hnat : 2 * (y0 / 2) = y0 := by omega
      exact_mod_cast hnat
    · have h1 : t = 1 := by omega
      simp only [h1, ↓reduceIte, Nat.cast_one]
      have hnat : 2 * ((3 * y0 + 1) / 2) = 3 * y0 + 1 := by omega
      exact_mod_cast hnat
  -- Split on the swap case `st.k = 0 ∧ s = true ∧ t = 0`
  by_cases hswap : st.k = 0 ∧ s = true ∧ t = 0
  · obtain ⟨hk0, hstrue, ht0⟩ := hswap
    have hsb1 : sb = 1 := by simp [sb, hstrue]
    have hsucc : succ st s = ⟨1, (1 - 3 * st.c) / 2⟩ := by
      change (if st.k = 0 ∧ s = true ∧ t = 0 then State.mk 1 ((1 - 3 * st.c) / 2) else _) = _
      simp only [hk0, hstrue, ht0, ↓reduceIte, and_self]
    rw [hsucc]
    refine ⟨ay, dy, ax, dx, ?_, Or.inr (fun v => ⟨hstep_y v, hstep_x v⟩)⟩
    have hdx_eq : dx = 3 ^ 1 * dy := by
      dsimp [dx, dy]; simp only [hsb1, ht0, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide]
      rw [he, hk0]; ring
    have hc_odd : (1 - 3 * st.c) % 2 = 0 := by
      rcases parityBit_spec (st.c + (sb : ℤ)) with ⟨_, hm0⟩ | ⟨ht1, _⟩
      · rw [hsb1] at hm0; omega
      · dsimp [t] at ht0; omega
    have hrel : (ax : ℤ) = (3 : ℤ) ^ 1 * (ay : ℤ) + (1 - 3 * st.c) / 2 := by
      simp only [hsb1, ↓reduceIte, Nat.cast_one] at h2ax
      simp only [ht0, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte, Nat.cast_zero, one_mul, add_zero] at h2ay
      rw [hk0, pow_zero, one_mul] at hy0_eq
      have h2 : 2 * (ax : ℤ) = 2 * (3 * (ay : ℤ)) + (1 - 3 * st.c) := by linarith
      have hdiv : 2 * ((1 - 3 * st.c) / 2) = 1 - 3 * st.c := by omega
      linarith
    exact ⟨hay_pos, hax_pos, hdy_odd, hdx_eq, hrel, fun h => by cases h⟩
  · -- Non-swap slope case: `l = st.k + t - sb` has `l + sb = st.k + t`
    have hsb_le : sb ≤ st.k + t := by
      by_contra hlt
      have hk0 : st.k = 0 := by omega
      have ht0 : t = 0 := by omega
      have hsb1 : sb = 1 := by omega
      have hstrue : s = true := by dsimp [sb] at hsb1; cases s <;> simp_all
      exact hswap ⟨hk0, hstrue, ht0⟩
    set l : ℕ := st.k + t - sb
    have hl_add : l + sb = st.k + t := by omega
    set p3t : ℤ := if t = 1 then 3 else 1
    set delta : ℤ := p3t * st.c + (t : ℤ) - (3 : ℤ) ^ l * (sb : ℤ)
    have hsucc : succ st s = canonical l (delta / 2) := by
      change (if st.k = 0 ∧ s = true ∧ t = 0 then _ else canonical l (delta / 2)) = _
      simp only [hswap, ↓reduceIte]
    have hdy_eq : dy = 3 ^ l * dx := by
      dsimp [dx, dy]
      by_cases hsb0 : sb = 0 <;> by_cases ht0 : t = 0
      · simp only [hsb0, ht0, ↓reduceIte]
        have hl : l = st.k := by omega
        rw [he, hl]
      · have ht1 : t = 1 := by omega
        simp only [hsb0, ht0, ↓reduceIte]
        have hl : l = st.k + 1 := by omega
        rw [he, hl, pow_succ']; ring
      · have hsb1 : sb = 1 := by omega
        simp only [hsb0, ht0, ↓reduceIte]
        have hk : st.k = l + 1 := by omega
        rw [he, hk, pow_succ']; ring
      · have hsb1 : sb = 1 := by omega
        have ht1 : t = 1 := by omega
        simp only [hsb0, ht0, ↓reduceIte]
        have hl : l = st.k := by omega
        rw [he, hl]; ring
    have h2rel : 2 * ((ay : ℤ) - (3 : ℤ) ^ l * (ax : ℤ)) = delta := by
      have hmul : p3t * (3 : ℤ) ^ st.k = (3 : ℤ) ^ l * (if sb = 1 then 3 else 1) := by
        dsimp [p3t]
        by_cases hsb0 : sb = 0 <;> by_cases ht0 : t = 0
        · simp only [hsb0, ht0, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte]
          have hl : l = st.k := by omega
          rw [hl]; ring
        · have ht1 : t = 1 := by omega
          simp only [hsb0, ht1, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte]
          have hl : l = st.k + 1 := by omega
          rw [hl, pow_succ']; ring
        · have hsb1 : sb = 1 := by omega
          simp only [hsb1, ht0, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte]
          have hk : st.k = l + 1 := by omega
          rw [hk, pow_succ']; ring
        · have hsb1 : sb = 1 := by omega
          have ht1 : t = 1 := by omega
          simp only [hsb1, ht1, ↓reduceIte]
          have hl : l = st.k := by omega
          rw [hl]; ring
      dsimp [delta]
      calc 2 * ((ay : ℤ) - (3 : ℤ) ^ l * (ax : ℤ))
          = 2 * (ay : ℤ) - (3 : ℤ) ^ l * (2 * (ax : ℤ)) := by ring
        _ = (p3t * (y0 : ℤ) + (t : ℤ)) -
            (3 : ℤ) ^ l * ((if sb = 1 then 3 else 1) * (x0 : ℤ) + (sb : ℤ)) := by
            rw [h2ay, h2ax]
        _ = (p3t * (3 : ℤ) ^ st.k - (3 : ℤ) ^ l * (if sb = 1 then 3 else 1)) * (x0 : ℤ) +
            (p3t * st.c + (t : ℤ) - (3 : ℤ) ^ l * (sb : ℤ)) := by rw [hy0_eq]; ring
        _ = p3t * st.c + (t : ℤ) - (3 : ℤ) ^ l * (sb : ℤ) := by rw [hmul]; ring
    have hrel : (ay : ℤ) = (3 : ℤ) ^ l * (ax : ℤ) + delta / 2 := by
      have heven : delta % 2 = 0 := by omega
      have hdiv : 2 * (delta / 2) = delta := by omega
      linarith
    rw [hsucc]
    unfold canonical
    by_cases hl0 : l = 0
    · simp only [hl0, ↓reduceIte]
      by_cases hneg : 0 ≤ delta / 2
      · refine ⟨ax, dx, ay, dy, ?_, Or.inl (fun v => ⟨hstep_x v, hstep_y v⟩)⟩
        have habs : ((delta / 2).natAbs : ℤ) = delta / 2 := Int.natAbs_of_nonneg hneg
        rw [hl0] at hdy_eq hrel
        exact ⟨hax_pos, hay_pos, hdx_odd, hdy_eq, by rw [habs]; exact hrel, fun _ => Int.natCast_nonneg _⟩
      · refine ⟨ay, dy, ax, dx, ?_, Or.inr (fun v => ⟨hstep_y v, hstep_x v⟩)⟩
        have habs : ((delta / 2).natAbs : ℤ) = -(delta / 2) := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [hl0, pow_zero, one_mul] at hdy_eq hrel
        exact ⟨hay_pos, hax_pos, hdy_odd, by rw [pow_zero, one_mul, hdy_eq],
          by rw [pow_zero, one_mul, habs]; linarith, fun _ => Int.natCast_nonneg _⟩
    · simp only [hl0, ↓reduceIte]
      refine ⟨ax, dx, ay, dy, ?_, Or.inl (fun v => ⟨hstep_x v, hstep_y v⟩)⟩
      exact ⟨hax_pos, hay_pos, hdx_odd, hdy_eq, hrel, fun h => (hl0 h).elim⟩

/-- Number of residues `u < 2 ^ j` whose affine endpoints meet at time `j`. -/
def mergeCount (a d b e j : ℕ) : ℕ :=
  ((List.range (2 ^ j)).filter
    (fun u => decide (shortcutStep^[j] (a + d * u) = shortcutStep^[j] (b + e * u)))).length

theorem mergeCount_symm (a d b e j : ℕ) : mergeCount a d b e j = mergeCount b e a d j := by
  unfold mergeCount
  congr 1
  apply List.filter_congr
  intro u _
  by_cases h : shortcutStep^[j] (a + d * u) = shortcutStep^[j] (b + e * u)
  · simp [h]
  · have h' : shortcutStep^[j] (b + e * u) ≠ shortcutStep^[j] (a + d * u) := Ne.symm h
    simp [h, h']

private theorem range_two_mul_filter_length (n : ℕ) (p : ℕ → Bool) :
    ((List.range (2 * n)).filter p).length =
      ((List.range n).filter (fun v => p (2 * v))).length +
      ((List.range n).filter (fun v => p (2 * v + 1))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1, List.range_succ (n := 2 * n + 1), List.range_succ (n := 2 * n), List.range_succ (n := n)]
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    rw [ih]
    cases p (2 * n) <;> cases p (2 * n + 1) <;> simp <;> omega

/-- General finite-box DP lower bound: for any table sequence `L : ℕ → State → ℕ` with
`L 0 st ≤ (if st = ⟨0, 0⟩ then 2 ^ bits else 0)` and
`L (j + 1) st ≤ (L j (succ st false) + L j (succ st true)) / 2`, the number of cofactor residues
`u < 2 ^ j` merging by time `j` satisfies `L j st * 2 ^ j ≤ mergeCount a d b e j * 2 ^ bits`. -/
theorem dp_lower_bound (L : ℕ → State → ℕ) (bits : ℕ)
    (h0 : ∀ st, L 0 st ≤ if st = ⟨0, 0⟩ then 2 ^ bits else 0)
    (hstep : ∀ j st, L (j + 1) st ≤ (L j (succ st false) + L j (succ st true)) / 2) :
    ∀ (j a d b e : ℕ) (st : State), ValidPair a d b e st →
      L j st * 2 ^ j ≤ mergeCount a d b e j * 2 ^ bits := by
  intro j
  induction j with
  | zero =>
    intro a d b e st hv
    by_cases heq : st = ⟨0, 0⟩
    · subst heq
      obtain ⟨_, _, _, _, hc, _⟩ := hv
      have hab : a = b := by simp at hc; omega
      have hmc : mergeCount a d b e 0 = 1 := by
        unfold mergeCount
        simp [hab]
      have hL := h0 ⟨0, 0⟩
      simp only [↓reduceIte] at hL
      rw [hmc, pow_zero, mul_one, one_mul]
      exact hL
    · have hL := h0 st
      simp only [heq, ↓reduceIte] at hL
      have : L 0 st = 0 := by omega
      rw [this, zero_mul]
      exact Nat.zero_le _
  | succ j ih =>
    intro a d b e st hv
    have hd : d % 2 = 1 := hv.2.2.1
    -- Split `List.range (2 ^ (j + 1))` into even `2 * v` and odd `2 * v + 1`
    have hsplit : mergeCount a d b e (j + 1) =
        ((List.range (2 ^ j)).filter
          (fun v => decide (shortcutStep^[j] (shortcutStep (a + d * (2 * v + 0))) =
                            shortcutStep^[j] (shortcutStep (b + e * (2 * v + 0)))))).length +
        ((List.range (2 ^ j)).filter
          (fun v => decide (shortcutStep^[j] (shortcutStep (a + d * (2 * v + 1))) =
                            shortcutStep^[j] (shortcutStep (b + e * (2 * v + 1)))))).length := by
      unfold mergeCount
      rw [pow_succ', range_two_mul_filter_length]
      rfl
    obtain ⟨a0, d0, b0, e0, hv0, hch0⟩ := step_branch (r := 0) hv
    obtain ⟨a1, d1, b1, e1, hv1, hch1⟩ := step_branch (r := 1) hv
    have hm0 : ((List.range (2 ^ j)).filter
        (fun v => decide (shortcutStep^[j] (shortcutStep (a + d * (2 * v + 0))) =
                          shortcutStep^[j] (shortcutStep (b + e * (2 * v + 0)))))).length =
        mergeCount a0 d0 b0 e0 j := by
      rcases hch0 with hdir | hsw
      · unfold mergeCount; congr 1; apply List.filter_congr; intro v _
        rw [(hdir v).1, (hdir v).2]
      · rw [mergeCount_symm]; unfold mergeCount; congr 1; apply List.filter_congr; intro v _
        rw [(hsw v).1, (hsw v).2]
    have hm1 : ((List.range (2 ^ j)).filter
        (fun v => decide (shortcutStep^[j] (shortcutStep (a + d * (2 * v + 1))) =
                          shortcutStep^[j] (shortcutStep (b + e * (2 * v + 1)))))).length =
        mergeCount a1 d1 b1 e1 j := by
      rcases hch1 with hdir | hsw
      · unfold mergeCount; congr 1; apply List.filter_congr; intro v _
        rw [(hdir v).1, (hdir v).2]
      · rw [mergeCount_symm]; unfold mergeCount; congr 1; apply List.filter_congr; intro v _
        rw [(hsw v).1, (hsw v).2]
    rw [hm0, hm1] at hsplit
    have hih0 := ih a0 d0 b0 e0 _ hv0
    have hih1 := ih a1 d1 b1 e1 _ hv1
    have hsum : (L j (succ st false) + L j (succ st true)) * 2 ^ j ≤
        mergeCount a d b e (j + 1) * 2 ^ bits := by
      rw [hsplit, Nat.add_mul, Nat.add_mul]
      by_cases ha : a % 2 = 0
      · have hs0 : decide ((a + d * 0) % 2 = 1) = false := by simp; omega
        have hs1 : decide ((a + d * 1) % 2 = 1) = true := by simp; omega
        rw [hs0] at hih0; rw [hs1] at hih1
        exact Nat.add_le_add hih0 hih1
      · have hs0 : decide ((a + d * 0) % 2 = 1) = true := by simp; omega
        have hs1 : decide ((a + d * 1) % 2 = 1) = false := by simp; omega
        rw [hs0] at hih0; rw [hs1] at hih1
        rw [Nat.add_comm (L j (succ st false) * 2 ^ j)]
        exact Nat.add_le_add hih0 hih1
    have hdiv := hstep j st
    have h2div : 2 * L (j + 1) st ≤ L j (succ st false) + L j (succ st true) := by omega
    calc L (j + 1) st * 2 ^ (j + 1)
        = (2 * L (j + 1) st) * 2 ^ j := by rw [pow_succ']; ring
      _ ≤ (L j (succ st false) + L j (succ st true)) * 2 ^ j := Nat.mul_le_mul_right _ h2div
      _ ≤ mergeCount a d b e (j + 1) * 2 ^ bits := hsum

/-- Odd-congruence lower bound: restricting `u = r + M * t` modulo any odd `M` preserves the exact
same finite-box DP lower bound on the fraction of residues `t < 2 ^ j` whose endpoints meet by
time `j`. -/
theorem odd_congruence_bound (L : ℕ → State → ℕ) (bits : ℕ)
    (h0 : ∀ st, L 0 st ≤ if st = ⟨0, 0⟩ then 2 ^ bits else 0)
    (hstep : ∀ j st, L (j + 1) st ≤ (L j (succ st false) + L j (succ st true)) / 2)
    {a d b e r M j : ℕ} {st : State} (hv : ValidPair a d b e st) (hM : M % 2 = 1) :
    L j st * 2 ^ j ≤ mergeCount (a + d * r) (d * M) (b + e * r) (e * M) j * 2 ^ bits :=
  dp_lower_bound L bits h0 hstep j _ _ _ _ st (odd_congruence_pair hv hM)

/-- Every ordinary same-clock merger of `parent h` and `9 * parent h - 1` is `Row314CommonRank.Paid`
at EVERY rank `W : ℕ → ℕ` (via the first disjunct `Merged`). -/
theorem paid_of_merged_at (W : ℕ → ℕ) {h k : ℕ}
    (hm : shortcutStep^[k] (parent h) = shortcutStep^[k] (9 * parent h - 1)) :
    Paid W h :=
  Or.inl ⟨k, hm⟩

/-- Row-314 instantiation: if a dyadic cylinder `h(u) = h0 + stride * u` reaches an odd-stride
affine pair `(a + d * u, b + e * u)` in state `st` after `p` forced prefix steps, then for EVERY
rank `W : ℕ → ℕ` and EVERY odd congruence `u = r + M * t` (`M % 2 = 1`), at least `L j st / 2^bits`
of the residues `t < 2 ^ j` satisfy `Row314CommonRank.Paid W (h0 + stride * (r + M * t))`. -/
theorem row314_paid_count_bound (W : ℕ → ℕ) (L : ℕ → State → ℕ) (bits : ℕ)
    (h0_init : ∀ st, L 0 st ≤ if st = ⟨0, 0⟩ then 2 ^ bits else 0)
    (hstep : ∀ j st, L (j + 1) st ≤ (L j (succ st false) + L j (succ st true)) / 2)
    {h0 stride p a d b e r M j : ℕ} {st : State}
    (hv : ValidPair a d b e st) (hM : M % 2 = 1)
    (hpref : ∀ u,
      (shortcutStep^[p] (parent (h0 + stride * u)) = a + d * u ∧
       shortcutStep^[p] (9 * parent (h0 + stride * u) - 1) = b + e * u) ∨
      (shortcutStep^[p] (parent (h0 + stride * u)) = b + e * u ∧
       shortcutStep^[p] (9 * parent (h0 + stride * u) - 1) = a + d * u)) :
    ∃ paidList : List ℕ,
      (∀ t ∈ paidList, t < 2 ^ j ∧ Paid W (h0 + stride * (r + M * t))) ∧
      paidList.Nodup ∧
      L j st * 2 ^ j ≤ paidList.length * 2 ^ bits := by
  let a' := a + d * r
  let d' := d * M
  let b' := b + e * r
  let e' := e * M
  let pl := (List.range (2 ^ j)).filter
    (fun t => decide (shortcutStep^[j] (a' + d' * t) = shortcutStep^[j] (b' + e' * t)))
  refine ⟨pl, ?_, List.Nodup.filter _ List.nodup_range,
    odd_congruence_bound L bits h0_init hstep hv hM⟩
  intro t ht
  rw [List.mem_filter] at ht
  obtain ⟨htr, hdec⟩ := ht
  have hlt : t < 2 ^ j := List.mem_range.mp htr
  have heq : shortcutStep^[j] (a' + d' * t) = shortcutStep^[j] (b' + e' * t) :=
    of_decide_eq_true hdec
  have hargA : a' + d' * t = a + d * (r + M * t) := by dsimp [a', d']; ring
  have hargB : b' + e' * t = b + e * (r + M * t) := by dsimp [b', e']; ring
  rw [hargA, hargB] at heq
  refine ⟨hlt, paid_of_merged_at W (k := j + p) ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  rcases hpref (r + M * t) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact heq
  · rw [h1, h2]; exact heq.symm

/-! ### Fast O(log N)-lookup 4-ary tree reflected box DP -/

inductive QTree where
  | leaf (v0 v1 v2 v3 : ℕ)
  | node (t0 t1 t2 t3 : QTree)
deriving Repr

def QTree.get : QTree → ℕ → ℕ
  | .leaf v0 v1 v2 v3, i =>
    match i % 4 with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | _ => v3
  | .node t0 t1 t2 t3, i =>
    match i % 4 with
    | 0 => t0.get (i / 4)
    | 1 => t1.get (i / 4)
    | 2 => t2.get (i / 4)
    | _ => t3.get (i / 4)

def QTree.build : ℕ → (ℕ → ℕ) → ℕ → ℕ → QTree
  | 0, f, off, str =>
    .leaf (f off) (f (off + str)) (f (off + 2 * str)) (f (off + 3 * str))
  | d + 1, f, off, str =>
    .node
      (QTree.build d f off (4 * str))
      (QTree.build d f (off + str) (4 * str))
      (QTree.build d f (off + 2 * str) (4 * str))
      (QTree.build d f (off + 3 * str) (4 * str))

theorem QTree.get_build : ∀ (d : ℕ) (f : ℕ → ℕ) (off str i : ℕ),
    i < 4 ^ (d + 1) → (QTree.build d f off str).get i = f (off + str * i)
  | 0, f, off, str, i, hi => by
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> simp [QTree.build, QTree.get] <;> ring_nf
  | d + 1, f, off, str, i, hi => by
    have hq : i / 4 < 4 ^ (d + 1) := by
      have : 4 ^ (d + 2) = 4 * 4 ^ (d + 1) := by rw [pow_succ']
      omega
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · simp only [QTree.build, QTree.get, h]
      rw [QTree.get_build d f off (4 * str) (i / 4) hq]
      have hq' : 4 * (i / 4) = i := by omega
      congr 1
      calc off + 4 * str * (i / 4) = off + str * (4 * (i / 4)) := by ring
        _ = off + str * i := by rw [hq']
    · simp only [QTree.build, QTree.get, h]
      rw [QTree.get_build d f (off + str) (4 * str) (i / 4) hq]
      have hq' : 4 * (i / 4) + 1 = i := by omega
      congr 1
      calc off + str + 4 * str * (i / 4) = off + str * (4 * (i / 4) + 1) := by ring
        _ = off + str * i := by rw [hq']
    · simp only [QTree.build, QTree.get, h]
      rw [QTree.get_build d f (off + 2 * str) (4 * str) (i / 4) hq]
      have hq' : 4 * (i / 4) + 2 = i := by omega
      congr 1
      calc off + 2 * str + 4 * str * (i / 4) = off + str * (4 * (i / 4) + 2) := by ring
        _ = off + str * i := by rw [hq']
    · simp only [QTree.build, QTree.get, h]
      rw [QTree.get_build d f (off + 3 * str) (4 * str) (i / 4) hq]
      have hq' : 4 * (i / 4) + 3 = i := by omega
      congr 1
      calc off + 3 * str + 4 * str * (i / 4) = off + str * (4 * (i / 4) + 3) := by ring
        _ = off + str * i := by rw [hq']

def inBox (maxK bound : ℕ) (st : State) : Bool :=
  decide (st.k ≤ maxK ∧ (- (bound : ℤ) ≤ st.c ∧ st.c ≤ (bound : ℤ)) ∧ (st.k = 0 → 0 ≤ st.c))

def stateIdx (bound : ℕ) (st : State) : ℕ :=
  st.k * (2 * bound + 1) + (st.c + (bound : ℤ)).toNat

def idxState (bound id : ℕ) : State :=
  ⟨id / (2 * bound + 1), ((id % (2 * bound + 1) : ℕ) : ℤ) - (bound : ℤ)⟩

theorem stateIdx_lt {maxK bound : ℕ} {st : State} (h : inBox maxK bound st = true) :
    stateIdx bound st < (maxK + 1) * (2 * bound + 1) := by
  unfold inBox at h
  obtain ⟨hk, ⟨hlo, hhi⟩, _⟩ := of_decide_eq_true h
  unfold stateIdx
  have h1 : (st.c + (bound : ℤ)).toNat < 2 * bound + 1 := by omega
  have h2 : st.k * (2 * bound + 1) ≤ maxK * (2 * bound + 1) := Nat.mul_le_mul_right _ hk
  have h3 : (maxK + 1) * (2 * bound + 1) = maxK * (2 * bound + 1) + (2 * bound + 1) := by ring
  omega

theorem idxState_stateIdx {maxK bound : ℕ} {st : State} (h : inBox maxK bound st = true) :
    idxState bound (stateIdx bound st) = st := by
  unfold inBox at h
  obtain ⟨_, ⟨hlo, hhi⟩, _⟩ := of_decide_eq_true h
  unfold idxState stateIdx
  have h1 : (st.c + (bound : ℤ)).toNat < 2 * bound + 1 := by omega
  have hw : 0 < 2 * bound + 1 := by omega
  have hd : (st.k * (2 * bound + 1) + (st.c + (bound : ℤ)).toNat) / (2 * bound + 1) = st.k := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt h1, Nat.add_zero]
  have hm : (st.k * (2 * bound + 1) + (st.c + (bound : ℤ)).toNat) % (2 * bound + 1) =
      (st.c + (bound : ℤ)).toNat := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  cases st with
  | mk k c =>
    simp only [State.mk.injEq]
    refine ⟨hd, ?_⟩
    rw [hm, Int.toNat_of_nonneg (by omega)]
    ring

def lookupTree (maxK bound : ℕ) (t : QTree) (st : State) : ℕ :=
  if inBox maxK bound st then t.get (stateIdx bound st) else 0

def boxDPTree (maxK bound bits treeDepth : ℕ) : ℕ → QTree
  | 0 => QTree.build treeDepth (fun id => if id = bound then 2 ^ bits else 0) 0 1
  | j + 1 =>
    let prev := boxDPTree maxK bound bits treeDepth j
    QTree.build treeDepth (fun id =>
      let st := idxState bound id
      if inBox maxK bound st then
        (lookupTree maxK bound prev (succ st false) +
         lookupTree maxK bound prev (succ st true)) / 2
      else 0) 0 1

def boxDP (maxK bound bits treeDepth depth : ℕ) (st : State) : ℕ :=
  lookupTree maxK bound (boxDPTree maxK bound bits treeDepth depth) st

theorem boxDP_zero_le {maxK bound bits treeDepth : ℕ}
    (hcap : (maxK + 1) * (2 * bound + 1) ≤ 4 ^ (treeDepth + 1)) (st : State) :
    boxDP maxK bound bits treeDepth 0 st ≤ if st = ⟨0, 0⟩ then 2 ^ bits else 0 := by
  unfold boxDP lookupTree boxDPTree
  by_cases hin : inBox maxK bound st = true
  · simp only [hin, ↓reduceIte]
    have hlt : stateIdx bound st < 4 ^ (treeDepth + 1) :=
      lt_of_lt_of_le (stateIdx_lt hin) hcap
    rw [QTree.get_build treeDepth _ 0 1 _ hlt, zero_add, one_mul]
    by_cases hst : st = ⟨0, 0⟩
    · subst hst
      simp [stateIdx]
    · have hne : stateIdx bound st ≠ bound := by
        intro heq
        have h1 := idxState_stateIdx hin
        rw [heq] at h1
        have h2 : idxState bound bound = ⟨0, 0⟩ := by
          unfold idxState
          have : bound / (2 * bound + 1) = 0 := Nat.div_eq_of_lt (by omega)
          have : bound % (2 * bound + 1) = bound := Nat.mod_eq_of_lt (by omega)
          simp [*]
        rw [h2] at h1
        exact hst h1.symm
      simp [hst, hne]
  · simp only [Bool.not_eq_true] at hin
    simp [hin]

theorem boxDP_step_le {maxK bound bits treeDepth : ℕ}
    (hcap : (maxK + 1) * (2 * bound + 1) ≤ 4 ^ (treeDepth + 1)) (j : ℕ) (st : State) :
    boxDP maxK bound bits treeDepth (j + 1) st ≤
      (boxDP maxK bound bits treeDepth j (succ st false) +
       boxDP maxK bound bits treeDepth j (succ st true)) / 2 := by
  conv_lhs => unfold boxDP lookupTree
  by_cases hin : inBox maxK bound st = true
  · simp only [hin, ↓reduceIte]
    have hlt : stateIdx bound st < 4 ^ (treeDepth + 1) :=
      lt_of_lt_of_le (stateIdx_lt hin) hcap
    conv_lhs => unfold boxDPTree
    dsimp only
    rw [QTree.get_build treeDepth _ 0 1 _ hlt, zero_add, one_mul, idxState_stateIdx hin]
    simp only [hin, ↓reduceIte]
    exact Nat.le_refl _
  · simp only [Bool.not_eq_true] at hin
    simp [hin]

/-- Soundness of the reflected `QTree` box DP for every `(maxK, bound, bits, treeDepth, depth)`
fitting in `4 ^ (treeDepth + 1)` slots. -/
theorem boxDP_sound {maxK bound bits treeDepth : ℕ}
    (hcap : (maxK + 1) * (2 * bound + 1) ≤ 4 ^ (treeDepth + 1))
    {a d b e r M depth : ℕ} {st : State} (hv : ValidPair a d b e st) (hM : M % 2 = 1) :
    boxDP maxK bound bits treeDepth depth st * 2 ^ depth ≤
      mergeCount (a + d * r) (d * M) (b + e * r) (e * M) depth * 2 ^ bits :=
  odd_congruence_bound (boxDP maxK bound bits treeDepth) bits
    (boxDP_zero_le hcap) (boxDP_step_le hcap) hv hM

/-- Reflected population credit numerator: given a weighted list of `(k, c, w)` entries (where `k < 0`
denotes escaped/uncredited overflow mass) and any table `tbl : State → ℕ`, returns
`∑_{(k,c,w), k ≥ 0} w * tbl ⟨k, c⟩`. -/
def popCredit (pop : List (ℤ × ℤ × ℕ)) (tbl : State → ℕ) : ℕ :=
  pop.foldl (fun acc e => if 0 ≤ e.1 then acc + e.2.2 * tbl ⟨e.1.toNat, e.2.1⟩ else acc) 0

def popTotal (pop : List (ℤ × ℤ × ℕ)) : ℕ :=
  pop.foldl (fun acc e => acc + e.2.2) 0

def popCreditTree (maxK bound : ℕ) (pop : List (ℤ × ℤ × ℕ)) (t : QTree) : ℕ :=
  popCredit pop (lookupTree maxK bound t)

theorem popCreditTree_eq (maxK bound bits treeDepth depth : ℕ) (pop : List (ℤ × ℤ × ℕ)) :
    popCreditTree maxK bound pop (boxDPTree maxK bound bits treeDepth depth) =
      popCredit pop (boxDP maxK bound bits treeDepth depth) := rfl

/-- The 24-state Independent H1 direct population (`independent-h1-direct-merger-states.json`,
common denominator `D = 23110532361879552`, `max_prefix = 35`). -/
def directH1Pop : List (ℤ × ℤ × ℕ) :=
  [(-1, 0, 541557897), (0, 2, 314048), (0, 5, 183800168448), (0, 9, 1256192),
   (0, 45, 5159780352), (1, -4, 1257952), (1, 2, 503405776), (1, 11, 2834352),
   (2, -5, 135731200), (2, 4, 157024), (2, 8, 2991376), (3, -64, 165917472),
   (3, -17, 72668944), (3, -14, 11609505792), (4, -199, 82958736), (4, -196, 42833854),
   (4, -10, 26921052), (4, -7, 26921052), (5, -142, 1119744), (6, -487, 2239488),
   (6, -395, 559872), (6, -370, 1259712), (6, -61, 3483070464), (7, -274, 6730263)]

/-- Exact total of the Independent H1 direct population:
`popTotal directH1Pop / 23110532361879552 = 102836080531 / 11555266180939776`. -/
theorem directH1Pop_total : popTotal directH1Pop = 2 * 102836080531 := by decide +kernel

/-- Unconditional kernel-checked finite-box DP evaluation (`maxK = 6, bound = 64, bits = 30,
depth = 16`, 903 states in a `4^5 = 1024`-slot `QTree`) certifying `> 14.02%` merger credit on the
24-state Independent H1 direct population at clock `35 + 16 = 51`. -/
theorem directH1_box16_credit :
    popCredit directH1Pop (boxDP 6 64 30 4 16) = 30975154337674821632 := by
  rw [← popCreditTree_eq]
  decide +kernel

#print axioms odd_congruence_pair
#print axioms step_branch
#print axioms dp_lower_bound
#print axioms odd_congruence_bound
#print axioms paid_of_merged_at
#print axioms row314_paid_count_bound
#print axioms boxDP_sound
#print axioms directH1Pop_total
#print axioms directH1_box16_credit

end CollatzConjecture.Row314NormalizedPairMerger
