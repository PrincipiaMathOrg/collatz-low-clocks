import Mathlib

/-!
# Downward-peel bijection `b_k <-> (b_0, word_k)`

Abstract formalization of the run51 paper lemma (part lean-c470cb0832db).
A chain of length `k` is odd positive `b_0, ..., b_k` with exponents
`g_1, ..., g_k >= 1` satisfying `b_i + 3^(i-1) = 2^(g_i) * b_(i-1)`
(the additive form of `b_i = 2^(g_i) * b_(i-1) - 3^(i-1)`).
Peeling one step recovers `g_i` as the 2-adic valuation of `b_i + 3^(i-1)`
and `b_(i-1)` as the quotient, so `b_k` determines `(b_0, g_1, ..., g_k)`;
conversely `(b_0, g_1, ..., g_k)` determines `b_k` upward.  Hence for fixed
`b_0`, uniqueness of the word is equivalent to uniqueness of `b_k`.
No finite-support, prefix-determinism, or census claim is made.
-/

namespace BkWordBijection

/-- A chain of length `k`: `b i` odd for `i <= k`, and for `i < k` the step
`b (i+1) + 3^i = 2^(g (i+1)) * b i` with `1 <= g (i+1)`. -/
def Chain (k : ℕ) (b g : ℕ → ℕ) : Prop :=
  (∀ i, i ≤ k → Odd (b i)) ∧
  ∀ i, i < k → 1 ≤ g (i + 1) ∧ b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i

theorem Chain.mono {k : ℕ} {b g : ℕ → ℕ} (h : Chain k b g) {m : ℕ} (hm : m ≤ k) :
    Chain m b g :=
  ⟨fun i hi => h.1 i (le_trans hi hm), fun i hi => h.2 i (lt_of_lt_of_le hi hm)⟩

/-- One peel step: the exponent is the 2-adic valuation of `b_i + 3^(i-1)`. -/
theorem peel_v2 {x y g : ℕ} (hy : Odd y) (h : x = 2 ^ g * y) :
    multiplicity 2 x = g := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hy0 : y ≠ 0 := by
    rcases hy with ⟨r, hr⟩; omega
  rw [h, Nat.multiplicity_mul (by positivity) hy0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd]
  · simp
  · intro hdvd
    rcases hy with ⟨r, hr⟩
    rcases hdvd with ⟨s, hs⟩
    omega

/-- One peel step: the previous term is the quotient. -/
theorem peel_div {x y g : ℕ} (h : x = 2 ^ g * y) : x / 2 ^ g = y := by
  rw [h]
  exact Nat.mul_div_cancel_left y (by positivity)

/-- Peel uniqueness: equal top terms with odd predecessors force equal
exponents and equal predecessors. -/
theorem peel_unique {x y y' g g' : ℕ} (hy : Odd y) (hy' : Odd y')
    (h : x = 2 ^ g * y) (h' : x = 2 ^ g' * y') : g = g' ∧ y = y' := by
  have hg : g = g' := by
    have h1 := peel_v2 hy h
    have h2 := peel_v2 hy' h'
    omega
  subst hg
  refine ⟨rfl, ?_⟩
  have hpos : 0 < 2 ^ g := by positivity
  have : 2 ^ g * y = 2 ^ g * y' := by rw [← h, ← h']
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- Downward: `b_k` determines every `b_i` and every exponent `g_i`. -/
theorem downward : ∀ (k : ℕ) (b g b' g' : ℕ → ℕ),
    Chain k b g → Chain k b' g' → b k = b' k →
    (∀ i, i ≤ k → b i = b' i) ∧ ∀ i, 1 ≤ i → i ≤ k → g i = g' i := by
  intro k
  induction k with
  | zero =>
      intro b g b' g' _ _ hk
      refine ⟨fun i hi => ?_, fun i hi1 hi2 => by omega⟩
      interval_cases i
      exact hk
  | succ k ih =>
      intro b g b' g' hb hb' hk
      have hstep := (hb.2 k (Nat.lt_succ_self k)).2
      have hstep' := (hb'.2 k (Nat.lt_succ_self k)).2
      have hodd := hb.1 k (Nat.le_succ k)
      have hodd' := hb'.1 k (Nat.le_succ k)
      -- peel the top step: `b (k+1) + 3^k` has both factorizations
      have hpeel := peel_unique hodd hodd'
        (x := b (k + 1) + 3 ^ k) hstep (by rw [← hk] at hstep'; exact hstep')
      obtain ⟨hg_top, hb_k⟩ := hpeel
      obtain ⟨hbs, hgs⟩ := ih b g b' g'
        (hb.mono (Nat.le_succ k)) (hb'.mono (Nat.le_succ k)) hb_k
      refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact hbs i (Nat.lt_succ_iff.mp hlt)
        · rw [heq]; exact hk
      · rcases Nat.lt_or_eq_of_le hi2 with hlt | heq
        · exact hgs i hi1 (Nat.lt_succ_iff.mp hlt)
        · rw [heq]; exact hg_top

/-- Upward: `(b_0, g_1, ..., g_k)` determines `b_k`. -/
theorem upward : ∀ (k : ℕ) (b g b' g' : ℕ → ℕ),
    Chain k b g → Chain k b' g' → b 0 = b' 0 →
    (∀ i, 1 ≤ i → i ≤ k → g i = g' i) → b k = b' k := by
  intro k
  induction k with
  | zero => intro b g b' g' _ _ h0 _; exact h0
  | succ k ih =>
      intro b g b' g' hb hb' h0 hgs
      have hb_k := ih b g b' g' (hb.mono (Nat.le_succ k)) (hb'.mono (Nat.le_succ k)) h0
        (fun i hi1 hi2 => hgs i hi1 (le_trans hi2 (Nat.le_succ k)))
      have hstep := (hb.2 k (Nat.lt_succ_self k)).2
      have hstep' := (hb'.2 k (Nat.lt_succ_self k)).2
      have hg_top : g (k + 1) = g' (k + 1) :=
        hgs (k + 1) (Nat.le_add_left 1 k) (le_refl _)
      rw [hb_k, hg_top] at hstep
      omega

/-- Corollary: for fixed `b_0` and `k`, uniqueness of `b_k` over all chains
starting at `b_0` is equivalent to uniqueness of the word. -/
theorem unique_bk_iff_unique_word (k b0 : ℕ) :
    (∀ b g b' g', Chain k b g → Chain k b' g' → b 0 = b0 → b' 0 = b0 →
      b k = b' k) ↔
    (∀ b g b' g', Chain k b g → Chain k b' g' → b 0 = b0 → b' 0 = b0 →
      ∀ i, 1 ≤ i → i ≤ k → g i = g' i) := by
  constructor
  · intro hbk b g b' g' hb hb' h0 h0'
    exact (downward k b g b' g' hb hb' (hbk b g b' g' hb hb' h0 h0')).2
  · intro hword b g b' g' hb hb' h0 h0'
    exact upward k b g b' g' hb hb' (by rw [h0, h0'])
      (hword b g b' g' hb hb' h0 h0')

end BkWordBijection
