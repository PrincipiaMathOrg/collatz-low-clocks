import Collatz.Community.Ledger.SlowShareCircularity
import Collatz.Community.Ledger.ViolationCost
import Collatz.Community.Ledger.SlowSiteRows

/-!
# The slow-site count of `SlowSiteRows` already contains both open steps

Part m-b92e1918948c. This is a CONDITIONAL theorem whose hypothesis is not proved anywhere and
is at least as strong as the conjecture; nothing here is evidence for it.

`SlowSiteRows.late_stop_rows` bounds the rows of the 64-step brief (n-a9bd8a5d1a) once the slow
sites of one half-octave are few: at height `h = 700 m` at most `2^(h - 28 m) = 2^(672 m)` of
the `y` in `[2^(h-1), 2^h)` keep every shortcut value at or above `16` for the clock.

`collatz_of_few_slow_sites`: if for every large `m` some finite set `Y` with at most
`2^(672 m)` elements contains every `y` in `[2^(700 m - 1), 2^(700 m))` whose first `c m`
shortcut values are all at least `16` (any clock `c`), then
`NoNontrivialCycle ∧ NoDivergentOrbit`.

Proof: a start that never reaches `1` keeps every value at or above `16`
(`ViolationCost.ge_sixteen`), so it lies in `Y` for every clock. Doubling preserves
non-reaching, so the number of non-reachers per dyadic block is non-decreasing in the block.
Hence every block `[2^k, 2^(k+1))` has at most `2^672 * 2^k / 2^(k/25)` non-reachers, and
`SlowShareCircularity.collatz_of_nonreach_block_share_tendsto_zero` applies. No use is made
of Hart's test or of the 64-step chain.
-/

namespace CollatzConjecture.SlowSiteCircularity

open Filter
open scoped Topology
open CollatzConjecture.AffineCriterion

private lemma rob_false_iff (n : ℕ) : reachesOneBool n = false ↔ ¬ ReachesOne n := by
  classical
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

/-- A positive start that never reaches `1` keeps every shortcut value at or above `16`. -/
theorem high_of_nonreach {y : ℕ} (hy : 0 < y) (hn : ¬ ReachesOne y) :
    ∀ t, 16 ≤ shortcutStep^[t] y :=
  ViolationCost.ge_sixteen hy fun s e => hn (by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s y
    exact ⟨i, hi.trans e⟩)

/-- Doubling does not change whether a start reaches `1`. -/
theorem reachesOne_two_mul (n : ℕ) : ReachesOne (2*n) ↔ ReachesOne n := by
  have e : collatzStep^[1] (2*n) = n := by
    rw [Function.iterate_one, collatzStep, ite_eq_left (even_two_mul n),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h := reachesOne_iff_iterate 1 (2*n)
  rw [e] at h
  exact h.symm

/-- The number of non-reachers in the dyadic block `[2^j, 2^(j+1))`. -/
noncomputable def nonreach (j : ℕ) : ℕ :=
  ((Finset.Ico (2^j) (2^(j+1))).filter (fun n => reachesOneBool n = false)).card

theorem block_mono (j : ℕ) : nonreach j ≤ nonreach (j+1) := by
  unfold nonreach
  refine Finset.card_le_card_of_injOn (fun n => 2*n) ?_ ?_
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨⟨h1, h2⟩, hr⟩ := hn
    have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
    have e2 : (2:ℕ)^(j+1+1) = 4*2^j := by ring
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [rob_false_iff] at hr ⊢
    rwa [reachesOne_two_mul]
  · intro a _ b _ hab
    dsimp at hab
    omega

theorem block_mono_le {i j : ℕ} (h : i ≤ j) : nonreach i ≤ nonreach j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (block_mono j)

/-- **Few slow sites at the heights `700 m` give both open steps (conditional).** -/
theorem collatz_of_few_slow_sites (c : ℕ → ℕ) (m₀ : ℕ)
    (h : ∀ m, m₀ ≤ m → ∃ Y : Finset ℕ, Y.card ≤ 2^(672*m) ∧
      ∀ y, y < 2^(700*m) → 2^(700*m) ≤ 2*y →
        (∀ i, i ≤ c m → 16 ≤ TaoDensity.T^[i] y) → y ∈ Y) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  have top : ∀ m, m₀ ≤ m → 1 ≤ m → nonreach (700*m-1) ≤ 2^(672*m) := by
    intro m hm h1
    obtain ⟨Y, hY, hin⟩ := h m hm
    unfold nonreach
    refine le_trans (Finset.card_le_card ?_) hY
    intro y hy
    obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hI
    have e : 700*m-1+1 = 700*m := by omega
    rw [e] at b
    have p : (2:ℕ)^(700*m) = 2*2^(700*m-1) := by
      rw [← pow_succ', e]
    have q : 0 < 2^(700*m-1) := by positivity
    have pos : 0 < y := lt_of_lt_of_le q a
    have nr := (rob_false_iff y).mp hr
    refine hin y b (by omega) fun i _ => ?_
    show 16 ≤ shortcutStep^[i] y
    exact high_of_nonreach pos nr i
  have t1 : Tendsto (fun k : ℕ => k/25) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨25*b, fun k hk => by omega⟩
  have t2 : Tendsto (fun k : ℕ => (2:ℝ)^(k/25)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp t1
  have t3 : Tendsto (fun k : ℕ => (2:ℝ)^672 / 2^(k/25)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop t2
  refine SlowShareCircularity.collatz_of_nonreach_block_share_tendsto_zero
    (fun k => (2:ℝ)^672 / 2^(k/25)) t3 (700*m₀) fun k hk => ?_
  have hm : m₀ ≤ k/700+1 := by omega
  have hle : k ≤ 700*(k/700+1)-1 := by omega
  have b1 := block_mono_le hle
  have b2 := top (k/700+1) hm (by omega)
  have b3 : (2:ℕ)^(672*(k/700+1)) * 2^(k/25) ≤ 2^672 * 2^k := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b4 : ((nonreach k : ℕ) : ℝ) * 2^(k/25) ≤ 2^672 * 2^k := by
    exact_mod_cast (Nat.mul_le_mul (b1.trans b2) (le_refl (2^(k/25)))).trans b3
  have pp : (0:ℝ) < 2^(k/25) := by positivity
  show ((nonreach k : ℕ) : ℝ) ≤ (2:ℝ)^672 / 2^(k/25) * 2^k
  rw [div_mul_eq_mul_div, le_div_iff₀ pp]
  exact b4

end CollatzConjecture.SlowSiteCircularity
