import Mathlib
import Collatz.Community.Ledger.ParityVectorBijection
import Collatz.Community.Ledger.TwoLevelUpTo2000

/-!
# Two-level cycles of `shortcutStep`

`no_two_level_shortcut_cycle`: let `n` have period `S` under `shortcutStep`, with pairwise
distinct points `T^a n` for `a < S`. Let `t` enumerate its odd times, strictly increasing,
with `t (i + K) = t i + S`. Suppose every odd time is on time or one step early against the
evenly spaced template: `t i ≤ ⌊i S / K⌋ ≤ t i + 1`. Then `10^10 ≤ K ≤ 10^2000` is
impossible.

The range of `K` is the only numeric hypothesis. It replaces the hypotheses `hnum`/`hT` of
`TwoLevelNoCycleLam` via `TwoLevelUpTo2000` (n-f0e5cc12b1). The odd-step data are
`x i = T^(t i) n`, `e i = t (i+1) - t i` and `h i = ⌊i S/K⌋ - t i`; `step_mul` gives
`2^(e i) x (i+1) = 3 x i + 1`.
-/

namespace CollatzConjecture.TwoLevelShortcut

theorem T_odd {m : ℕ} (h : m % 2 = 1) : shortcutStep m = (3 * m + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

theorem T_even {m : ℕ} (h : m % 2 = 0) : shortcutStep m = m / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

/-- From an odd point, `j` steps with only even points after the first give
`2^j T^j x = 3 x + 1`. -/
theorem step_mul {x : ℕ} (hx : x % 2 = 1) (j : ℕ) (hj : 1 ≤ j)
    (hev : ∀ m, 1 ≤ m → m < j → (shortcutStep^[m] x) % 2 = 0) :
    2 ^ j * shortcutStep^[j] x = 3 * x + 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      show 2 ^ 1 * shortcutStep^[1] x = 3 * x + 1
      rw [Function.iterate_one, pow_one, T_odd hx]; omega
    · have h1 := ih h0 (fun m hm1 hm2 => hev m hm1 (by omega))
      have he := hev j h0 (by omega)
      rw [Function.iterate_succ_apply', T_even he, pow_succ]
      have : 2 * (shortcutStep^[j] x / 2) = shortcutStep^[j] x := by omega
      calc 2 ^ j * 2 * (shortcutStep^[j] x / 2) = 2 ^ j * (2 * (shortcutStep^[j] x / 2)) := by ring
        _ = 3 * x + 1 := by rw [this, h1]

theorem iter_add_period {n S : ℕ} (hcyc : shortcutStep^[S] n = n) (a q : ℕ) :
    shortcutStep^[a + q * S] n = shortcutStep^[a] n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + (q + 1) * S = (a + q * S) + S by ring, Function.iterate_add_apply, hcyc, ih]

/-- **No two-level `shortcutStep` cycle with `10^10 ≤ K ≤ 10^2000` odd steps.** -/
theorem no_two_level_shortcut_cycle {n S K : ℕ} (t : ℕ → ℕ)
    (hcyc : shortcutStep^[S] n = n)
    (hdist : ∀ a b, a < S → b < S → shortcutStep^[a] n = shortcutStep^[b] n → a = b)
    (hodd : ∀ m, (shortcutStep^[m] n) % 2 = 1 ↔ ∃ i, t i = m)
    (hmono : StrictMono t) (hper : ∀ i, t (i + K) = t i + S)
    (htemp : ∀ i, t i ≤ i * S / K ∧ i * S / K ≤ t i + 1)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 2000) : False := by
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK1
  set x : ℕ → ℕ := fun i => shortcutStep^[t i] n with hxd
  set e : ℕ → ℕ := fun i => t (i + 1) - t i with hed
  set h : ℕ → ℕ := fun i => i * S / K - t i with hhd
  have hxo : ∀ i, x i % 2 = 1 := fun i => (hodd (t i)).2 ⟨i, rfl⟩
  have hx : ∀ i, x (i + K) = x i := fun i => by
    simp only [hxd]
    rw [hper i, show t i + S = t i + 1 * S by ring, iter_add_period hcyc]
  have hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1 := fun i => by
    simp only [hed, hxd]
    have hlt := hmono (show i < i + 1 by omega)
    have key := step_mul (hxo i) (t (i + 1) - t i) (by omega) (fun m hm1 hm2 => by
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[m] (shortcutStep^[t i] n)) with h0 | h1
      · exact h0
      · exfalso
        rw [← Function.iterate_add_apply] at h1
        obtain ⟨j, hj⟩ := (hodd _).1 h1
        have a1 : t i < t j := by omega
        have a2 : t j < t (i + 1) := by omega
        have b1 := hmono.lt_iff_lt.1 a1
        have b2 := hmono.lt_iff_lt.1 a2
        omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at key
    exact key
  have hh : ∀ i, h i ≤ 1 := fun i => by simp only [hhd]; have := htemp i; omega
  have hhp : ∀ i, h (i + K) = h i := fun i => by
    simp only [hhd]
    rw [hper i, show (i + K) * S = i * S + S * K by ring, Nat.add_mul_div_right _ _ hK]
    omega
  have he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i := fun i => by
    simp only [hed, hhd]
    have a := htemp i
    have b := htemp (i + 1)
    have c := hmono (show i < i + 1 by omega)
    have d : i * S / K ≤ (i + 1) * S / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
    omega
  have hinj : ∀ i j, x i = x j → i % K = j % K := by
    intro i j hij
    simp only [hxd] at hij
    have ti : ∀ r, t r = t (r % K) + (r / K) * S := by
      intro r
      conv_lhs => rw [← Nat.mod_add_div r K]
      generalize r / K = q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show r % K + K * (q + 1) = (r % K + K * q) + K by ring, hper, ih]; ring
    rw [ti i, ti j, iter_add_period hcyc, iter_add_period hcyc] at hij
    have t0 := htemp 0
    simp only [zero_mul, Nat.zero_div] at t0
    have tz : t 0 = 0 := by omega
    have bnd : ∀ r, r < K → t r < S := fun r hr => by
      have h1 := hmono hr
      have h2 := hper 0
      rw [zero_add, tz] at h2
      have h3 := hmono.monotone (show r ≤ K by omega)
      omega
    have hi := bnd _ (Nat.mod_lt i hK)
    have hj := bnd _ (Nat.mod_lt j hK)
    have := hdist _ _ hi hj hij
    exact hmono.injective this
  exact TwoLevelUpTo2000.no_two_level_cycle hx hxo hinj hstep hh hhp he hK1 hK2

end CollatzConjecture.TwoLevelShortcut
