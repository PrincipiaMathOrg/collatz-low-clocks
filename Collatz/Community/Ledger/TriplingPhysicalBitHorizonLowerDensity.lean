import Collatz.Community.Ledger.TriplingPhysicalBitHorizonSandwich
import Mathlib

namespace CollatzConjecture.TriplingPhysicalBitHorizonLowerDensity
open Function Filter Topology
open CollatzConjecture.TriplingPhysicalBitHorizonSandwich

/-! The limit `mu` of the finite-union densities on the physical progression
`B = 10 + 144 * (r + q * n)`, and the exact finite-level comparison of the physical counts
with those densities. `lowDensity a r q M` is the density in `n` of the union of the paying word
classes of length at most `M` (overlaps counted once: it is the count of one period of the union).
It is monotone in `M`, lies in `[0, 1]` and converges to `mu a r q`, its supremum. For every `M`
and `N` the strict and weak physical counts below `N` are at least
`N * lowDensity M - 196610 * 3 ^ M`, so their lower density is at least `mu`; the weak count is at
most `N * lowDensity M + 196610 * 3 ^ M` plus the count of the tail candidates `High` at level `M`.
No rate and no upper density bound is proved here: both need a bound on the tail count. -/

section Generic

/-- A predicate with period `T` has exactly `k` times its one-period count below `k * T`. -/
theorem count_period (p : ℕ → Prop) [DecidablePred p] (T : ℕ) (hp : ∀ n, p (n + T) ↔ p n)
    (k : ℕ) : Nat.count p (k * T) = k * Nat.count p T := by
  have shift : ∀ k j, p (k * T + j) ↔ p j := by
    intro k
    induction k with
    | zero => intro j; rw [Nat.zero_mul, Nat.zero_add]
    | succ k ih =>
      intro j
      rw [show (k + 1) * T + j = (k * T + j) + T by ring, hp]
      exact ih j
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Nat.count (fun j => p (k * T + j)) T = Nat.count p T :=
      le_antisymm (Nat.count_mono_left fun j _ h => (shift k j).mp h)
        (Nat.count_mono_left fun j _ h => (shift k j).mpr h)
    calc Nat.count p ((k + 1) * T) = Nat.count p (k * T + T) := by rw [Nat.add_one_mul]
      _ = Nat.count p (k * T) + Nat.count (fun j => p (k * T + j)) T := Nat.count_add _ _ _
      _ = k * Nat.count p T + Nat.count p T := by rw [ih, e]
      _ = (k + 1) * Nat.count p T := by ring

theorem count_le_of_imp (p Q : ℕ → Prop) [DecidablePred p] [DecidablePred Q] (n0 : ℕ)
    (h : ∀ n, n0 ≤ n → p n → Q n) (N : ℕ) : Nat.count p N ≤ n0 + Nat.count Q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.lt_or_ge N n0 with hN | hN
    · have := Nat.count_le (p := p) (n := N + 1)
      omega
    · have key : (if p N then (1 : ℕ) else 0) ≤ (if Q N then 1 else 0) := by
        by_cases hp : p N
        · simp [hp, h N hN hp]
        · simp [hp]
      rw [Nat.count_succ, Nat.count_succ]
      omega

theorem count_le_of_imp_or (Q p h : ℕ → Prop) [DecidablePred Q] [DecidablePred p]
    [DecidablePred h] (n0 : ℕ) (hQ : ∀ n, n0 ≤ n → Q n → p n ∨ h n) (N : ℕ) :
    Nat.count Q N ≤ n0 + Nat.count p N + Nat.count h N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.lt_or_ge N n0 with hN | hN
    · have := Nat.count_le (p := Q) (n := N + 1)
      omega
    · have key : (if Q N then (1 : ℕ) else 0) ≤
          (if p N then 1 else 0) + (if h N then 1 else 0) := by
        by_cases hq : Q N
        · rcases hQ N hN hq with hp | hh
          · simp [hq, hp]
          · simp [hq, hh]
        · simp [hq]
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ]
      omega

private theorem window_real {n k c x t : ℝ} (ht : 0 < t) (hc0 : 0 ≤ c) (hct : c ≤ t)
    (h1 : k * c ≤ x) (h2 : x ≤ (k + 1) * c) (h3 : k * t ≤ n) (h4 : n ≤ (k + 1) * t) :
    n * (c / t) - t ≤ x ∧ x ≤ n * (c / t) + t := by
  have e1 : n * (c / t) = n * c / t := by ring
  rw [e1]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ ht]
    have a1 : n * c ≤ (k + 1) * t * c := mul_le_mul_of_nonneg_right h4 hc0
    have a2 : (k * c + c) * t ≤ (x + t) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht.le
    nlinarith [a1, a2]
  · rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    have b1 : (x - t) * t ≤ (k * c) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    have b2 : k * t * c ≤ n * c := mul_le_mul_of_nonneg_right h3 hc0
    nlinarith [b1, b2]

/-- A predicate with period `T` has count within `T` of `N` times its one-period density. -/
theorem count_window (p : ℕ → Prop) [DecidablePred p] (T : ℕ) (hT : 0 < T)
    (hp : ∀ n, p (n + T) ↔ p n) (N : ℕ) :
    (N : ℝ) * ((Nat.count p T : ℝ) / (T : ℝ)) - (T : ℝ) ≤ (Nat.count p N : ℝ) ∧
    (Nat.count p N : ℝ) ≤ (N : ℝ) * ((Nat.count p T : ℝ) / (T : ℝ)) + (T : ℝ) := by
  have hcT : Nat.count p T ≤ T := Nat.count_le _
  have hk1 : N / T * T ≤ N := Nat.div_mul_le_self N T
  have hk2 : N ≤ (N / T + 1) * T := by
    have h1 := Nat.div_add_mod N T
    have h2 := Nat.mod_lt N hT
    have h3 : (N / T + 1) * T = T * (N / T) + T := by ring
    omega
  have low : N / T * Nat.count p T ≤ Nat.count p N := by
    have := Nat.count_monotone p hk1
    rwa [count_period p T hp] at this
  have high : Nat.count p N ≤ (N / T + 1) * Nat.count p T := by
    have := Nat.count_monotone p hk2
    rwa [count_period p T hp] at this
  refine window_real (k := ((N / T : ℕ) : ℝ)) (by exact_mod_cast hT) (Nat.cast_nonneg _)
    (by exact_mod_cast hcT) (by exact_mod_cast low) (by exact_mod_cast high)
    (by exact_mod_cast hk1) (by exact_mod_cast hk2)

end Generic

open Classical

/-- The one-period density of level `M` of a family of predicates with periods `3 ^ M`. -/
noncomputable def dens (S : ℕ → ℕ → Prop) (M : ℕ) : ℝ :=
  (Nat.count (S M) (3 ^ M) : ℝ) / ((3 ^ M : ℕ) : ℝ)

theorem dens_nonneg (S : ℕ → ℕ → Prop) (M : ℕ) : 0 ≤ dens S M := by
  unfold dens; positivity

theorem dens_le_one (S : ℕ → ℕ → Prop) (M : ℕ) : dens S M ≤ 1 := by
  unfold dens
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.count_le _

theorem dens_mono (S : ℕ → ℕ → Prop) (hper : ∀ M n, S M (n + 3 ^ M) ↔ S M n)
    (hmono : ∀ M n, S M n → S (M + 1) n) (M : ℕ) : dens S M ≤ dens S (M + 1) := by
  have h1 : 3 * Nat.count (S M) (3 ^ M) ≤ Nat.count (S (M + 1)) (3 ^ (M + 1)) := by
    rw [← count_period (S M) (3 ^ M) (hper M) 3, show 3 * 3 ^ M = 3 ^ (M + 1) by ring]
    exact Nat.count_mono_left fun n _ h => hmono M n h
  have h1R : (3 : ℝ) * (Nat.count (S M) (3 ^ M) : ℝ) ≤
      (Nat.count (S (M + 1)) (3 ^ (M + 1)) : ℝ) := by exact_mod_cast h1
  have hp : (0 : ℝ) < 3 ^ M := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1R hp.le
  unfold dens
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [pow_succ]
  nlinarith [h2]

theorem dens_bdd (S : ℕ → ℕ → Prop) : BddAbove (Set.range (dens S)) :=
  ⟨1, by rintro _ ⟨M, rfl⟩; exact dens_le_one S M⟩

theorem dens_tendsto (S : ℕ → ℕ → Prop) (hper : ∀ M n, S M (n + 3 ^ M) ↔ S M n)
    (hmono : ∀ M n, S M n → S (M + 1) n) :
    Tendsto (dens S) atTop (𝓝 (⨆ M, dens S M)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (dens_mono S hper hmono)) (dens_bdd S)

/-- Level `M` of the finite union on the physical progression. -/
def lowAt (a r q M n : ℕ) : Prop := Low a 196609 M (10 + 144 * (r + q * n))

/-- The tail candidates at level `M` on the physical progression. -/
def highAt (a r q M n : ℕ) : Prop := High a M (10 + 144 * (r + q * n))

/-- The physical event with the strict wallet on the progression. -/
def strictAt (a r q n : ℕ) : Prop := PaidStrict a 196609 (10 + 144 * (r + q * n))

/-- The physical event with the weak wallet on the progression. -/
def weakAt (a r q n : ℕ) : Prop := Paid a 196609 (10 + 144 * (r + q * n))

/-- Density in `n` of the finite union of paying word classes of length at most `M`. -/
noncomputable def lowDensity (a r q M : ℕ) : ℝ := dens (lowAt a r q) M

/-- The limiting density. -/
noncomputable def mu (a r q : ℕ) : ℝ := ⨆ M, lowDensity a r q M

theorem lowAt_period {a : ℕ} (r q : ℕ) (ap : 0 < a) (M n : ℕ) :
    lowAt a r q M (n + 3 ^ M) ↔ lowAt a r q M n := physical_period r q n ap

theorem lowAt_mono (a r q M n : ℕ) : lowAt a r q M n → lowAt a r q (M + 1) n :=
  low_mono (Nat.le_succ M)

theorem lowDensity_mono {a : ℕ} (r q : ℕ) (ap : 0 < a) : Monotone (lowDensity a r q) :=
  monotone_nat_of_le_succ (dens_mono _ (lowAt_period r q ap) (lowAt_mono a r q))

/-- `mu` is the limit of the monotone sequence of finite-union densities. -/
theorem mu_tendsto {a : ℕ} (r q : ℕ) (ap : 0 < a) :
    Tendsto (lowDensity a r q) atTop (𝓝 (mu a r q)) :=
  dens_tendsto _ (lowAt_period r q ap) (lowAt_mono a r q)

theorem lowDensity_le_mu (a r q M : ℕ) : lowDensity a r q M ≤ mu a r q :=
  le_ciSup (dens_bdd (lowAt a r q)) M

theorem mu_nonneg (a r q : ℕ) : 0 ≤ mu a r q :=
  le_trans (dens_nonneg _ 0) (lowDensity_le_mu a r q 0)

theorem mu_le_one (a r q : ℕ) : mu a r q ≤ 1 :=
  ciSup_le fun M => dens_le_one _ M

private theorem large_of_le {r q n M : ℕ} (hq : 1 ≤ q) (hn : 196609 * 3 ^ M ≤ n) :
    196609 * 3 ^ M < 10 + 144 * (r + q * n) := by
  have : n ≤ q * n := Nat.le_mul_of_pos_left n hq
  omega

/-- Finite-level lower bound for the strict physical count, for every `M` and `N`. -/
theorem strict_count_lower {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) (M N : ℕ) :
    (N : ℝ) * lowDensity a r q M - 196610 * (3 : ℝ) ^ M ≤ (Nat.count (strictAt a r q) N : ℝ) := by
  have ap : 0 < a := by omega
  have w := (count_window (lowAt a r q M) (3 ^ M) (by positivity) (lowAt_period r q ap M) N).1
  have s := count_le_of_imp (lowAt a r q M) (strictAt a r q) (196609 * 3 ^ M)
    (fun n hn hl => low_paidStrict ap (by decide) (large_of_le hq hn) hl) N
  have sR : (Nat.count (lowAt a r q M) N : ℝ) ≤
      ((196609 * 3 ^ M : ℕ) : ℝ) + (Nat.count (strictAt a r q) N : ℝ) := by exact_mod_cast s
  unfold lowDensity dens
  push_cast at w sR ⊢
  linarith

/-- The same lower bound for the weak physical count. -/
theorem weak_count_lower {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) (M N : ℕ) :
    (N : ℝ) * lowDensity a r q M - 196610 * (3 : ℝ) ^ M ≤ (Nat.count (weakAt a r q) N : ℝ) := by
  have h : Nat.count (strictAt a r q) N ≤ Nat.count (weakAt a r q) N :=
    Nat.count_mono_left fun n _ hs => paidStrict_paid hs
  have hR : (Nat.count (strictAt a r q) N : ℝ) ≤ (Nat.count (weakAt a r q) N : ℝ) := by
    exact_mod_cast h
  exact le_trans (strict_count_lower (r := r) ha hq M N) hR

/-- Finite-level upper bound for the weak physical count, up to the tail candidates. -/
theorem weak_count_upper {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) (M N : ℕ) :
    (Nat.count (weakAt a r q) N : ℝ) ≤
      (N : ℝ) * lowDensity a r q M + 196610 * (3 : ℝ) ^ M + (Nat.count (highAt a r q M) N : ℝ) := by
  have ap : 0 < a := by omega
  have w := (count_window (lowAt a r q M) (3 ^ M) (by positivity) (lowAt_period r q ap M) N).2
  have s := count_le_of_imp_or (weakAt a r q) (lowAt a r q M) (highAt a r q M) (196609 * 3 ^ M)
    (fun n hn hw => paid_low_or_high (by omega) (le_refl _) (large_of_le hq hn) hw) N
  have sR : (Nat.count (weakAt a r q) N : ℝ) ≤ ((196609 * 3 ^ M : ℕ) : ℝ) +
      (Nat.count (lowAt a r q M) N : ℝ) + (Nat.count (highAt a r q M) N : ℝ) := by
    exact_mod_cast s
  unfold lowDensity dens
  push_cast at w sR ⊢
  linarith

/-- The lower density of the strict physical successes is at least `mu`. -/
theorem strict_lower_density {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (mu a r q - ε) * (N : ℝ) ≤ (Nat.count (strictAt a r q) N : ℝ) := by
  have hlt : mu a r q - ε / 2 < ⨆ M, lowDensity a r q M := by
    show mu a r q - ε / 2 < mu a r q
    linarith
  obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup hlt
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((196610 * (3 : ℝ) ^ M) / (ε / 2))
  refine ⟨N0, fun N hN => ?_⟩
  have hNR : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 196610 * (3 : ℝ) ^ M ≤ (N : ℝ) * (ε / 2) :=
    (div_le_iff₀ (half_pos hε)).mp (le_trans hN0 hNR)
  have h2 : (N : ℝ) * (mu a r q - ε / 2) ≤ (N : ℝ) * lowDensity a r q M :=
    mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg N)
  have h3 := strict_count_lower (r := r) ha hq M N
  nlinarith [h1, h2, h3]

#print axioms count_window
#print axioms mu_tendsto
#print axioms mu_nonneg
#print axioms mu_le_one
#print axioms strict_count_lower
#print axioms weak_count_upper
#print axioms strict_lower_density
end CollatzConjecture.TriplingPhysicalBitHorizonLowerDensity
