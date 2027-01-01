import Mathlib

/-!
# NEVER-set isolation criterion (abstract core)

Spec: part lean-7dbb55cb7bb5, note n-47d9a712de, Theorems 1 and 2.

* `two_pow_le`, `two_pow_le_add`, `val_sub_div`: for `q > 0` odd and `q t ≠ u`,
  `v₂(t - u/q) = v₂(q t - u)` and `2^v₂(q t - u) ≤ |q t - u| ≤ q t + |u|`.
* `isolated_iff`: in a metric space whose distinct points have distances
  `2^-k` (e.g. `ℤ_[2]`, see `dyadic_padic`), the siblings
  `S t0 d = {x | dist x t0 = 2^-(d-1)}` are eventually disjoint from `N` iff
  `t0` is isolated in `N`.
* `not_mem_iff`: for closed `N`, `t ∉ N` iff some ball `B(t, 2^-d)` misses `N`.
* `counter_*`: `N = {-1} ∪ {-1 + 2^d}` in `ℤ_[2]` is closed, every sibling of
  `-1` meets `N`, and `-1` is not isolated.

No Collatz definitions are used. This makes the remaining obligation exact;
it discharges no row-314 callback.
-/

namespace CollatzConjecture.NeverSetIsolation

open Metric

/-! ### Integer separation depth -/

theorem two_pow_le {n : ℤ} (hn : n ≠ 0) : 2 ^ padicValNat 2 n.natAbs ≤ n.natAbs :=
  Nat.padicValNat_def (p := 2) (n := n.natAbs) ▸
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (pow_multiplicity_dvd _ _)

theorem two_pow_le_add {q t u : ℤ} (hq : 0 < q) (ht : 0 ≤ t) (hne : q*t - u ≠ 0) :
    (2:ℤ) ^ padicValNat 2 (q*t - u).natAbs ≤ q*t + |u| := by
  have h1 := two_pow_le hne
  have h2 : ((q*t - u).natAbs : ℤ) ≤ q*t + |u| := by
    rw [Int.natCast_natAbs]
    have : 0 ≤ q*t := mul_nonneg hq.le ht
    rw [abs_le]; constructor <;> cases abs_cases u <;> linarith
  calc (2:ℤ) ^ padicValNat 2 (q*t - u).natAbs
      = ((2 ^ padicValNat 2 (q*t - u).natAbs : ℕ) : ℤ) := by push_cast; rfl
    _ ≤ ((q*t - u).natAbs : ℤ) := by exact_mod_cast h1
    _ ≤ q*t + |u| := h2

theorem val_sub_div {q t u : ℤ} (hq : 0 < q) (hodd : Odd q) (hne : q*t - u ≠ 0) :
    padicValRat 2 ((t:ℚ) - u/q) = padicValNat 2 (q*t - u).natAbs := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (t:ℚ) - u/q = ((q*t - u : ℤ) : ℚ) / (q:ℚ) := by
    push_cast; field_simp
  have hne' : ((q*t - u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
  rw [e, padicValRat.div hne' hq0, padicValRat.of_int, padicValRat.of_int]
  have h0 : padicValInt 2 q = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rintro ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    omega
  rw [h0]; simp [padicValInt, Nat.padicValNat_def]

/-! ### Isolation criterion in dyadic metric spaces -/

variable {X : Type*} [MetricSpace X]

/-- Distinct points have distance a power `2^-k`. -/
def Dyadic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ k : ℕ, dist x y = (2:ℝ) ^ (-(k:ℤ))

/-- The sibling at depth `d`: `v₂(x - t0) = d - 1`. -/
def S (t0 : X) (d : ℕ) : Set X := {x | dist x t0 = (2:ℝ) ^ (-((d:ℤ) - 1))}

theorem exists_small {ε : ℝ} (hε : 0 < ε) : ∃ D : ℕ, (2:ℝ) ^ (-(D:ℤ)) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  refine ⟨n, ?_⟩
  rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]

theorem isolated_iff (hX : Dyadic X) (N : Set X) {t0 : X} (ht0 : t0 ∈ N) :
    (∃ D : ℕ, ∀ d, D ≤ d → Disjoint (S t0 d) N) ↔
      ∃ ε > 0, ball t0 ε ∩ N = {t0} := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨(2:ℝ) ^ (2 - (D:ℤ)), zpow_pos (by norm_num) _, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hb, hx⟩
      by_contra hne
      obtain ⟨k, hk⟩ := hX x t0 hne
      rw [hk] at hb
      have hlt : -(k:ℤ) < 2 - D := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hb
      have hS : x ∈ S t0 (k+1) := by
        show dist x t0 = _
        rw [hk]; push_cast; ring_nf
      exact Set.disjoint_left.mp (hD (k+1) (by omega)) hS hx
    · rintro rfl
      exact ⟨by simpa using zpow_pos (by norm_num : (0:ℝ) < 2) _, ht0⟩
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨D, hD⟩ := exists_small hε
    refine ⟨D+1, fun d hd => Set.disjoint_left.mpr fun x hS hx => ?_⟩
    have hdist : dist x t0 = (2:ℝ) ^ (-((d:ℤ) - 1)) := hS
    have hlt : dist x t0 < ε := by
      rw [hdist]
      refine lt_of_le_of_lt ?_ hD
      apply zpow_le_zpow_right₀ (by norm_num)
      omega
    have hmem : x ∈ ball t0 ε ∩ N := ⟨hlt, hx⟩
    rw [hball] at hmem
    have : dist x t0 = 0 := by rw [Set.mem_singleton_iff.mp hmem, dist_self]
    rw [hdist] at this
    exact (zpow_pos (by norm_num : (0:ℝ) < 2) _).ne' this

theorem not_mem_iff {N : Set X} (hN : IsClosed N) (t : X) :
    t ∉ N ↔ ∃ d : ℕ, Disjoint (ball t ((2:ℝ) ^ (-(d:ℤ)))) N := by
  constructor
  · intro ht
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hN.isOpen_compl t ht
    obtain ⟨D, hD⟩ := exists_small hε
    exact ⟨D, Set.disjoint_left.mpr fun x hx => hsub (ball_subset_ball hD.le hx)⟩
  · rintro ⟨d, hd⟩ ht
    exact Set.disjoint_left.mp hd (mem_ball_self (zpow_pos (by norm_num) _)) ht

/-! ### The 2-adic integers -/

theorem norm_two_pow (k : ℕ) : ‖(2:ℤ_[2]) ^ k‖ = (2:ℝ) ^ (-(k:ℤ)) := by
  have := PadicInt.norm_p_pow (p := 2) k
  simpa using this

theorem dyadic_padic : Dyadic ℤ_[2] := by
  intro x y hxy
  refine ⟨(x - y).valuation, ?_⟩
  rw [dist_eq_norm, PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hxy)]
  simp

/-! ### Counterexample: a rational thread point that is not isolated -/

/-- `N = {-1} ∪ {-1 + 2^d : d}`. -/
noncomputable def cN : Set ℤ_[2] := insert (-1) (Set.range fun d : ℕ => (-1 : ℤ_[2]) + 2 ^ d)

theorem counter_closed : IsClosed cN := by
  have ht : Filter.Tendsto (fun d : ℕ => (-1 : ℤ_[2]) + 2 ^ d) Filter.atTop
      (nhds (-1)) := by
    have h0 : Filter.Tendsto (fun d : ℕ => (2 : ℤ_[2]) ^ d) Filter.atTop (nhds 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      have := norm_two_pow 1
      rw [pow_one] at this
      rw [this]; norm_num
    simpa using (tendsto_const_nhds (x := (-1 : ℤ_[2]))).add h0
  exact ht.isCompact_insert_range.isClosed

theorem counter_sibling (d : ℕ) (hd : 1 ≤ d) : ((-1 : ℤ_[2]) + 2 ^ (d-1)) ∈ S (-1) d ∩ cN := by
  refine ⟨?_, Set.mem_insert_of_mem _ ⟨d-1, rfl⟩⟩
  show dist _ _ = _
  rw [dist_eq_norm, add_sub_cancel_left, norm_two_pow]
  congr 1; omega

theorem counter_not_isolated : ¬ ∃ ε > 0, ball (-1 : ℤ_[2]) ε ∩ cN = {-1} := by
  rw [← isolated_iff dyadic_padic cN (Set.mem_insert _ _)]
  rintro ⟨D, hD⟩
  have h := counter_sibling (D+1) (by omega)
  exact Set.disjoint_left.mp (hD (D+1) (by omega)) h.1 h.2

end CollatzConjecture.NeverSetIsolation
