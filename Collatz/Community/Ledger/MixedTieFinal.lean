import Mathlib
import Collatz.Community.Ledger.MixedTieBackwardChain
import Collatz.Community.Ledger.MixedTieAssemblyNoExclusions

/-!
# Mixed-tie branch end to end: bound 92, summability, and bounded-gaps dichotomy

Composes the landed mixed-tie links into the end-to-end theorems needed by the
unbounded-gap branch of `noDivergentOrbit`:

1. `capped_tail_le_92`: composes `MixedTieBackwardChain.backward_chain` with
   `MixedTieAssembly.high_interval_le_92_of_letters` (discharging `Letters`, the
   mixed-tie cap, `h7`, and `h11`).
2. `summable_of_cost_bounded`, `vF_le_of_cost_le`, and
   `capped_tail_le_92_of_partial_cap`: discharges `Summable (vw n i₀)` honestly
   from the partial-sum cost cap `HLPhaseBudget.cost n (i₀ + k) M ≤ 7` at any
   single mixed tie on the tail.
3. `bounded_gaps_of_capped_tail`, `gap_dichotomy_of_capped_tail`, and
   `gap_dichotomy_of_partial_cap`: proves the dichotomy of `n-1c99f3c9e2` directly
   from the bound 92 without extra hypotheses — under `hmix` and any eventual
   bound `vF ≤ B`, the launched visitor `X 0` and every orbit in the component
   have uniformly bounded odd gaps (matching the output shape of
   `HalfRise.common_gaps`).
-/

namespace CollatzConjecture.MixedTieFinal

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieBackwardChain
  CollatzConjecture.MixedTieAssembly

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-! ## 1. Bound 92 on every capped tail with Letters, cap, h7, h11 discharged -/

/-- **End-to-end bound 92 on a capped mixed-tie tail.**
Composes `MixedTieBackwardChain.backward_chain` with
`MixedTieAssembly.high_interval_le_92_of_letters`, discharging `Letters`, the
letter-indexed cap, `h7`, and `h11`. -/
theorem capped_tail_le_92 (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀ + k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k + 1) ≤ 7) :
    ∃ X : Seq, (∀ k, At a b n (i₀ + k) (X k) 0) ∧
      ∀ s₀ e₀, (∀ k, s₀ ≤ k → k < e₀ → 6 ≤ height d i₀ (X 0) 0 k) →
        ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 := by
  obtain ⟨X, ks, hXu, hL, hcap⟩ := backward_chain r hs hmix
  exact ⟨X, hXu, fun s₀ e₀ hh =>
    high_interval_le_92_of_letters r hXu hs hL hcap hh⟩

/-! ## 2. Honest `Summable (vw n i₀)` from partial-sum `cost` bounds -/

/-- If the partial-sum phase costs `cost n (i₀ + k) M` are uniformly bounded at
even a single index `k`, then the reciprocal minimum-price series `vw n i₀` is
`Summable`. -/
theorem summable_of_cost_bounded (r : Row a b n d) {i₀ k : ℕ} {C : ℝ}
    (hb : ∀ M, cost n (i₀ + k) M ≤ C) :
    Summable (vw n i₀) := by
  have hpos : 0 < K (n (i₀ + k)) := (r.point (i₀ + k)).score r.escape
  have hle : ∀ M, ∑ j ∈ range M, vw n i₀ (j + k) ≤ 3 * C / K (n (i₀ + k)) := by
    intro M
    rw [le_div_iff₀ hpos]
    have hsum : ∑ j ∈ range M, vw n i₀ (j + k) =
        3 * ∑ j ∈ range M, 1 / (3 * K (n (i₀ + k + j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU : 0 < K (n (i₀ + (j + k))) := (r.point _).score r.escape
      rw [show i₀ + k + j = i₀ + (j + k) by omega]
      unfold vw vU
      field_simp
    have hmul : (∑ j ∈ range M, vw n i₀ (j + k)) * K (n (i₀ + k)) =
        3 * cost n (i₀ + k) M := by
      rw [hsum]
      unfold cost
      ring
    linarith [hb M]
  have hsh : Summable (fun j => vw n i₀ (j + k)) :=
    summable_of_sum_range_le (fun j => (vw_pos r i₀ (j + k)).le) hle
  exact (summable_nat_add_iff k).mp hsh

/-- Under `Summable (vw n i₀)`, a uniform upper bound on the partial sums
`cost n (i₀ + k) M ≤ C` transfers directly to the infinite-series cost
`vF n i₀ k ≤ C`. -/
theorem vF_le_of_cost_le (r : Row a b n d) {i₀ k : ℕ} {C : ℝ}
    (hs : Summable (vw n i₀)) (hb : ∀ M, cost n (i₀ + k) M ≤ C) :
    vF n i₀ k ≤ C := by
  have hpos : 0 < vU n i₀ k := vU_pos r i₀ k
  have hsh : Summable (fun j => vw n i₀ (j + k) / 3) :=
    ((summable_nat_add_iff k).mpr hs).div_const 3
  have hnn : ∀ j, 0 ≤ vw n i₀ (j + k) / 3 := fun j =>
    div_nonneg (vw_pos r i₀ (j + k)).le (by norm_num)
  have ht : Filter.Tendsto (fun M => ∑ j ∈ range M, vw n i₀ (j + k) / 3)
      Filter.atTop (nhds (vW n i₀ k)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnn (vW n i₀ k)).mp hsh.hasSum
  have hbound : ∀ M, ∑ j ∈ range M, vw n i₀ (j + k) / 3 ≤ C / vU n i₀ k := by
    intro M
    rw [le_div_iff₀ hpos]
    have heq : (∑ j ∈ range M, vw n i₀ (j + k) / 3) * vU n i₀ k =
        cost n (i₀ + k) M := by
      unfold cost vU
      rw [mul_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU : 0 < K (n (i₀ + (j + k))) := (r.point _).score r.escape
      rw [show i₀ + k + j = i₀ + (j + k) by omega]
      unfold vw vU
      field_simp
    linarith [hb M]
  have hW : vW n i₀ k ≤ C / vU n i₀ k :=
    le_of_tendsto ht (Filter.Eventually.of_forall hbound)
  unfold vF
  exact (le_div_iff₀' hpos).mp hW

/-- **Bound 92 without assuming `Summable (vw n i₀)`**: if the tail contains at
least one mixed tie and the partial-sum costs `cost n (i₀ + k) M` and
`cost n (i₀ + k + 1) M` are bounded by `7` at every mixed tie, then
`Summable (vw n i₀)` holds and the bound 92 follows. -/
theorem capped_tail_le_92_of_partial_cap (r : Row a b n d) {i₀ : ℕ}
    (hex : ∃ k, Mixed a b n (i₀ + k))
    (hcost : ∀ k, Mixed a b n (i₀ + k) →
      (∀ M, cost n (i₀ + k) M ≤ 7) ∧ (∀ M, cost n (i₀ + k + 1) M ≤ 7)) :
    Summable (vw n i₀) ∧
      ∃ X : Seq, (∀ k, At a b n (i₀ + k) (X k) 0) ∧
        ∀ s₀ e₀, (∀ k, s₀ ≤ k → k < e₀ → 6 ≤ height d i₀ (X 0) 0 k) →
          ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 := by
  obtain ⟨k₀, hk₀⟩ := hex
  have hs : Summable (vw n i₀) := summable_of_cost_bounded r (hcost k₀ hk₀).1
  have hmix : ∀ k, Mixed a b n (i₀ + k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k + 1) ≤ 7 := by
    intro k hk
    refine ⟨vF_le_of_cost_le r hs (hcost k hk).1, ?_⟩
    have h1 : ∀ M, cost n (i₀ + (k + 1)) M ≤ 7 := by
      intro M
      rw [show i₀ + (k + 1) = i₀ + k + 1 by omega]
      exact (hcost k hk).2 M
    exact vF_le_of_cost_le r hs h1
  exact ⟨hs, capped_tail_le_92 r hs hmix⟩

/-! ## 3. Gap dichotomy on a capped mixed-tie tail -/

private theorem phase_add (a x : ℕ) (p : ℤ) (o : Odd x) (v : ShortcutOddOffset a x p)
    (k : ℕ) : Odd (syracuse^[k] x) ∧ ShortcutOddOffset a (syracuse^[k] x) (p + k) := by
  induction k with
  | zero => simpa using And.intro o v
  | succ k ih =>
    have ne := (shortcutOddOffset_iff_of_iterate (syracuseExponent (syracuse^[k] x))).2 ih.2
    obtain ⟨u, t⟩ := shortcut_syracuse_return ih.1
    rw [u, t, Nat.cast_one] at ne
    rw [iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    exact ⟨syracuse_odd _, ne⟩

private theorem height_step_le (r : Row a b n d) {i₀ z : ℕ}
    (hz : At a b n i₀ z 0) (k : ℕ) :
    height d i₀ z 0 (k + 1) ≤ height d i₀ z 0 k + (d (i₀ + k) - 1) := by
  have hgap := height_gap r hz k
  have he : 1 ≤ syracuseExponent (syracuse^[k] z) :=
    syracuseExponent_pos_of_odd (visitor_at r hz k).1.odd
  have hd : 1 ≤ d (i₀ + k) := r.pos (i₀ + k)
  omega

private theorem height_telescope (r : Row a b n d) {i₀ z : ℕ}
    (hz : At a b n i₀ z 0) {s₀ e₀ : ℕ} (hle : s₀ ≤ e₀) :
    (height d i₀ z 0 e₀ : ℝ) ≤
      (height d i₀ z 0 s₀ : ℝ) + ∑ k ∈ Ico s₀ e₀, vx d i₀ k := by
  induction e₀ with
  | zero =>
    have hs0 : s₀ = 0 := by omega
    subst hs0
    simp
  | succ e₀ ih =>
    by_cases heq : s₀ = e₀ + 1
    · subst heq
      simp
    · have hle' : s₀ ≤ e₀ := by omega
      rw [Finset.sum_Ico_succ_top hle']
      have hstep : (height d i₀ z 0 (e₀ + 1) : ℝ) ≤
          (height d i₀ z 0 e₀ : ℝ) + vx d i₀ e₀ := by
        have hnat := height_step_le r hz e₀
        have hcast : (height d i₀ z 0 (e₀ + 1) : ℝ) ≤
            (height d i₀ z 0 e₀ : ℝ) + ((d (i₀ + e₀) - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub (r.pos (i₀ + e₀)), Nat.cast_one] at hcast
        simpa [vx] using hcast
      linarith [ih hle']

private theorem high_entry_exists (r : Row a b n d) {i₀ z : ℕ}
    (hz : At a b n i₀ z 0) (K₀ m : ℕ)
    (hge : 6 ≤ height d i₀ z 0 (K₀ + m)) :
    ∃ s₀, K₀ ≤ s₀ ∧ s₀ ≤ K₀ + m ∧
      height d i₀ z 0 s₀ ≤ max (height d i₀ z 0 K₀) 7 ∧
      ∀ j, s₀ ≤ j → j < K₀ + m → 6 ≤ height d i₀ z 0 j := by
  induction m with
  | zero =>
    exact ⟨K₀, le_rfl, le_rfl, le_max_left _ _, fun j h1 h2 => by omega⟩
  | succ m ih =>
    by_cases hprev : 6 ≤ height d i₀ z 0 (K₀ + m)
    · obtain ⟨s₀, h1, h2, h3, h4⟩ := ih hprev
      refine ⟨s₀, h1, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j < K₀ + m
      · exact h4 j hj1 hjm
      · have hjeq : j = K₀ + m := by omega
        subst hjeq
        exact hprev
    · refine ⟨K₀ + (m + 1), by omega, le_rfl, ?_, fun j h1 h2 => by omega⟩
      have hstep := height_step_le r hz (K₀ + m)
      have hd3 : d (i₀ + (K₀ + m)) ≤ 3 := r.three _
      have hle7 : height d i₀ z 0 (K₀ + (m + 1)) ≤ 7 := by
        rw [show K₀ + (m + 1) = K₀ + m + 1 by omega]
        omega
      exact le_trans hle7 (le_max_right _ _)

/-- **Bounded actual gaps under `hmix` and any eventual global cost bound `vF ≤ B`.**
Produces the unit visitor `z = X 0` with uniformly bounded odd gaps `≤ N`, and
transfers the same bound `N` to the tail of every odd orbit in the component
(matching the output shape of `HalfRise.common_gaps`). -/
theorem bounded_gaps_of_capped_tail (r : Row a b n d) {i₀ : ℕ}
    (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀ + k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k + 1) ≤ 7)
    {B : ℝ} (hB : ∃ K₀, ∀ k, K₀ ≤ k → vF n i₀ k ≤ B) :
    ∃ z : ℕ, At a b n i₀ z 0 ∧
      ∃ N : ℕ, (∀ k : ℕ, syracuseExponent (syracuse^[k] z) ≤ N) ∧
        ∀ (p : ℤ) (y : ℕ), Odd y → ShortcutOddOffset a y p →
          ∃ J : ℕ, ∀ k : ℕ, J ≤ k → syracuseExponent (syracuse^[k] y) ≤ N := by
  obtain ⟨X, hXu, h92⟩ := capped_tail_le_92 r hs hmix
  let z : ℕ := X 0
  have hz : At a b n i₀ z 0 := by simpa [z] using hXu 0
  obtain ⟨K₀, hK₀⟩ := hB
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) ((vF_ge_one r hs K₀).trans (hK₀ K₀ le_rfl))
  have htail : ∀ k, K₀ ≤ k →
      (height d i₀ z 0 k : ℝ) ≤ max (height d i₀ z 0 K₀ : ℝ) 7 + 92 * B := by
    intro k hk
    by_cases h6 : 6 ≤ height d i₀ z 0 k
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨s₀, h1, h2, h3, h4⟩ := high_entry_exists r hz K₀ m h6
      have hexcess : ∑ j ∈ Ico s₀ (K₀ + m), vx d i₀ j ≤ 92 * B := by
        have hdiv : (∑ j ∈ Ico s₀ (K₀ + m), vx d i₀ j) / B ≤ 92 := by
          rw [Finset.sum_div]
          calc ∑ j ∈ Ico s₀ (K₀ + m), vx d i₀ j / B
              ≤ ∑ j ∈ Ico s₀ (K₀ + m), vx d i₀ j / vF n i₀ j := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj' : K₀ ≤ j := le_trans h1 (Finset.mem_Ico.mp hj).1
                exact div_le_div_of_nonneg_left (vx_nonneg r j)
                  (lt_of_lt_of_le (by norm_num) (vF_ge_one r hs j)) (hK₀ j hj')
            _ ≤ 92 := h92 s₀ (K₀ + m) h4
        exact (div_le_iff₀ hBpos).mp hdiv
      have htel := height_telescope r hz h2
      have hstart : (height d i₀ z 0 s₀ : ℝ) ≤ max (height d i₀ z 0 K₀ : ℝ) 7 := by
        rcases le_max_iff.mp h3 with h3' | h3'
        · exact le_trans (by exact_mod_cast h3') (le_max_left _ _)
        · exact le_trans (by exact_mod_cast h3') (le_max_right _ _)
      linarith
    · have h5 : (height d i₀ z 0 k : ℝ) ≤ 7 := by
        exact_mod_cast (show height d i₀ z 0 k ≤ 7 by omega)
      have hle7 : (7 : ℝ) ≤ max (height d i₀ z 0 K₀ : ℝ) 7 := le_max_right _ _
      linarith
  let H₁ : ℕ := Nat.ceil (max (height d i₀ z 0 K₀ : ℝ) 7 + 92 * B)
  let H₀ : ℕ := (range K₀).sup (height d i₀ z 0)
  let H : ℕ := max H₀ H₁
  have hbd : ∀ k, height d i₀ z 0 k ≤ H := by
    intro k
    by_cases hk : k < K₀
    · exact le_trans (Finset.le_sup (f := height d i₀ z 0) (Finset.mem_range.mpr hk)) (le_max_left _ _)
    · have hk' : K₀ ≤ k := by omega
      have hleR : (height d i₀ z 0 k : ℝ) ≤ (H₁ : ℝ) :=
        (htail k hk').trans (Nat.le_ceil _)
      have hleN : height d i₀ z 0 k ≤ H₁ := by exact_mod_cast hleR
      exact le_trans hleN (le_max_right _ _)
  have bound : ∀ k : ℕ, syracuseExponent (syracuse^[k] z) ≤ H + 3 := by
    intro k
    have hal := (visitor_at r hz k).allow r
    have hd3 := r.three (i₀ + k)
    have hhk := hbd k
    omega
  refine ⟨z, hz, H + 3, bound, ?_⟩
  intro p y yo yp
  let l := (p - (b + i₀)).toNat
  let m := ((b + i₀) - p).toNat
  obtain ⟨zo, zp⟩ := phase_add a z (b + i₀) hz.1.odd hz.1.phase l
  obtain ⟨y1, y2⟩ := phase_add a y p yo yp m
  rw [show p + (m : ℤ) = b + i₀ + l by unfold l m; omega] at y2
  obtain ⟨k, hk⟩ := exists_syracuse_common_hit_of_same_oddOffset y1 zo y2 zp
  refine ⟨k + m, fun j hj => ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm (k + m), iterate_add_apply, iterate_add_apply, hk]
  simpa only [iterate_add_apply] using bound (u + (k + l))

/-- **Gap dichotomy on a capped mixed-tie tail (n-1c99f3c9e2).**
Under `hmix` and `Summable (vw n i₀)`, either every orbit in the component has
eventually bounded odd gaps (with a common uniform bound `N`), or the phase
costs `vF n i₀` are unbounded on every tail. -/
theorem gap_dichotomy_of_capped_tail (r : Row a b n d) {i₀ : ℕ}
    (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀ + k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k + 1) ≤ 7) :
    (∃ N : ℕ, ∀ (p : ℤ) (y : ℕ), Odd y → ShortcutOddOffset a y p →
        ∃ J : ℕ, ∀ k : ℕ, J ≤ k → syracuseExponent (syracuse^[k] y) ≤ N) ∨
      (∀ B : ℝ, ∀ K₀ : ℕ, ∃ k, K₀ ≤ k ∧ B < vF n i₀ k) := by
  by_cases h : ∃ B : ℝ, ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → vF n i₀ k ≤ B
  · obtain ⟨B, hB⟩ := h
    obtain ⟨_, _, N, _, hcomp⟩ := bounded_gaps_of_capped_tail r hs hmix hB
    exact Or.inl ⟨N, hcomp⟩
  · right
    intro B K₀
    by_contra hnot
    exact h ⟨B, K₀, fun k hk => not_lt.mp fun hlt => hnot ⟨k, hk, hlt⟩⟩

/-- **Gap dichotomy without assuming `Summable (vw n i₀)`**: under the
partial-sum mixed-tie cap and at least one mixed tie on the tail, either every
orbit in the component has eventually bounded odd gaps, or `vF n i₀` is
unbounded on every tail. -/
theorem gap_dichotomy_of_partial_cap (r : Row a b n d) {i₀ : ℕ}
    (hex : ∃ k, Mixed a b n (i₀ + k))
    (hcost : ∀ k, Mixed a b n (i₀ + k) →
      (∀ M, cost n (i₀ + k) M ≤ 7) ∧ (∀ M, cost n (i₀ + k + 1) M ≤ 7)) :
    (∃ N : ℕ, ∀ (p : ℤ) (y : ℕ), Odd y → ShortcutOddOffset a y p →
        ∃ J : ℕ, ∀ k : ℕ, J ≤ k → syracuseExponent (syracuse^[k] y) ≤ N) ∨
      (∀ B : ℝ, ∀ K₀ : ℕ, ∃ k, K₀ ≤ k ∧ B < vF n i₀ k) := by
  obtain ⟨k₀, hk₀⟩ := hex
  have hs : Summable (vw n i₀) := summable_of_cost_bounded r (hcost k₀ hk₀).1
  have hmix : ∀ k, Mixed a b n (i₀ + k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k + 1) ≤ 7 := by
    intro k hk
    refine ⟨vF_le_of_cost_le r hs (hcost k hk).1, ?_⟩
    have h1 : ∀ M, cost n (i₀ + (k + 1)) M ≤ 7 := by
      intro M
      rw [show i₀ + (k + 1) = i₀ + k + 1 by omega]
      exact (hcost k hk).2 M
    exact vF_le_of_cost_le r hs h1
  exact gap_dichotomy_of_capped_tail r hs hmix

#print axioms capped_tail_le_92
#print axioms summable_of_cost_bounded
#print axioms vF_le_of_cost_le
#print axioms capped_tail_le_92_of_partial_cap
#print axioms bounded_gaps_of_capped_tail
#print axioms gap_dichotomy_of_capped_tail
#print axioms gap_dichotomy_of_partial_cap

end CollatzConjecture.MixedTieFinal
