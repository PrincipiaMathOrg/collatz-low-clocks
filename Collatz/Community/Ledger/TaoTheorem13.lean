import Mathlib
import Collatz.Community.Ledger.TaoProp111

/-! # Tao's theorem: almost all Collatz orbits attain almost bounded values

T. Tao, arXiv 1909.03562, §3, from Prop 1.11 (`tao_prop_1_11`).

* `tao_3_1_syracuse`, `tao_3_1_collatz`: Theorem 3.1. The odd (resp. all) `N ≤ X` whose orbit stays
  above `N0` have `Σ 1/N ≤ C (log N0)^(-c) log X`.
* `tao_theorem_1_3`: if `f(N) → ∞`, then the `N` whose Collatz orbit never goes below `f(N)` have
  logarithmic density zero. The map is the project's `collatzStep` (`Collatz.Basic`), defined as in
  `Challenge.lean`.

Tao's telescoping over `y = x^(α^(-j))` is done with the potential `ℓ₀^(-c) - (log x)^(-c)`.

This does not prove the Collatz conjecture: a set of logarithmic density zero may contain divergent
orbits or nontrivial cycles. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical Filter Topology

/-- The Syracuse orbit of `N` reaches a value `≤ N0`. -/
def reach (N0 : ℝ) (N : ℕ) : Prop := ∃ k : ℕ, ((syracuse^[k]) N : ℝ) ≤ N0

lemma reach_of_iter {N0 : ℝ} {N n : ℕ} (h : reach N0 ((syracuse^[n]) N)) : reach N0 N := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + n, by rwa [Function.iterate_add_apply]⟩

lemma reach_pass {N0 : ℝ} (h1 : 1 ≤ N0) {x : ℝ} {N : ℕ} (hx : x ≤ N0) : reach N0 (pass x N) := by
  by_cases h : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x
  · obtain ⟨n, hn⟩ := h
    obtain ⟨m, -, hm⟩ := exists_passes hn
    exact ⟨0, by rw [pass_eq hm]; exact hm.1.trans hx⟩
  · exact ⟨0, by rw [pass, dif_neg h]; simpa using h1⟩

/-- If `N` passes below `x` at a point that reaches `N0`, so does the passage below any `x' ≥ x`. -/
lemma reach_pass_mono {N0 x x' : ℝ} {N n : ℕ} (hxx : x ≤ x') (hn : ((syracuse^[n]) N : ℝ) ≤ x)
    (h : reach N0 (pass x N)) : reach N0 (pass x' N) := by
  obtain ⟨m, -, hm⟩ := exists_passes hn
  obtain ⟨m', hle, hm'⟩ := exists_passes (hm.1.trans hxx)
  rw [pass_eq hm] at h
  rw [pass_eq hm']
  refine reach_of_iter (n := m - m') ?_
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle]

lemma prob_mono (y : ℝ) {P Q : ℕ → Prop} (h : ∀ N, P N → Q N) : prob y P ≤ prob y Q :=
  div_le_div_of_nonneg_right (logMass_mono y h) (Finset.sum_nonneg fun _ _ => by positivity)

lemma prob_or (y : ℝ) (P Q : ℕ → Prop) : prob y (fun N => P N ∨ Q N) ≤ prob y P + prob y Q := by
  unfold prob
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
  rw [logMass_ite, logMass_ite, logMass_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun N _ => ?_
  have : (0 : ℝ) ≤ 1 / N := by positivity
  by_cases p : P N <;> by_cases q : Q N <;> simp [p, q]

lemma sum_union_le (S T : Finset ℕ) : ∑ N ∈ S ∪ T, (1 : ℝ) / N ≤
    ∑ N ∈ S, (1 : ℝ) / N + ∑ N ∈ T, (1 : ℝ) / N := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- Theorem 3.1 on one window. -/
theorem window_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N0 : ℝ, 8 ≤ N0 → ∀ x : ℝ, 2 ≤ x →
    Real.log N0 ≤ 1.003 * Real.log x →
    prob (x ^ (1.001 : ℝ)) (fun N => ¬ reach N0 N) ≤ C * Real.log N0 ^ (-c) := by
  obtain ⟨c, C, hc, hC, h⟩ := tao_prop_1_11
  set a : ℝ := 1.001
  have ha : 0 < a := by norm_num [a]
  have hq : a ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num [a]) (by linarith)
  have hq0 : 0 < a ^ (-c) := by positivity
  set K : ℝ := 2 * C / (1 - a ^ (-c))
  have hK : 0 < K := div_pos (by linarith) (by linarith)
  have hKe : K * (1 - a ^ (-c)) = 2 * C := div_mul_cancel₀ _ (by linarith)
  refine ⟨c, K * a ^ c + C * (1.003 : ℝ) ^ c, hc, by positivity, fun N0 hN0 x hx hxN => ?_⟩
  have h1N : 1 ≤ N0 := by linarith
  have hl0 : 0 < Real.log N0 := Real.log_pos (by linarith)
  set u : ℝ → ℝ := fun x => prob (x ^ a) (fun N => ¬ reach N0 (pass x N))
  -- the recursion
  have xl : ∀ x : ℝ, 2 ≤ x → x ^ (-c) ≤ Real.log x ^ (-c) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (by linarith)
  have step : ∀ x : ℝ, 2 ≤ x → u (x ^ a) ≤ u x + 2 * C * Real.log x ^ (-c) := fun x hx => by
    obtain ⟨p1, p2⟩ := h x hx
    have hx0 : 0 ≤ x := by linarith
    have e : (x ^ a) ^ a = x ^ (a ^ 2) := by rw [← Real.rpow_mul hx0, sq]
    have hxa : x ≤ x ^ a := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith)
        (show (1 : ℝ) ≤ a by norm_num [a])
    have i1 : u (x ^ a) ≤ prob (x ^ (a ^ 2)) (fun N => ¬ reach N0 (pass x N)) +
        prob (x ^ (a ^ 2)) (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) := by
      simp only [u]; rw [e]
      refine (prob_mono _ fun N hN => ?_).trans (prob_or _ _ _)
      by_cases hp : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x
      · obtain ⟨n, hn⟩ := hp
        exact Or.inl fun hr => hN (reach_pass_mono hxa hn hr)
      · push Not at hp; exact Or.inr hp
    have i2 := p1 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have i3 := (abs_le.mp (p2 {M | ¬ reach N0 M})).1
    simp only [Set.mem_setOf_eq] at i3
    have i4 := mul_le_mul_of_nonneg_left (xl x hx) hC.le
    simp only [u] at i1 ⊢
    linarith
  -- telescoping with a potential
  set l0 := Real.log N0 / a
  have hl00 : 0 < l0 := by positivity
  have tele : ∀ n : ℕ, ∀ x : ℝ, 0 < x → l0 ≤ Real.log x → Real.log x ≤ a ^ n * Real.log N0 →
      u x ≤ K * (l0 ^ (-c) - Real.log x ^ (-c)) := by
    intro n
    have base : ∀ x : ℝ, 0 < x → l0 ≤ Real.log x → Real.log x ≤ Real.log N0 →
        u x ≤ K * (l0 ^ (-c) - Real.log x ^ (-c)) := fun x hx h0 h1 => by
      have hx' : x ≤ N0 := (Real.log_le_log_iff hx (by linarith)).mp h1
      have z : u x = 0 := by
        simp only [u, prob, logMass]
        rw [Finset.filter_false_of_mem fun N _ hN => hN.2 (reach_pass h1N hx')]; simp
      rw [z]
      exact mul_nonneg hK.le (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos hl00 h0 (by linarith)))
    induction n with
    | zero => intro x hx h0 h1; exact base x hx h0 (by simpa using h1)
    | succ n ih =>
      intro x hx h0 h1
      rcases le_total (Real.log x) (Real.log N0) with h2 | h2
      · exact base x hx h0 h2
      have hlx : Real.log (x ^ (1 / a)) = Real.log x / a := by rw [Real.log_rpow hx]; ring
      have hl : l0 ≤ Real.log (x ^ (1 / a)) := by rw [hlx]; simp only [l0]; gcongr
      have hz : 2 ≤ x ^ (1 / a) := by
        rw [← Real.log_le_log_iff (by norm_num) (by positivity)]
        refine le_trans ?_ hl
        rw [le_div_iff₀ ha]
        have h8 : Real.log 8 ≤ Real.log N0 := Real.log_le_log (by norm_num) hN0
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h8
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        simp only [a]; push_cast at h8; linarith
      have e : (x ^ (1 / a)) ^ a = x := by
        rw [← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
      have s := step _ hz
      rw [e] at s
      have i := ih (x ^ (1 / a)) (by positivity) hl (by
        rw [hlx, div_le_iff₀ ha]; rw [pow_succ] at h1; linarith)
      have hlp : 0 < Real.log (x ^ (1 / a)) := hl00.trans_le hl
      have ex : Real.log x ^ (-c) = a ^ (-c) * Real.log (x ^ (1 / a)) ^ (-c) := by
        rw [← Real.mul_rpow ha.le hlp.le, hlx, mul_div_cancel₀ _ ha.ne']
      rw [ex]
      calc u x ≤ K * (l0 ^ (-c) - Real.log (x ^ (1 / a)) ^ (-c)) +
            K * (1 - a ^ (-c)) * Real.log (x ^ (1 / a)) ^ (-c) := by rw [hKe]; linarith
        _ = _ := by ring
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have ub : u x ≤ K * a ^ c * Real.log N0 ^ (-c) := by
    have e : l0 ^ (-c) = a ^ c * Real.log N0 ^ (-c) := by
      simp only [l0]
      rw [Real.div_rpow hl0.le ha.le, Real.rpow_neg ha.le]; field_simp
    rw [mul_assoc, ← e]
    by_cases hc0 : l0 ≤ Real.log x
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log x / Real.log N0)
        (show (1 : ℝ) < a by norm_num [a])
      have t := tele n x hx0 hc0 (by rw [div_lt_iff₀ hl0] at hn; exact hn.le)
      have : 0 ≤ K * Real.log x ^ (-c) := by positivity
      linarith
    · have hx' : x ≤ N0 := by
        refine (Real.log_le_log_iff hx0 (by linarith)).mp ((not_le.mp hc0).le.trans ?_)
        exact div_le_self hl0.le (by norm_num [a])
      have z : u x = 0 := by
        simp only [u, prob, logMass]
        rw [Finset.filter_false_of_mem fun N _ hN => hN.2 (reach_pass h1N hx')]; simp
      rw [z]; positivity
  -- from the passage point back to `N`
  have fin : prob (x ^ a) (fun N => ¬ reach N0 N) ≤ u x +
      prob (x ^ a) (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) := by
    refine (prob_mono _ fun N hN => ?_).trans (prob_or _ _ _)
    by_cases hp : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x
    · obtain ⟨n, hn⟩ := hp
      obtain ⟨m, -, hm⟩ := exists_passes hn
      exact Or.inl fun hr => hN (reach_of_iter (n := m) (by rwa [pass_eq hm] at hr))
    · push Not at hp; exact Or.inr hp
  have p1 := (h x hx).1 _ (Set.mem_insert _ _)
  have i4 : x ^ (-c) ≤ (1.003 : ℝ) ^ c * Real.log N0 ^ (-c) := by
    refine (xl x hx).trans ?_
    have : Real.log N0 / 1.003 ≤ Real.log x := by rw [div_le_iff₀ (by norm_num)]; linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1.003)]
    field_simp
  have i5 := mul_le_mul_of_nonneg_left i4 hC.le
  have p2 := fin.trans (add_le_add ub (p1.trans i5))
  exact p2.trans (le_of_eq (by ring))

/-- Logarithmic mass of the odd `N ≤ X` whose Syracuse orbit stays above `N0`. -/
noncomputable def badSyr (N0 X : ℝ) : ℝ :=
  ∑ N ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun N => Odd N ∧ ¬ reach N0 N), (1 : ℝ) / N

lemma total_le {z : ℝ} (hz : 2 ≤ z) : logMass z (fun _ => True) ≤ 2 * Real.log z := by
  have hz0 : 0 < z := by linarith
  have l := Real.log_le_log (by norm_num) hz
  have l2 := Real.log_two_gt_d9
  rw [logMass_true]
  by_cases hM : ⌈z⌉₊ ≤ ⌊z ^ (1.001 : ℝ)⌋₊
  · have hM0 : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz0
    have p0 : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := hz.trans (Nat.le_ceil z)
    have p1 : (0 : ℝ) < (⌊z ^ (1.001 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hM0.trans_le hM
    have h := (abs_le.mp (abs_Hq_sub_le 2 1 _ _ (by norm_num) hM0 hM)).2
    rw [Real.log_div p1.ne' (by linarith)] at h
    have i0 : 1 / (⌈z⌉₊ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) p0
    have a1 := Real.log_le_log hz0 (Nat.le_ceil z)
    have a3 : Real.log (⌊z ^ (1.001 : ℝ)⌋₊ : ℝ) ≤ 1.001 * Real.log z := by
      rw [← Real.log_rpow hz0]; exact Real.log_le_log p1 (Nat.floor_le (by positivity))
    push_cast at h
    linarith
  · unfold Hq
    rw [Finset.Icc_eq_empty hM]; simp; linarith

/-- **Tao, Theorem 3.1**, for the Syracuse map. -/
theorem tao_3_1_syracuse : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N0 : ℝ, 2 ≤ N0 → ∀ X : ℝ, 2 ≤ X →
    badSyr N0 X ≤ C * Real.log N0 ^ (-c) * Real.log X := by
  obtain ⟨c, C, hc, hC, h⟩ := window_bound
  have l8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨c, 2000 * C + 3 * Real.log 8 ^ c, hc, by positivity, fun N0 hN0 X hX => ?_⟩
  have hl0 : 0 < Real.log N0 := Real.log_pos (by linarith)
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set δ := Real.log N0 ^ (-c)
  have hδ : 0 < δ := by positivity
  rcases le_total 8 N0 with h8 | h8
  swap
  · -- small `N0`: trivial bound
    have hf : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
    have p1 : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast hf
    have s := sum_inv_residue_le 1 0 1 ⌊X⌋₊ one_pos one_pos hf
    have s2 : badSyr N0 X ≤ 1 + Real.log X := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.Icc 1 ⌊X⌋₊).filter
        (fun M => M % 1 = 0 % 1)) (fun N hN => ?_) (fun _ _ _ => by positivity)).trans (s.trans ?_)
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hN).1, by omega⟩
      · have := Real.log_le_log p1 (Nat.floor_le (by linarith : (0 : ℝ) ≤ X))
        push_cast; norm_num; exact this
    have l2 := Real.log_two_gt_d9
    have l := Real.log_le_log (by norm_num) hX
    have k : 1 ≤ Real.log 8 ^ c * δ := by
      simp only [δ]
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hl0.le (Real.log_le_log (by linarith) h8) hc.le
    have k2 := mul_le_mul_of_nonneg_right k hlX.le
    have : 0 ≤ 2000 * C * δ * Real.log X := by positivity
    linarith
  have key : ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → Real.log X ≤ (1.001 : ℝ) ^ n * Real.log N0 →
      badSyr N0 X ≤ 2000 * C * δ * Real.log X := by
    have base : ∀ X : ℝ, 1 ≤ X → Real.log X ≤ Real.log N0 →
        badSyr N0 X ≤ 2000 * C * δ * Real.log X := fun X hX h1 => by
      have hX' : X ≤ N0 := (Real.log_le_log_iff (by linarith) (by linarith)).mp h1
      unfold badSyr
      rw [Finset.filter_false_of_mem]
      · rw [Finset.sum_empty]; have := Real.log_nonneg hX; positivity
      · intro N hN hb
        refine hb.2 ⟨0, ?_⟩
        have := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hN).2
        simpa using this.trans hX'
    intro n
    induction n with
    | zero => intro X hX h1; exact base X hX (by simpa using h1)
    | succ n ih =>
      intro X hX h1
      rcases le_total (Real.log X) (Real.log N0) with h2 | h2
      · exact base X hX h2
      have hX0 : 0 < X := by linarith
      have h8' : 3 * Real.log 2 ≤ Real.log N0 := by
        have := Real.log_le_log (by norm_num) h8
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
        push_cast at this; exact this
      have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      set z := X ^ (1 / 1.001 : ℝ)
      set x := X ^ (1 / 1.001 / 1.001 : ℝ)
      have hz0 : 0 < z := by positivity
      have hx0 : 0 < x := by positivity
      have lz : Real.log z = Real.log X / 1.001 := by simp only [z]; rw [Real.log_rpow hX0]; ring
      have lx : Real.log x = Real.log X / 1.001 / 1.001 := by
        simp only [x]; rw [Real.log_rpow hX0]; ring
      have exz : x ^ (1.001 : ℝ) = z := by
        simp only [x, z]; rw [← Real.rpow_mul hX0.le]; norm_num
      have ezX : z ^ (1.001 : ℝ) = X := by
        simp only [z]; rw [← Real.rpow_mul hX0.le]; norm_num
      have hz2 : 2 ≤ z := by
        rw [← Real.log_le_log_iff (by norm_num) hz0, lz, le_div_iff₀ (by norm_num)]; linarith
      have hx2 : 2 ≤ x := by
        rw [← Real.log_le_log_iff (by norm_num) hx0, lx, div_div, le_div_iff₀ (by norm_num)]
        linarith
      have w := h N0 h8 x hx2 (by
        rw [lx, div_div, mul_div_assoc', le_div_iff₀ (by norm_num)]; linarith)
      rw [exz] at w
      have T := total_le hz2
      have w' : logMass z (fun N => ¬ reach N0 N) ≤ C * δ * logMass z (fun _ => True) := by
        have t0 : 0 ≤ logMass z (fun _ => True) := Finset.sum_nonneg fun _ _ => by positivity
        rcases t0.eq_or_lt with t | t
        · rw [← t, mul_zero]
          exact (logMass_mono z fun _ _ => trivial).trans t.ge
        · exact (div_le_iff₀ t).mp w
      have split : badSyr N0 X ≤ badSyr N0 z + logMass z (fun N => ¬ reach N0 N) := by
        unfold badSyr logMass
        rw [ezX]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.Icc 1 ⌊z⌋₊).filter
          (fun N => Odd N ∧ ¬ reach N0 N) ∪ (Finset.Icc ⌈z⌉₊ ⌊X⌋₊).filter
          (fun N => Odd N ∧ ¬ reach N0 N)) (fun N hN => ?_) (fun _ _ _ => by positivity)).trans ?_
        · obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
          obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_Icc]
          rcases le_total (N : ℝ) z with g | g
          · exact Or.inl ⟨⟨a1, Nat.le_floor g⟩, b⟩
          · exact Or.inr ⟨⟨Nat.ceil_le.mpr g, a2⟩, b⟩
        · exact (sum_union_le _ _).trans
            (add_le_add le_rfl (le_of_eq (sum_filter_iff fun N => Iff.rfl)))
      have i := ih z (by linarith) (by
        rw [lz, div_le_iff₀ (by norm_num)]; rw [pow_succ] at h1; linarith)
      have T' := mul_le_mul_of_nonneg_left T (show 0 ≤ C * δ by positivity)
      have e : Real.log X = 1.001 * Real.log z := by rw [lz]; ring
      rw [e]
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log X / Real.log N0)
    (show (1 : ℝ) < 1.001 by norm_num)
  have k := key n X (by linarith) (by rw [div_lt_iff₀ hl0] at hn; exact hn.le)
  have : 0 ≤ 3 * Real.log 8 ^ c * δ * Real.log X := by positivity
  linarith

/-! ### From the Syracuse map to the Collatz map -/

lemma halve (e M : ℕ) : collatzStep^[e] (2 ^ e * M) = M := by
  induction e with
  | zero => simp
  | succ e ih =>
    have : collatzStep (2 ^ (e + 1) * M) = 2 ^ e * M := by
      rw [pow_succ, show 2 ^ e * 2 * M = 2 * (2 ^ e * M) by ring, collatzStep,
        if_pos (even_two_mul _), Nat.mul_div_cancel_left _ (by norm_num)]
    rw [Function.iterate_succ_apply, this, ih]

lemma syr_step {m : ℕ} (hm : Odd m) : ∃ j, collatzStep^[j] m = syracuse m := by
  refine ⟨syracuseExponent m + 1, ?_⟩
  have h := two_pow_syracuseExponent_mul_syracuse m
  rw [Function.iterate_succ_apply, collatzStep, if_neg (Nat.not_even_iff_odd.mpr hm), ← h]
  exact halve _ _

lemma syr_iter {m : ℕ} (hm : Odd m) (k : ℕ) : ∃ j, collatzStep^[j] m = (syracuse^[k]) m := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, hi⟩ := syr_step (iter_odd hm k)
    exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi, Function.iterate_succ_apply']⟩

/-- The Collatz orbit of `N` reaches a value `≤ N0`. -/
def colReach (N0 : ℝ) (N : ℕ) : Prop := ∃ k : ℕ, ((collatzStep^[k] N : ℕ) : ℝ) ≤ N0

/-- Logarithmic mass of the `1 ≤ N ≤ n` whose Collatz orbit stays above `N0`. -/
noncomputable def badCol (N0 : ℝ) (n : ℕ) : ℝ :=
  ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ colReach N0 N), (1 : ℝ) / N

lemma badSyr_nonneg (N0 X : ℝ) : 0 ≤ badSyr N0 X := Finset.sum_nonneg fun _ _ => by positivity

lemma badCol_le (N0 : ℝ) : ∀ n : ℕ, badCol N0 n ≤ 2 * badSyr N0 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := badSyr_nonneg N0 (0 : ℕ)
      unfold badCol; simp only [Finset.Icc_eq_empty (show ¬ 1 ≤ 0 by norm_num)]
      simp only [Finset.filter_empty, Finset.sum_empty]; linarith
    have h1 : badCol N0 n = ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ colReach N0 N) with Odd N,
        (1 : ℝ) / N + ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ colReach N0 N) with ¬ Odd N,
        (1 : ℝ) / N := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ colReach N0 N) with Odd N,
        (1 : ℝ) / N ≤ badSyr N0 n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun N hN => ?_) (fun _ _ _ => by positivity)
      obtain ⟨a, c⟩ := Finset.mem_filter.mp hN
      obtain ⟨a, b⟩ := Finset.mem_filter.mp a
      refine Finset.mem_filter.mpr ⟨by rwa [Nat.floor_natCast], c, fun ⟨k, hk⟩ => b ?_⟩
      obtain ⟨j, hj⟩ := syr_iter c k
      exact ⟨j, by rw [hj]; exact hk⟩
    have h3 : ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ colReach N0 N) with ¬ Odd N,
        (1 : ℝ) / N ≤ 1 / 2 * badCol N0 (n / 2) := by
      unfold badCol
      rw [Finset.mul_sum]
      rw [← Finset.sum_image (g := fun M => 2 * M) (f := fun N : ℕ => (1 : ℝ) / N)
        (s := (Finset.Icc 1 (n / 2)).filter fun N => ¬ colReach N0 N) (fun a _ b _ h => by
          simpa using h) |>.trans (Finset.sum_congr rfl fun M _ => by push_cast; ring)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun N hN => ?_) (fun _ _ _ => by positivity)
      obtain ⟨a, c⟩ := Finset.mem_filter.mp hN
      obtain ⟨a, b⟩ := Finset.mem_filter.mp a
      obtain ⟨M, hM⟩ := Nat.not_odd_iff_even.mp c
      have a := Finset.mem_Icc.mp a
      refine Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (by omega), fun ⟨k, hk⟩ => b ⟨k + 1, ?_⟩⟩, by omega⟩
      have : collatzStep N = M := by
        have := halve 1 M; rw [show 2 ^ 1 * M = N by omega] at this; exact this
      rw [Function.iterate_succ_apply, this]; exact hk
    have h4 := ih (n / 2) (by omega)
    have h5 : badSyr N0 ((n / 2 : ℕ) : ℝ) ≤ badSyr N0 n := by
      unfold badSyr
      rw [Nat.floor_natCast, Nat.floor_natCast]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc le_rfl (by omega))) (fun _ _ _ => by positivity)
    linarith

/-- **Tao, Theorem 3.1**, for the Collatz map. -/
theorem tao_3_1_collatz : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N0 : ℝ, 2 ≤ N0 → ∀ n : ℕ, 2 ≤ n →
    ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ∀ k : ℕ, N0 < ((collatzStep^[k] N : ℕ) : ℝ)),
      (1 : ℝ) / N ≤ C * Real.log N0 ^ (-c) * Real.log n := by
  obtain ⟨c, C, hc, hC, h⟩ := tao_3_1_syracuse
  refine ⟨c, 2 * C, hc, by positivity, fun N0 hN0 n hn => ?_⟩
  have a := h N0 hN0 n (by exact_mod_cast hn)
  have b := badCol_le N0 n
  have e : ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ∀ k : ℕ, N0 < ((collatzStep^[k] N : ℕ) : ℝ)),
      (1 : ℝ) / N = badCol N0 n :=
    sum_filter_iff fun N => by unfold colReach; push Not; rfl
  rw [e]; linarith

/-- **Tao's theorem (Theorem 1.3 of arXiv 1909.03562).** If `f(N) → ∞`, then `Col_min(N) < f(N)`
for almost all `N` in the sense of logarithmic density: the `N ≤ n` whose Collatz orbit never goes
below `f(N)` have `Σ 1/N = o(log n)`. -/
theorem tao_theorem_1_3 (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ => (∑ N ∈ (Finset.Icc 1 n).filter
      (fun N => ¬ ∃ k : ℕ, ((collatzStep^[k] N : ℕ) : ℝ) < f N), (1 : ℝ) / N) / Real.log n)
      atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, h⟩ := tao_3_1_collatz
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `N0`
  have t1 : Tendsto (fun N0 : ℝ => C * Real.log N0 ^ (-c)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul C
    simpa using this
  obtain ⟨N0, hN0, hN2⟩ := ((t1.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 2)).exists
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop N0))
  set B := ∑ N ∈ Finset.range A, (1 : ℝ) / N
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp (hlog.eventually (eventually_gt_atTop (2 * B / ε)))
  refine ⟨max n1 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hl := hn1 n ((le_max_left _ _).trans hn)
  have hlp : 0 < Real.log n := lt_of_le_of_lt (by positivity) hl
  have bd : ∑ N ∈ (Finset.Icc 1 n).filter
      (fun N => ¬ ∃ k : ℕ, ((collatzStep^[k] N : ℕ) : ℝ) < f N), (1 : ℝ) / N ≤
      B + C * Real.log N0 ^ (-c) * Real.log n := by
    refine le_trans ?_ (add_le_add_right (h N0 hN2 n hn2) B)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range A ∪ (Finset.Icc 1 n).filter
      (fun N => ∀ k : ℕ, N0 < ((collatzStep^[k] N : ℕ) : ℝ))) (fun N hN => ?_)
      (fun _ _ _ => by positivity)).trans ?_
    · obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
      push Not at b
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
      rcases lt_or_ge N A with g | g
      · exact Or.inl g
      · exact Or.inr ⟨a, fun k => (hA N g).trans_le (b k)⟩
    · exact sum_union_le _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hlp.le), div_lt_iff₀ hlp]
  rw [div_lt_iff₀ hε] at hl
  have := mul_lt_mul_of_pos_right hN0 hlp
  linarith

end CollatzConjecture.TaoTransfer
