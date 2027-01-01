import Collatz.Community.Ledger.UniformOddTargetLimits
import Collatz.Community.Ledger.FirstExitPredecessors
import Collatz.Ledger.LastExit

/-
Meetings under a finite ceiling and their simultaneous dependence on height.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# A uniform bound on the height after a fixed delay

This strengthens the natural-density minimum argument. The initial shell
estimate and the summations adapting it to all starts follow jtsonis,
TaoNaturalDensity.lean (9e66281331dd, Apache-2.0, see NOTICE). Replacing
an infinite avoidance event requires controlling *which path* goes low.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity Filter Topology

open Classical in
/-- Few starts are above one quarter of their shell bottom at some time in `[K, m]`. -/
theorem late_quarter (η : ℝ) (hη : 0 < η) : ∃ K m0 : ℕ, ∀ m, m0 ≤ m →
    (((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ 4 * T^[l] x).card : ℝ) ≤ η * 2 ^ m := by
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have r1 : rh < 1 := by linarith [rh_le]
  have s := summable_geometric_of_lt_one rh_pos.le r1
  have t1 : Filter.Tendsto (fun K : ℕ => rh ^ K * (√2 / (1 - rh))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rh_pos.le r1).mul_const (√2 / (1 - rh))
  obtain ⟨K, hK⟩ := (t1.eventually (gt_mem_nhds (half_pos hε))).exists
  have q0 : 0 < (√2)⁻¹ := by positivity
  have q1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have t2 : Filter.Tendsto (fun m : ℕ => 20 * (((m : ℝ) + 1) * (√2)⁻¹ ^ m)) Filter.atTop (nhds 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one q0.le q1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1
    have := (a.add b).const_mul 20
    simp only [add_zero, mul_zero] at this
    refine this.congr fun m => by ring
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (t2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨K, m0, fun m hm => ?_⟩
  have sub : ((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ 4 * T^[l] x) ⊆
      (Finset.Ico K (m + 1)).biUnion fun l => (sh m).filter fun x => 2 ^ m ≤ 4 * T^[l] x := by
    intro x hx
    obtain ⟨hx, l, a, b, c⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨a, by omega⟩, Finset.mem_filter.mpr ⟨hx, c⟩⟩
  have pm : (0 : ℝ) < √2 ^ m := by positivity
  have e2 : √((2 : ℝ) ^ m) = √2 ^ m := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  have one : ∀ l ∈ Finset.Ico K (m + 1), (((sh m).filter fun x => 2 ^ m ≤ 4 * T^[l] x).card : ℝ) ≤
      2 ^ m * 2 * (rh ^ l * √2 + 20 * (√2)⁻¹ ^ m) := by
    intro l hl
    have := shell_markov (by have := Finset.mem_Ico.mp hl; omega : l ≤ m) _
      (Finset.filter_subset (fun x => 2 ^ m ≤ 4 * T^[l] x) (sh m)) (√2 ^ m / 2) (fun x hx => by
        rw [div_le_iff₀ (by norm_num), ← e2, mul_comm _ (2 : ℝ)]
        have q : (2 : ℝ) ^ m ≤ 4 * (T^[l] x : ℕ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
        simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using
          Real.sqrt_le_sqrt q)
    rw [← le_div_iff₀ (half_pos pm)] at this
    refine this.trans (le_of_eq ?_)
    rw [pow_succ, Real.sqrt_mul (by positivity), e2, inv_pow]
    field_simp
  have c1 : (((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ 4 * T^[l] x).card : ℝ) ≤
      ∑ l ∈ Finset.Ico K (m + 1), 2 ^ m * 2 * (rh ^ l * √2 + 20 * (√2)⁻¹ ^ m) :=
    le_trans (by exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le)
      (Finset.sum_le_sum one)
  refine c1.trans ?_
  rw [← Finset.mul_sum, show η * (2 : ℝ)^m = (2:ℝ)^m * 2 * ε by dsimp [ε]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have g : ∑ l ∈ Finset.Ico K (m + 1), rh ^ l ≤ rh ^ K / (1 - rh) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one rh_pos.le r1]
    exact mul_le_mul_of_nonneg_left (s.sum_le_tsum _ fun _ _ => by have := rh_pos; positivity)
      (by have := rh_pos; positivity)
  have g1 := mul_le_mul_of_nonneg_right g (Real.sqrt_nonneg 2)
  have g2 : ((m + 1 - K : ℕ) : ℝ) * (20 * (√2)⁻¹ ^ m) ≤ 20 * (((m : ℝ) + 1) * (√2)⁻¹ ^ m) := by
    have : ((m + 1 - K : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.sub_le _ _
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 20 * (√2)⁻¹ ^ m by positivity)
    linarith
  have g3 : rh ^ K / (1 - rh) * √2 = rh ^ K * (√2 / (1 - rh)) := by ring
  rw [g3] at g1
  linarith [hm0 m hm]


/-- The ceiling is relative to the original input. We make no request
about the heights at the first K shortcut dates. -/
def Descent (c K Y x : ℕ) : Prop :=
  ∃ t, T^[t] x ≤ Y ∧ ∀ i, K ≤ i → i ≤ t → c * T^[i] x ≤ x

theorem clear_to_floor {Y x : ℕ} (hY : 1 ≤ Y) (hn : ¬ Trip Y x) :
    ∃ t, T^[t] x ≤ Y ∧ Clear Y x t := by
  have hex : ∃ t, T^[t] x ≤ Y := by
    by_contra! h
    obtain ⟨t, hb, _⟩ := path_bound hY x h
    exact hn ⟨t, hb, fun j _ => h j⟩
  let t := Nat.find hex
  refine ⟨t, Nat.find_spec hex, ?_⟩
  have he : ∀ i < t, Y < T^[i] x := fun i hi => lt_of_not_ge (Nat.find_min hex hi)
  exact fun i hi => ⟨he i hi, fun hb => hn ⟨i, hb, fun j hj => he _ (hj.trans_lt hi)⟩⟩

open Classical in
theorem descent_shell (ε : ℝ) (hε : 0 < ε) : ∃ K Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ m,
    (((sh m).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x).card : ℝ) ≤ ε * 2 ^ m := by
  obtain ⟨Y₁, h₁⟩ := trip_shell_rare (ε/2) (half_pos hε)
  obtain ⟨J, m₀, h₂⟩ := late_quarter (ε/2) (half_pos hε)
  let K := J + 1
  let d := max m₀ 300
  refine ⟨K, max Y₁ (2 ^ (d+1)), fun Y hY m => ?_⟩
  have Y0 := (le_max_right _ _).trans hY
  have Y1 : 1 ≤ Y := (Nat.one_le_two_pow).trans Y0
  rcases le_or_gt m d with h | h
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp
      positivity
    rintro x hx ⟨_, hn⟩
    have le := (Finset.mem_Ico.mp hx).2.le.trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h)).trans Y0)
    exact hn ⟨0, le, by intros; omega⟩
  have d0 : m₀ ≤ m := (le_max_left _ _).trans h.le
  have d1 : 300 ≤ m := (le_max_right _ _).trans h.le
  have sub : ((sh m).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x) ⊆
      ((sh m).filter fun x => ¬ 3 ∣ x ∧ Trip Y x) ∪
        ((sh m).filter fun x => ∃ l, J ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ 4 * T^[l] x) := by
    intro x hx
    obtain ⟨hx, h3, hn⟩ := Finset.mem_filter.mp hx
    by_cases htr : Trip Y x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h3, htr⟩)
    obtain ⟨t, ht, hc⟩ := clear_to_floor Y1 htr
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ?_⟩)
    by_contra bad
    apply hn
    refine ⟨t, ht, fun i hK hi => le_trans ?_ (Finset.mem_Ico.mp hx).1⟩
    rcases le_or_gt i m with him | him
    · exact (lt_of_not_ge fun g => bad ⟨i, by omega, him, g⟩).le
    · exact (clear_after Y1 d1 hx (fun j hj => hc j (hj.trans_le hi)) him).le
  have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have r := add_le_add (h₁ Y ((le_max_left _ _).trans hY) m) (h₂ m d0)
  exact (le_trans (by exact_mod_cast q) r).trans (le_of_eq (by ring))

open Classical in
/-- All starts prime to `3`, uniformly in the sample size. -/
theorem unit_descent (ε : ℝ) (hε : 0 < ε) : ∃ K Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x).card : ℝ) ≤ ε * n := by
  obtain ⟨K, Y0, h⟩ := descent_shell (ε / 2) (by positivity)
  refine ⟨K, Y0, fun Y hY n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x) ⊆
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => (sh m).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right a2)), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩, b⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x).card : ℝ) ≤
      ∑ m ∈ Finset.range (Nat.log 2 n + 1), ε / 2 * 2 ^ m :=
    le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun m _ => h Y hY m)
  refine c'.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ]
  nlinarith

lemma T_double (x : ℕ) : T x ≤ 2*x := by
  rcases Nat.even_or_odd x with ⟨u, rfl⟩ | h
  · rw [← two_mul, T_even]
    omega
  · have := T_odd h
    omega

lemma T_pow_bound (x j : ℕ) : T^[j] x ≤ 2^j*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact (T_double _).trans (by nlinarith)

/-- Undo all the initial halvings and the first odd departure. -/
theorem restore_halves {u K Y : ℕ} (hd : Descent 4 K Y (T u)) (v : ℕ) :
    Descent 2 (2*K+4) Y (2^v * u) := by
  obtain ⟨t, ht, hc⟩ := hd
  have E : T^[v+1] (2^v * u) = T u := by rw [Function.iterate_succ_apply', T_pow]
  refine ⟨t+(v+1), by rw [Function.iterate_add_apply, E]; exact ht, fun i hi hit => ?_⟩
  rcases le_or_gt i v with h1 | h1
  · have e : T^[i] (2^v * u) = 2^(v-i)*u := by
      conv_lhs =>
        rw [← Nat.add_sub_of_le h1, pow_add, mul_assoc]
      exact T_pow i _
    rw [e]
    calc 2 * (2^(v-i)*u) = 2^(v-i+1)*u := by rw [pow_succ]; ring
         _ ≤ 2^v*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  let j := i-(v+1)
  have he : T^[i] (2^v*u) = T^[j] (T u) := by
    conv_lhs => rw [show i = j + (v+1) by dsimp [j]; omega, Function.iterate_add_apply, E]
  rw [he]
  have dy := T_double u
  rcases le_or_gt K j with hK | hK
  · have := hc j hK (by dsimp [j]; omega)
    exact le_trans (by omega : 2 * T^[j] (T u) ≤ u) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos v))
  · have jv : j+2 ≤ v := by dsimp [j] at hK ⊢; omega
    calc 2 * T^[j] (T u) ≤ 2 * (2^j * T u) := Nat.mul_le_mul_left _ (T_pow_bound _ _)
         _ ≤ 2 * (2^j * (2*u)) := by gcongr
         _ = 2^(j+2)*u := by rw [pow_add]; ring
         _ ≤ 2^v*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) jv)

open Classical in
/-- All positive starts, for the shortcut map. -/
theorem delayed_descent (ε : ℝ) (hε : 0 < ε) : ∃ R Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun x => ¬ Descent 2 R Y x).card : ℝ) ≤ ε * n := by
  obtain ⟨K, Y0, h⟩ := unit_descent (ε / 4) (by positivity)
  refine ⟨2 * K + 4, Y0, fun Y hY n => ?_⟩
  set U : ℕ → Finset ℕ := fun v => (Finset.Icc 1 (2 * n / 2 ^ v)).filter fun x => ¬ 3 ∣ x ∧ ¬ Descent 4 K Y x
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ Descent 2 (2 * K + 4) Y x) ⊆
      (Finset.range (n + 1)).biUnion fun v => (U v).image fun w => 2 ^ v * ((2 * w - 1) / 3) := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
    have t := T_odd hu
    have p := Nat.two_pow_pos v
    have u1 : 1 ≤ u := hu.pos
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨T u,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega, ?_⟩, ?_⟩⟩
    · have : v < 2 ^ v := Nat.lt_two_pow_self
      nlinarith
    · rw [Nat.le_div_iff_mul_le p]; nlinarith
    · exact fun h => b (restore_halves h v)
    · rw [show (2 * T u - 1) / 3 = u by omega]
  have c := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun v _ => Finset.card_image_le))
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ Descent 2 (2 * K + 4) Y x).card : ℝ) ≤
      ∑ v ∈ Finset.range (n + 1), ε / 2 * n * (1 / 2) ^ v := by
    refine le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun v _ => (h Y hY _).trans ?_)
    have : ((2 * n / 2 ^ v : ℕ) : ℝ) ≤ 2 * n / 2 ^ v := by
      refine Nat.cast_div_le.trans (le_of_eq (by push_cast; ring))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    rw [one_div_pow]; ring
  refine c'.trans ?_
  rw [← Finset.mul_sum]
  have g : ∑ v ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ v ≤ 2 :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
      fun _ _ => by positivity).trans (le_of_eq tsum_geometric_two)
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling

/-!
# Seeing the true components through a finite ceiling

The clocks on the two arms are independent, and all heights include
the intermediate peaks of the ordinary map. A single exceptional set
works for every later ceiling and every pair in the sample.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors TaoDensity Finset

def Visible (k H x : ℕ) : Prop := ∀ i ≤ k, collatzStep^[i] x ≤ H

def Join (H x y : ℕ) : Prop := ∃ z, Inside H x z ∧ Inside H y z

def Same (x y : ℕ) : Prop := ∃ H, Join H x y

def Stays (H x : ℕ) : Prop := ∀ i : ℕ, collatzStep^[i] x ≤ H

def Bounded (x : ℕ) : Prop := ∃ H, Stays H x

def One (x : ℕ) : Prop := ∃ i : ℕ, collatzStep^[i] x = 1

variable {H K x y z u v k R Y : ℕ}

theorem visible_clock (x j : ℕ) : ∃ i ≤ 2*j, collatzStep^[i] x = T^[j] x := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi, he⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases Nat.even_or_odd (T^[j] x) with h | h
    · refine ⟨1+i, by omega, ?_⟩
      rw [Function.iterate_add_apply, he]
      simp [T, collatzStep, h]
    · refine ⟨2+i, by omega, ?_⟩
      have e : Even (3 * T^[j] x + 1) := (((by decide : Odd 3).mul h)).add_one
      rw [Function.iterate_add_apply, he]
      simp [T, collatzStep, Nat.not_even_iff_odd.mpr h, e]

theorem inside_step_of_peak (hx : x ≤ H) (hp : 2*T x ≤ H) : Inside H x (T x) := by
  rcases Nat.even_or_odd x with he | ho
  · have eq : T x = collatzStep x := by simp [T, collatzStep, he]
    rw [eq] at hp ⊢
    exact Inside.step hx (by omega)
  · have h : collatzStep x = 2*T x := by
      rw [T_odd ho, collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    have hi := Inside.step hx (show collatzStep x ≤ H from h.le.trans hp)
    rw [h] at hi
    have e : collatzStep (2*T x) = T x := by simp [collatzStep]
    have hj := Inside.step hp (show collatzStep (2*T x) ≤ H by rw [e]; omega)
    rw [e] at hj
    exact hi.trans hj

theorem inside_end (h : Inside H x y) : y ≤ H := by
  obtain ⟨i, rfl, hi⟩ := h
  exact hi i le_rfl

theorem Descent.small (hd : Descent 2 R Y x) (hk : 2*R ≤ k) (hc : Visible k H x) :
    ∃ y ≤ Y, Inside H x y := by
  obtain ⟨t, ht, h⟩ := hd
  refine ⟨T^[t] x, ht, ?_⟩
  have xH : x ≤ H := hc 0 (Nat.zero_le _)
  suffices ∀ j ≤ t, Inside H x (T^[j] x) from this t le_rfl
  intro j
  induction j with
  | zero => exact fun _ => Inside.refl xH
  | succ j ih =>
    intro h1
    rcases le_or_gt (j+1) R with hj | hj
    · obtain ⟨i, hi, he⟩ := visible_clock x (j+1)
      exact ⟨i, he, fun a ha => hc a (by omega)⟩
    · have h2 := ih (by omega)
      have hp := (h _ hj.le h1).trans xH
      rw [Function.iterate_succ_apply'] at hp ⊢
      exact h2.trans (inside_step_of_peak (inside_end h2) hp)

theorem inside_order (hx : Inside H x y) (hy : Inside H x z) :
    Inside H y z ∨ Inside H z y := by
  have aux {a b : ℕ} (h : a ≤ b) (hb : ∀ j ≤ b, collatzStep^[j] x ≤ H) :
      Inside H (collatzStep^[a] x) (collatzStep^[b] x) := by
    refine ⟨b-a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h], ?_⟩
    intro i hi
    rw [← Function.iterate_add_apply]
    exact hb _ (by omega)
  obtain ⟨i, rfl, hi⟩ := hx
  obtain ⟨j, rfl, hj⟩ := hy
  exact (le_total i j).imp (fun h => aux h hj) (fun h => aux h hi)

theorem Join.refl (h : x ≤ H) : Join H x x := ⟨x, Inside.refl h, Inside.refl h⟩

theorem Join.symm (h : Join H x y) : Join H y x := by
  obtain ⟨w, a, b⟩ := h
  exact ⟨w,b,a⟩

theorem Join.trans (a : Join H x y) (b : Join H y z) : Join H x z := by
  obtain ⟨w, c, d⟩ := a
  obtain ⟨r, e, f⟩ := b
  rcases inside_order d e with h | h
  · exact ⟨r, c.trans h, f⟩
  · exact ⟨w, c, f.trans h⟩

theorem Join.mono (h : Join H x y) (hl : H ≤ K) : Join K x y := by
  obtain ⟨w, a, b⟩ := h
  exact ⟨w,a.mono hl,b.mono hl⟩

theorem joins (h : Inside H x y) : Join H x y := ⟨y,h,Inside.refl (inside_end h)⟩

theorem Join.same (h : Join H x y) : Same x y := ⟨H,h⟩

theorem Same.refl (x : ℕ) : Same x x := ⟨x,Join.refl le_rfl⟩

theorem Same.symm (h : Same x y) : Same y x := by
  obtain ⟨h, p⟩ := h
  exact ⟨h, p.symm⟩

theorem Same.trans (h : Same x y) (q : Same y z) : Same x z := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,r⟩ := q
  exact ⟨max a b,(p.mono (le_max_left a b)).trans (r.mono (le_max_right a b))⟩

theorem Same.iff_paths : Same x y ↔
    ∃ i j : ℕ, collatzStep^[i] x = collatzStep^[j] y := by
  constructor
  · rintro ⟨_, _, ⟨i, hi, _⟩, j, hj, _⟩
    exact ⟨i, j, hi.trans hj.symm⟩
  · rintro ⟨i,j,e⟩
    let a := (range (i+1)).sup fun l => collatzStep^[l] x
    let b := (range (j+1)).sup fun l => collatzStep^[l] y
    exact ⟨max a b, _, ⟨i, e, fun l h => (le_sup (s := range (i+1))
      (f := fun m => collatzStep^[m] x) (mem_range.mpr (by omega))).trans (le_max_left a b)⟩,
      j, rfl, fun l h => (le_sup (s := range (j+1))
        (f := fun m => collatzStep^[m] y) (mem_range.mpr (by omega))).trans (le_max_right a b)⟩

/-- All eventual relations among a fixed finite set hold in one graph.
No effective bound on this graph is used or inferred. -/
theorem finite_decisions (Y : ℕ) : ∃ B, ∀ H ≥ B,
    (∀ x ≤ Y, ∀ y ≤ Y, Same x y → Join H x y) ∧
    (∀ x ≤ Y, Bounded x → Stays H x) ∧ (∀ x ≤ Y, One x → Inside H x 1) := by
  classical
  have hc (x y : ℕ) : ∃ H, Same x y → Join H x y := by
    by_cases h : Same x y
    · obtain ⟨a,p⟩ := h
      exact ⟨a, fun _ => p⟩
    exact ⟨0, fun p => (h p).elim⟩
  have hb (x : ℕ) : ∃ H, Bounded x → Stays H x := by
    by_cases h : Bounded x
    · obtain ⟨a,p⟩ := h
      exact ⟨a, fun _ => p⟩
    exact ⟨0, fun p => (h p).elim⟩
  have ho (x : ℕ) : ∃ H, One x → Inside H x 1 := by
    by_cases h : One x
    · obtain ⟨i,hi⟩ := h
      exact ⟨(range (i+1)).sup (fun m => collatzStep^[m] x), fun _ =>
        ⟨i,hi,fun m hm => le_sup (f := fun j => collatzStep^[j] x)
          (mem_range.mpr (by omega))⟩⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose c hc using hc
  choose b hb using hb
  choose o ho using ho
  let L := range (Y+1)
  let a := L.sup (fun x => L.sup (c x))
  refine ⟨max a (max (L.sup b) (L.sup o)), fun H hH => ?_⟩
  have mem (x : ℕ) (h : x ≤ Y) : x ∈ L := mem_range.mpr (by omega)
  obtain ⟨ha,hb',ho'⟩ := (show a ≤ H ∧ L.sup b ≤ H ∧ L.sup o ≤ H by
    simpa only [max_le_iff] using hH)
  refine ⟨fun x hx y hy q => (hc x y q).mono ?_, fun x hx q i =>
    (hb x q i).trans ((le_sup (f := b) (mem x hx)).trans hb'), fun x hx q =>
    (ho x q).mono ((le_sup (f := o) (mem x hx)).trans ho')⟩
  exact (le_sup (f := c x) (mem y hy)).trans
    ((le_sup (f := fun t => L.sup (c t)) (mem x hx)).trans ha)

/-- Record the actual landing, with all intermediate ordinary heights. -/
def Low (H Y x : ℕ) : Prop := ∃ y ≤ Y, Inside H x y

structure Resolved (Y H : ℕ) : Prop where
  pairs : ∀ x ≤ Y, ∀ y ≤ Y, Same x y → Join H x y
  bounded : ∀ x ≤ Y, Bounded x → Stays H x
  one : ∀ x ≤ Y, One x → Inside H x 1

theorem Low.compare (hx : Low H Y x) (hy : Low H Y y) (hr : Resolved Y H) :
    Join H x y ↔ Same x y := by
  obtain ⟨a, ha, ax⟩ := hx
  obtain ⟨b, hb, by'⟩ := hy
  refine ⟨Join.same, fun h => ?_⟩
  have hs := (joins ax).same.symm.trans (h.trans (joins by').same)
  exact (joins ax).trans ((hr.pairs a ha b hb hs).trans (joins by').symm)

theorem Low.stays (hx : Low H Y x) (hr : Resolved Y H) :
    Stays H x ↔ Bounded x := by
  refine ⟨fun h => ⟨H,h⟩, ?_⟩
  obtain ⟨a,ha,i,rfl,hi⟩ := hx
  rintro ⟨B,hB⟩ t
  rcases le_or_gt t i with h | h
  · exact hi _ h
  have b : Bounded (collatzStep^[i] x) :=
    ⟨B,fun j => by rw [← Function.iterate_add_apply]; exact hB _⟩
  have := hr.bounded _ ha b (t-i)
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h.le] at this

theorem Low.one (hx : Low H Y x) (hr : Resolved Y H) :
    Inside H x 1 ↔ One x := by
  refine ⟨fun ⟨i,h,_⟩ => ⟨i,h⟩, ?_⟩
  obtain ⟨a,ha,i,rfl,hi⟩ := hx
  rintro ⟨t,ht⟩
  rcases le_or_gt t i with h | h
  · exact ⟨t,ht,fun j hj => hi j (hj.trans h)⟩
  have b : One (collatzStep^[i] x) :=
    ⟨t-i,by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le,ht]⟩
  exact Inside.trans ⟨i,rfl,hi⟩ (hr.one _ ha b)

/-- One delay, one floor and one exception set suffice simultaneously
for every ceiling above the sample and every longer visible prefix. -/
theorem uniform_core (ε : ℝ) (hε : 0 < ε) : ∃ J Y B : ℕ, ∀ N ≥ B,
    ∃ E : Finset ℕ, E ⊆ Icc 1 N ∧ (E.card : ℝ) ≤ ε*N ∧
      ∀ H ≥ N, Resolved Y H ∧
        ∀ k ≥ J, ∀ x ∈ Icc 1 N, x ∉ E → Visible k H x → Low H Y x := by
  classical
  obtain ⟨R,Y,h⟩ := delayed_descent ε hε
  obtain ⟨B, hB⟩ := finite_decisions Y
  refine ⟨2*R,Y,B,fun N hN => ⟨(Icc 1 N).filter (fun x => ¬ Descent 2 R Y x),
    filter_subset ..,h Y le_rfl N,fun H hH => ?_⟩⟩
  obtain ⟨p,b,o⟩ := hB H (hN.trans hH)
  refine ⟨⟨p,b,o⟩,fun k hk x hx he hv => ?_⟩
  have hd : Descent 2 R Y x := by
    by_contra hn
    exact he (mem_filter.mpr ⟨hx,hn⟩)
  exact hd.small hk hv

/-- On the surviving rows the three finite observations are exact off
the same small exceptional set of starts. -/
theorem uniform_visible_rows (ε : ℝ) (hε : 0 < ε) : ∃ J B : ℕ, ∀ N ≥ B,
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ ε*N ∧
      ∀ H ≥ N, ∀ k ≥ J, ∀ x ∈ Icc 1 N, x ∉ E → Visible k H x →
        (Stays H x ↔ Bounded x) ∧ (Inside H x 1 ↔ One x) ∧
        ∀ y ∈ Icc 1 N, y ∉ E → Visible k H y → (Join H x y ↔ Same x y) := by
  obtain ⟨J,Y,B,h⟩ := uniform_core ε hε
  refine ⟨J,B,fun N hN => ?_⟩
  obtain ⟨E,_,he,q⟩ := h N hN
  refine ⟨E,he,fun H hH k hk x hx xe xc => ?_⟩
  obtain ⟨r,p⟩ := q H hH
  have a := p k hk x hx xe xc
  exact ⟨a.stays r,a.one r,fun y hy ye yc => a.compare (p k hk y hy ye yc) r⟩

end CollatzConjecture.Ceiling

/-!
# Early first exits cannot occupy many rows of one component

The bound depends only on the ordinary cutoff in time. No restriction
on the other arm is needed. A late arm may be arbitrarily long.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H k x y z u v t : ℕ}

noncomputable def piece (N H x : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (Join H x)

def Heavy (N H t x : ℕ) : Prop := t ≤ (piece N H x).card

theorem mem_piece : y ∈ piece N H x ↔ y ∈ Icc 1 N ∧ Join H x y := mem_filter

theorem piece_eq (h : Join H x y) : piece N H x = piece N H y := by
  ext z
  rw [mem_piece,mem_piece]
  exact and_congr_right fun _ => ⟨h.symm.trans,h.trans⟩

/-- All starts that reach z by time k are included. Some redundant
inverse candidates are kept so we can count without divisibility tests. -/
def ancestors (z : ℕ) : ℕ → Finset ℕ
  | 0 => {z}
  | j+1 => insert z (((ancestors z j).image (fun n => 2*n)) ∪
                        ((ancestors z j).image (fun n => (n-1)/3)))

theorem ancestors_size (z k : ℕ) : (ancestors z k).card < 2^(k+1) := by
  induction k with
  | zero => simp [ancestors]
  | succ k ih =>
    rw [ancestors, pow_succ _ (k+1)]
    refine lt_of_le_of_lt (card_insert_le _ _) ?_
    have q := (card_union_le ((ancestors z k).image (fun n => 2*n))
        ((ancestors z k).image (fun n => (n-1)/3))).trans (Nat.add_le_add card_image_le card_image_le)
    omega

theorem in_ancestors (h : t ≤ k) (e : collatzStep^[t] x = z) : x ∈ ancestors z k := by
  induction k generalizing t x with
  | zero =>
    have : t = 0 := by omega
    subst t
    simpa [ancestors] using e
  | succ k ih =>
    rw [ancestors]
    cases t with
    | zero => exact mem_insert.mpr (Or.inl e)
    | succ t =>
      rw [Function.iterate_succ_apply] at e
      have q := ih (x := collatzStep x) (t := t) (by omega) e
      apply mem_insert.mpr
      right
      by_cases c : Even x
      · exact mem_union_left _ (mem_image.mpr ⟨_,q,by
          simp only [collatzStep,ite_eq_left c]
          obtain ⟨r,rfl⟩ := c
          omega⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,q,by
          simp only [collatzStep,ite_eq_right c]
          omega⟩)

def Exit (H x z : ℕ) : Prop := Inside H x z ∧ H < collatzStep z

theorem Exit.last (h : Exit H x z) (p : Inside H z y) : z = y := by
  obtain ⟨j,e,hj⟩ := p
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · exact e
  exact False.elim (not_le_of_gt h.2 (hj 1 hj'))

theorem Exit.forces (h : Exit H x z) (p : Inside H x y) : Inside H y z := by
  rcases inside_order h.1 p with c | c
  · rw [← h.last c]
    exact Inside.refl (inside_end h.1)
  exact c

theorem Exit.unique (h : Exit H x z) (p : Exit H x y) : z = y := h.last (p.forces h.1)

theorem Exit.transport (h : Exit H x z) (a : Join H x y) : Exit H y z := by
  obtain ⟨u,hx,hy⟩ := a
  exact ⟨hy.trans (h.forces hx),h.2⟩

theorem early_exit (hx : x ≤ H) (h : ¬ Visible k H x) :
    ∃ z, Exit H x z ∧ x ∈ ancestors z k := by
  unfold Visible at h
  push Not at h
  let P := fun i : ℕ => H < collatzStep^[i] x
  obtain ⟨j,hj,hbad⟩ := h
  have he : ∃ i, P i := ⟨j,hbad⟩
  let l := Nat.find he
  have lb : l ≤ j := Nat.find_min' he hbad
  have hp : H < collatzStep^[l] x := Nat.find_spec he
  have lp : 0 < l := by
    by_contra! h
    have hz : l = 0 := by omega
    rw [hz, Function.iterate_zero_apply] at hp
    omega
  refine ⟨collatzStep^[l-1] x,⟨⟨l-1,rfl,?_⟩,?_⟩,in_ancestors (t:=l-1) (by omega) rfl⟩
  · exact fun i hi => le_of_not_gt (Nat.find_min he (show i < l by omega))
  · have hv : l - 1 + 1 = l := by omega
    have g : H < collatzStep^[l-1+1] x := hv.symm ▸ hp
    rwa [Function.iterate_succ_apply'] at g

/-- At fixed early time, each full component contains a bounded number
of early exits, uniformly in its size, the ceiling and the other arm. -/
theorem early_per_piece (N H k y : ℕ) (hH : N ≤ H) :
    ((piece N H y).filter (fun x => ¬ Visible k H x)).card ≤ 2^(k+1) := by
  let S := (piece N H y).filter (fun x => ¬ Visible k H x)
  have ex (x : ℕ) (h : x ∈ S) : ∃ z, Exit H y z ∧ x ∈ ancestors z k := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨hx,j⟩ := mem_piece.mp a
    obtain ⟨z,e,r⟩ := early_exit ((mem_Icc.mp hx).2.trans hH) b
    exact ⟨z,e.transport j.symm,r⟩
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · change S.card ≤ _
    simp [h]
  obtain ⟨z,hz,_⟩ := ex x hx
  refine (card_le_card (t := ancestors z k) ?_).trans (ancestors_size z k).le
  intro u hu
  obtain ⟨w,hw,p⟩ := ex u hu
  rwa [hz.unique hw]

noncomputable def earlyHeavy (N H k t : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun x => ¬ Visible k H x ∧ Heavy N H t x

/-- Count each original pair, in both orders. -/
theorem early_heavy_bound (N H k t : ℕ) (hH : N ≤ H) :
    (earlyHeavy N H k t).card * t ≤ N * 2^(k+1) := by
  let A := earlyHeavy N H k t
  have bound (y : ℕ) : (A.filter fun x => Join H x y).card ≤ 2^(k+1) := by
    refine le_trans (card_le_card ?_) (early_per_piece N H k y hH)
    intro x hx
    obtain ⟨hx,j⟩ := mem_filter.mp hx
    obtain ⟨m,c,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_piece.mpr ⟨m,j.symm⟩,c⟩
  calc A.card * t = ∑ _x ∈ A, t := by simp
       _ ≤ ∑ x ∈ A, (piece N H x).card :=
         sum_le_sum fun _ hx => (mem_filter.mp hx).2.2
       _ = ∑ y ∈ Icc 1 N, (A.filter fun x => Join H x y).card := by
         simp only [piece,card_filter]
         rw [sum_comm]
       _ ≤ ∑ _y ∈ Icc 1 N, 2^(k+1) := sum_le_sum fun y _ => bound y
       _ = _ := by simp [Nat.card_Icc]

noncomputable def smallLow (N H Y t : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun x => Low H Y x ∧ ¬ Heavy N H t x

theorem small_low_bound (N H Y t : ℕ) :
    (smallLow N H Y t).card ≤ (Y+1)*t := by
  let f := fun z => if (piece N H z).card < t then piece N H z else ∅
  have sub : smallLow N H Y t ⊆ (range (Y+1)).biUnion f := by
    intro x hx
    obtain ⟨m,⟨z,hz,j⟩,c⟩ := mem_filter.mp hx
    have hl := lt_of_not_ge (show ¬ t ≤ (piece N H x).card from c)
    rw [piece_eq (joins j)] at hl
    exact mem_biUnion.mpr ⟨z,mem_range.mpr (by omega),by
      simp only [f,ite_eq_left hl]
      exact mem_piece.mpr ⟨m,(joins j).symm⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ range (Y+1), (f z).card ≤ ∑ _z ∈ range (Y+1), t := by
         refine sum_le_sum fun z _ => ?_
         dsimp [f]
         split
         · omega
         · simp
       _ = _ := by simp

end CollatzConjecture.Ceiling

/-!
# Discarding the arbitrary search over higher ceilings

The forward implication in the first-exit criterion can be made uniform
over all H ≥ N. We prove it by counting original starts in each column.
The reverse implication reuses the timed mass theorem without change.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H Y x y : ℕ}

/-- A finite judgement still pending at H despite its eventual truth. -/
def Pending (H x : ℕ) : Prop :=
  (Bounded x ∧ ¬ Stays H x) ∨ (One x ∧ ¬ Inside H x 1)

theorem Low.not_pending (hx : Low H Y x) (q : Resolved Y H) : ¬ Pending H x := by
  rintro (⟨b,h⟩|⟨o,h⟩)
  · exact h ((hx.stays q).mpr b)
  · exact h ((hx.one q).mpr o)

/-- Each column contains o(N) pending rows uniformly, including the
column of a vertex well above the initial sample. -/
theorem pending_columns (ε : ℝ) (hε : 0 < ε) : ∃ B, ∀ N ≥ B, ∀ H ≥ N, ∀ y : ℕ,
    (((piece N H y).filter (Pending H)).card : ℝ) < ε*N := by
  obtain ⟨J,Y,B,h⟩ := uniform_core (ε/2) (half_pos hε)
  obtain ⟨M,hM⟩ := exists_nat_gt ((2:ℝ)^(J+1) / (ε/2))
  refine ⟨max B M, fun N hN H hH y => ?_⟩
  obtain ⟨E,_,he,q⟩ := h N ((le_max_left ..).trans hN)
  obtain ⟨r,g⟩ := q H hH
  have sm : (2:ℝ)^(J+1) < N*(ε/2) := by
    exact (div_lt_iff₀ (half_pos hε)).mp
      (hM.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hN)))
  have sub : (piece N H y).filter (Pending H) ⊆
      E ∪ (piece N H y).filter (fun x => ¬ Visible J H x) := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_filter.mp hx
    by_cases c : x ∈ E
    · exact mem_union_left _ c
    exact mem_union_right _ (mem_filter.mpr ⟨p,fun hv =>
      (g J le_rfl _ (mem_piece.mp p).1 c hv).not_pending r hp⟩)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (early_per_piece N H J y hH) E.card))
  have hr : (((piece N H y).filter (Pending H)).card : ℝ) ≤ E.card + (2:ℝ)^(J+1) :=
    by exact_mod_cast hc
  linarith

noncomputable def pendingPairs (N H : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => Join H p.2 p.1 ∧ Pending H p.1

theorem pending_small (ε : ℝ) (hε : 0 < ε) : ∃ B, ∀ N ≥ B, ∀ H ≥ N,
    ((pendingPairs N H).card : ℝ) < ε*(N:ℝ)^2 := by
  obtain ⟨B,h⟩ := pending_columns ε hε
  refine ⟨B+1, fun N hN H hH => ?_⟩
  have hn : 1 ≤ N := by omega
  have e : (pendingPairs N H).card = ∑ y ∈ Icc 1 N, ((piece N H y).filter (Pending H)).card := by
    simp only [pendingPairs, piece, filter_filter, card_filter, Finset.sum_product]
    rw [sum_comm]
  rw [e,Nat.cast_sum]
  calc ∑ y ∈ Icc 1 N, (((piece N H y).filter (Pending H)).card : ℝ) <
        ∑ _y ∈ Icc 1 N, ε*(N:ℝ) := sum_lt_sum_of_nonempty
          (nonempty_Icc.mpr hn) (fun y _ => h N (by omega) H hH y)
       _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp; ring

theorem short_subset (h : NoDivergentOrbit) (N H : ℕ) :
    shortExitPairs N H ⊆ pendingPairs N H := by
  rintro ⟨x,y⟩ hxy
  obtain ⟨hm, _, _, t, z, hz, ⟨i,_,hi,ai⟩, j,_,hj,aj⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp hy
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx1,hx2.le⟩,mem_Icc.mpr ⟨hy1,hy2.le⟩⟩,
    ⟨z,⟨t+j,hj,aj⟩,t+i,hi,ai⟩,Or.inl ⟨h _ hx1,?_⟩⟩
  intro st
  have q := st (t+i+1)
  change collatzStep^[t+i+1] x ≤ H at q
  rw [Function.iterate_succ_apply',hi] at q
  exact hz.not_ge q

/-- Strengthening of the original cofinal first-exit criterion. -/
theorem noDivergentOrbit_iff_uniform_short :
    NoDivergentOrbit ↔ ∀ ε : ℝ, 0 < ε → ∃ B, ∀ N ≥ B, ∀ H ≥ N,
      ((shortExitPairs N H).card : ℝ) < ε * (N : ℝ)^2 := by
  constructor
  · intro hb ε hε
    obtain ⟨B,h⟩ := pending_small ε hε
    exact ⟨B,fun N hN H hH => lt_of_le_of_lt (by exact_mod_cast card_le_card (short_subset hb N H))
      (h N hN H hH)⟩
  · intro h
    apply noDivergentOrbit_iff_short_first_exits.mpr
    intro ε hε r
    obtain ⟨B,hB⟩ := h ε hε
    exact ⟨max B r,le_max_right ..,_,le_rfl,hB _ (le_max_left ..) _ le_rfl⟩

/-- Just the graph on the integers up to the sample bound. -/
theorem noDivergentOrbit_iff_diagonal_short :
    NoDivergentOrbit ↔ ∀ ε : ℝ, 0 < ε → ∃ B, ∀ N ≥ B,
      ((shortExitPairs N N).card : ℝ) < ε * (N : ℝ)^2 := by
  constructor
  · intro hb ε hε
    obtain ⟨B,h⟩ := noDivergentOrbit_iff_uniform_short.mp hb ε hε
    exact ⟨B,fun N hN => h N hN N le_rfl⟩
  · intro h
    apply noDivergentOrbit_iff_short_first_exits.mpr
    intro ε hε r
    obtain ⟨B,hB⟩ := h ε hε
    exact ⟨max B r,le_max_right ..,_,le_rfl,hB _ (le_max_left ..)⟩

end CollatzConjecture.Ceiling

/-!
# The four-start statistic at the sample height itself

The two meetings may use independent clocks. The original structural
test allowed the sample and a later height to be chosen together.
Here every sufficiently large sample works with every height above it
under the conjecture. One bad orbit rules out even a subsequence.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H x y a : ℕ}

noncomputable def square (N : ℕ) := (Icc 1 N) ×ˢ (Icc 1 N)

noncomputable def separated (N H : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (square N ×ˢ square N).filter fun p =>
    Join H p.1.1 p.1.2 ∧ Join H p.2.1 p.2.2 ∧ ¬ Join H p.1.1 p.2.1

theorem pending_covers (h : ∀ x : ℕ, 0 < x → One x) (N H : ℕ) :
    separated N H ⊆ pendingPairs N H ×ˢ square N ∪ square N ×ˢ pendingPairs N H := by
  rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hp
  obtain ⟨s,j,k,c⟩ := mem_filter.mp hp
  obtain ⟨s1,s2⟩ := mem_product.mp s
  have hx : One x := h x (mem_Icc.mp (mem_product.mp s1).1).1
  have hy : One y := h y (mem_Icc.mp (mem_product.mp s2).1).1
  by_cases a : Inside H x 1
  · have b : ¬ Inside H y 1 := fun q => c ⟨1,a,q⟩
    exact mem_union_right _ (mem_product.mpr ⟨s1,mem_filter.mpr ⟨s2,k.symm,Or.inr ⟨hy,b⟩⟩⟩)
  exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨s1,j.symm,Or.inr ⟨hx,a⟩⟩,s2⟩)

theorem separated_uniform (h : ∀ x : ℕ, 0 < x → One x) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N, ((separated N H).card:ℝ) < ε*(N:ℝ)^4 := by
  obtain ⟨B,hB⟩ := pending_small (ε/2) (half_pos he)
  refine ⟨B+1,fun N hN H hH => ?_⟩
  have v := (card_le_card (pending_covers h N H)).trans (card_union_le _ _)
  have ss : (square N).card = N^2 := by simp [square,Nat.card_Icc,pow_two]
  rw [card_product,card_product,ss] at v
  have hp := hB N (by omega) H hH
  have pl : 0 < (N:ℝ)^2 := by
    have : 0 < N := by omega
    positivity
  calc ((separated N H).card:ℝ) ≤ ((pendingPairs N H).card:ℝ)*N^2 +
           (N:ℝ)^2*(pendingPairs N H).card := by exact_mod_cast v
       _ < (ε/2*N^2)*N^2 + (N:ℝ)^2*(ε/2*N^2) :=
         add_lt_add (mul_lt_mul_of_pos_right hp pl) (mul_lt_mul_of_pos_left hp pl)
       _ = _ := by ring

theorem anchor_group (ha : 0 < a) (hu : ¬3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N ≥ B, ∃ S : Finset ℕ,
      c*N ≤ (S.card:ℝ) ∧ S ⊆ Icc 1 N ∧ ∀ x ∈ S, Inside N x a := by
  obtain ⟨c,p,B,h⟩ := finite_height_odd_clock ha hu
  refine ⟨c,p,B,fun N hN => ?_⟩
  obtain ⟨S,hs,g⟩ := h N hN
  refine ⟨S,hs,fun x hx => mem_Icc.mpr ⟨(g x hx).2.1.pos,(g x hx).1.le⟩,?_⟩
  intro x hx
  obtain ⟨_,_,i,e,_,p⟩ := g x hx
  exact ⟨i,e,p⟩

theorem One.through (q : Join H x y) : One x ↔ One y := by
  obtain ⟨i,j,e⟩ := Same.iff_paths.mp q.same
  change ReachesOne x ↔ ReachesOne y
  rw [← reachesOne_iff_iterate i x,← reachesOne_iff_iterate j y,e]

theorem separated_lower {n : ℕ} (hn : 0 < n) (bad : ¬ One n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N,
      δ*(N:ℝ)^4 ≤ ((separated N H).card : ℝ) := by
  obtain ⟨a,ha,hu,_,hb⟩ := exists_bad_unit_of_not_reachesOne hn bad
  obtain ⟨c,pc,C,hc⟩ := anchor_group ha hu
  obtain ⟨d,pd,D,hd⟩ := anchor_group (by decide : 0 < 1) (by decide)
  refine ⟨c^2*d^2,by positivity,max C D,fun N hN H hH => ?_⟩
  obtain ⟨S,hs,ms,s⟩ := hc N (by omega)
  obtain ⟨T,ht,mt,t⟩ := hd N (by omega)
  have sub : (S ×ˢ S) ×ˢ (T ×ˢ T) ⊆ separated N H := by
    rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hp
    obtain ⟨p,q⟩ := mem_product.mp hp
    obtain ⟨x1,u1⟩ := mem_product.mp p
    obtain ⟨y1,v1⟩ := mem_product.mp q
    have sx := (s x x1).mono hH
    have ty := (t y y1).mono hH
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ms x1,ms u1⟩,
      mem_product.mpr ⟨mt y1,mt v1⟩⟩,⟨a,sx,(s u u1).mono hH⟩,
      ⟨1,ty,(t v v1).mono hH⟩,fun j => ?_⟩
    have ja := (joins sx).symm.trans (j.trans (joins ty))
    exact hb ((One.through ja).mpr ⟨0,rfl⟩)
  have card := card_le_card sub
  rw [card_product,card_product,card_product] at card
  calc c^2*d^2*(N:ℝ)^4 = (c*N)*(c*N)*((d*N)*(d*N)) := by ring
       _ ≤ (S.card:ℝ)*S.card*((T.card:ℝ)*T.card) := by gcongr
       _ ≤ _ := by exact_mod_cast card

/-- A fixed-height version of the original determinant criterion. -/
theorem collatz_iff_diagonal_separated :
    (∀ n : ℕ, n > 0 → ∃ k : ℕ, collatzStep^[k] n = 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B,
        ((separated N N).card:ℝ) < ε*(N:ℝ)^4 := by
  constructor
  · intro h ε he
    obtain ⟨B,q⟩ := separated_uniform h ε he
    exact ⟨B,fun N hN => q N hN N le_rfl⟩
  · intro h n hn
    by_contra b
    obtain ⟨δ,p,C,u⟩ := separated_lower hn b
    obtain ⟨B,v⟩ := h _ p
    exact (v (max C B) (le_max_right ..)).not_ge (u _ (le_max_left ..) _ le_rfl)

end CollatzConjecture.Ceiling

/-!
# One exceptional set for all heights

For the overwhelming majority of starts, the height at which their
component grows large is exactly their own early maximum, clipped below
by the sample height N. The simultaneous assertion needs more than a
bound at each fixed height. We count a column at the last of a finite
list of witness heights.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset TaoDensity
open scoped Classical

variable {N H Y J R t x y z u v : ℕ}

/-- A return between two fixed low vertices, however late, stays inside N. -/
def Returns (Y N : ℕ) : Prop :=
  ∀ a ≤ Y, ∀ i : ℕ, collatzStep^[i] a ≤ Y → ∀ j ≤ i, collatzStep^[j] a ≤ N

theorem finite_returns (Y : ℕ) : ∃ B, ∀ N ≥ B, Returns Y N := by
  have one (a : ℕ) : ∃ B, a ≤ Y → ∀ i : ℕ, collatzStep^[i] a ≤ Y →
      ∀ j ≤ i, collatzStep^[j] a ≤ B := by
    by_cases ha : a ≤ Y
    · by_cases h : HasBoundedOrbit a
      · obtain ⟨B,hB⟩ := h
        exact ⟨B,fun _ _ _ j _ => hB j⟩
      have u := (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).mpr h
      obtain ⟨m,_,hm⟩ := exists_last_visit_of_unbounded ha u
      refine ⟨(range (m+1)).sup (fun j => collatzStep^[j] a),fun _ i hi j hj => ?_⟩
      have e : i ≤ m := le_of_not_gt fun g => hi.not_gt (hm i g)
      exact le_sup (f := fun l => collatzStep^[l] a) (mem_range.mpr (by omega))
    exact ⟨0,fun h => (ha h).elim⟩
  choose b hb using one
  exact ⟨(range (Y+1)).sup b,fun N hN a ha i hi j hj => (hb a ha i hi j hj).trans
    ((le_sup (s:=range (Y+1)) (f:=b) (mem_range.mpr (by omega))).trans hN)⟩

theorem Returns.mono (h : Returns Y N) (hle : N ≤ H) : Returns Y H :=
  fun a ha i hi j hj => (h a ha i hi j hj).trans hle

theorem descent_floor (x i : ℕ) : x ≤ 2^i * collatzStep^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    let w := collatzStep^[i] x
    have e : w ≤ 2 * collatzStep w := by
      rcases Nat.even_or_odd w with ⟨q,hq⟩ | ho
      · rw [collatzStep,ite_eq_left (show Even w from ⟨q,hq⟩)]
        omega
      · rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        omega
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ e)

def Regular (R Y J x : ℕ) : Prop := Descent 2 R Y x ∧ 2^J * Y < x

/-- An early exit of a regular start leads back to a low vertex.
It cannot have been reached from any low vertex inside the graph. -/
theorem Regular.no_attachment (g : Regular R Y J x) (h : Returns Y H)
    (hx : x ≤ H) (hv : ¬ Visible J H x) :
    ∀ a ≤ Y, ¬ Join H x a := by
  obtain ⟨⟨t,ht,_⟩,hbig⟩ := g
  obtain ⟨m,hm⟩ := T_iter_collatz x t
  have hsmall : collatzStep^[m] x ≤ Y := hm.le.trans ht
  have hmJ : J < m := by
    by_contra! h
    exact hbig.not_ge ((descent_floor x m).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) hsmall))
  have e := early_exit hx hv
  obtain ⟨z,hz,_⟩ := e
  intro a ha hj
  obtain ⟨b,hb,bs⟩ := hz.1
  obtain ⟨l,hl,_⟩ := (hz.transport hj).1
  have overflow : H < collatzStep z := hz.2
  have bJ : b < J := by
    by_contra! f
    exact hv fun i hi => bs i (hi.trans f)
  have he : collatzStep^[m-b+l] a = collatzStep^[m] x := by
    rw [Function.iterate_add_apply, hl, ← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have q := h a ha _ (he.le.trans hsmall) (l+1) (by omega)
  rw [Function.iterate_succ_apply',hl] at q
  exact overflow.not_ge q

/-- A maximum of finitely many witnesses. It retains a real witness
at the maximum, so a condition can be read at that exact height. -/
theorem top_witness {A : Finset ℕ} (hne : A.Nonempty) (P : ℕ → ℕ → Prop)
    (hp : ∀ x ∈ A, ∃ H, P x H) :
    ∃ H, (∃ x ∈ A, P x H) ∧ ∀ u ∈ A, ∃ h ≤ H, P u h := by
  have ex (x : ℕ) : ∃ H, x ∈ A → P x H := by
    by_cases h : x ∈ A
    · obtain ⟨m,hm⟩ := hp x h
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using ex
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup A hne f
  refine ⟨A.sup f, ⟨v,hv,by rw [he]; exact hf v hv⟩,?_⟩
  exact fun u hu => ⟨f u,le_sup hu,hf u hu⟩

/-- Across *all* heights, a fixed column has only boundedly many
regular rows attached before their own visible prefix fits. -/
theorem early_union_column (N R Y J y : ℕ) (hr : Returns Y N) (hj : 2*R ≤ J) :
    ((Icc 1 N).filter (fun x => Regular R Y J x ∧
      ∃ H ≥ N, Join H x y ∧ ¬ Visible J H x)).card ≤ 2^(J+1) := by
  let A := (Icc 1 N).filter (fun x => Regular R Y J x ∧
      ∃ H ≥ N, Join H x y ∧ ¬ Visible J H x)
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨H,⟨x,hx,hH,hxy,hv⟩,ht⟩ := top_witness h
    (fun u K => N ≤ K ∧ Join K u y ∧ ¬ Visible J K u) (fun u hu => (mem_filter.mp hu).2.2)
  obtain ⟨mx,gx,_⟩ := mem_filter.mp hx
  have n := gx.no_attachment (hr.mono hH) ((mem_Icc.mp mx).2.trans hH) hv
  refine (card_le_card ?_).trans (early_per_piece N H J y hH)
  intro w hw
  obtain ⟨mw,gw,_⟩ := mem_filter.mp hw
  obtain ⟨l,hl,_,p,_⟩ := ht w hw
  have j := p.mono hl
  refine mem_filter.mpr ⟨mem_piece.mpr ⟨mw,j.symm⟩,fun v => ?_⟩
  obtain ⟨a,ha,pa⟩ := gw.1.small hj v
  exact n a ha (hxy.trans (j.symm.trans (joins pa)))

noncomputable def everEarly (N R Y J t : ℕ) :=
  (Icc 1 N).filter fun x => Regular R Y J x ∧
    ∃ H ≥ N, ¬ Visible J H x ∧ Heavy N H t x

theorem everEarly_bound (N R Y J t : ℕ) (hr : Returns Y N) (hj : 2*R ≤ J) :
    (everEarly N R Y J t).card * t ≤ N * 2^(J+1) := by
  let A := everEarly N R Y J t
  let P (x y : ℕ) := ∃ H ≥ N, Join H x y ∧ ¬ Visible J H x
  have row (x : ℕ) (hx : x ∈ A) : t ≤ ((Icc 1 N).filter (P x)).card := by
    obtain ⟨_,_,H,hH,hv,hh⟩ := mem_filter.mp hx
    apply (show t ≤ (piece N H x).card from hh).trans
    apply card_le_card
    intro w hw
    obtain ⟨m,j⟩ := mem_piece.mp hw
    exact mem_filter.mpr ⟨m,H,hH,j,hv⟩
  have col (y : ℕ) : (A.filter fun x => P x y).card ≤ 2^(J+1) := by
    refine (card_le_card ?_).trans (early_union_column N R Y J y hr hj)
    intro x hx
    obtain ⟨hx,p⟩ := mem_filter.mp hx
    obtain ⟨m,g,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,g,p⟩
  calc A.card * t = ∑ _x ∈ A, t := by simp
       _ ≤ ∑ x ∈ A, ((Icc 1 N).filter (P x)).card := sum_le_sum row
       _ = ∑ y ∈ Icc 1 N, (A.filter fun x => P x y).card := by
         simp only [card_filter]
         rw [sum_comm]
       _ ≤ ∑ _y ∈ Icc 1 N, 2^(J+1) := sum_le_sum fun y _ => col y
       _ = _ := by simp [Nat.card_Icc]

noncomputable def everSmall (N Y t : ℕ) :=
  (Icc 1 N).filter fun x => ∃ H ≥ N, Low H Y x ∧ ¬ Heavy N H t x

theorem everSmall_bound (N Y t : ℕ) :
    (everSmall N Y t).card ≤ (Y+1)*t := by
  let A (a : ℕ) := (Icc 1 N).filter fun x =>
    ∃ H ≥ N, Join H a x ∧ (piece N H a).card < t
  have sub : everSmall N Y t ⊆ (range (Y+1)).biUnion A := by
    intro x hx
    obtain ⟨m,H,hH,⟨a,ha,q⟩,c⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_filter.mpr ⟨m,H,hH,(joins q).symm,?_⟩⟩
    rw [← piece_eq (joins q)]
    exact lt_of_not_ge c
  have bound (a : ℕ) : (A a).card ≤ t := by
    rcases (A a).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨H,⟨_,_,_,_,ht⟩,hw⟩ := top_witness h
      (fun x H => N ≤ H ∧ Join H a x ∧ (piece N H a).card < t)
      (fun _ hx => (mem_filter.mp hx).2)
    refine (card_le_card (t:=piece N H a) ?_).trans ht.le
    intro x hx
    obtain ⟨h,hH,_,p,_⟩ := hw _ hx
    exact mem_piece.mpr ⟨(mem_filter.mp hx).1,p.mono hH⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (s:=range (Y+1)) (g:=fun _ => t) fun a _ => bound a).trans
    (by simp)

end CollatzConjecture.Ceiling

/-!
# The threshold for membership in a large component

For every allowed exceptional fraction one can choose a fixed number of
ordinary steps. Outside the exceptional set, for all ceilings H ≥ N and
all thresholds L ≤ t ≤ N/L simultaneously, a row is in a component of
size at least t precisely when its own initial path fits under H.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H R J Y L t x y : ℕ}

noncomputable def peak (N J x : ℕ) : ℕ :=
  max N ((range (J+1)).sup fun i => collatzStep^[i] x)

theorem peak_le (h : N ≤ H) : peak N J x ≤ H ↔ Visible J H x := by
  simp only [peak,max_le_iff,Finset.sup_le_iff,mem_range,Nat.lt_succ_iff,Visible]
  exact and_iff_right h

structure ExactRows (N J L Y : ℕ) (E : Finset ℕ) : Prop where
  resolved : ∀ H ≥ N, Resolved Y H
  rises : ∀ x ∈ Icc 1 N, x ∉ E → ∀ H ≥ N, ∀ t, L ≤ t → t*L ≤ N →
    (Heavy N H t x ↔ peak N J x ≤ H)
  lands : ∀ x ∈ Icc 1 N, x ∉ E → ∀ H ≥ N, Visible J H x → Low H Y x

noncomputable def removeRows (N R Y J L : ℕ) : Finset ℕ :=
  ((Icc 1 N).filter fun x => ¬ Descent 2 R Y x) ∪ Icc 1 (2^J * Y) ∪
    everEarly N R Y J L ∪ everSmall N Y (N/L)

theorem exact_remove {E : Finset ℕ} (hj : 2*R ≤ J) (hl : 0 < L)
    (hq : ∀ H ≥ N, Resolved Y H)
    (he : ∀ x ∈ Icc 1 N, x ∉ E → x ∉ removeRows N R Y J L) :
    ExactRows N J L Y E := by
  have good (x : ℕ) (m : x ∈ Icc 1 N) (hx : x ∉ E) :
      Regular R Y J x ∧ x ∉ everEarly N R Y J L ∧ x ∉ everSmall N Y (N/L) := by
    have q := he x m hx
    simp only [removeRows,mem_union,mem_filter,m,mem_Icc,not_or,not_and,not_not] at q
    have a := (mem_Icc.mp m).1
    exact ⟨⟨by tauto,by have := q.1.1.2 a; omega⟩,q.1.2,q.2⟩
  refine ⟨hq,?_,fun x m hx H _ v => (good x m hx).1.1.small hj v⟩
  intro x m hx H hH t lt' ht
  obtain ⟨g,f,b⟩ := good x m hx
  rw [peak_le hH]
  constructor
  · intro heavy
    by_contra hv
    exact f (mem_filter.mpr ⟨m,g,H,hH,hv,lt'.trans heavy⟩)
  · intro hv
    have lo := g.1.small hj hv
    have h : Heavy N H (N/L) x := by
      by_contra hh
      exact b (mem_filter.mpr ⟨m,H,hH,lo,hh⟩)
    exact (Nat.le_div_iff_mul_le hl |>.mpr ht).trans h

lemma scale_up (a : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n ≥ B, (a : ℝ) ≤ δ*n := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((a:ℝ)/δ)
  refine ⟨B+1,by omega,fun n hn => ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hd).mp (hB.trans_le (Nat.cast_le.mpr (by omega : B ≤ n)))).le

lemma discarded_size {δ : ℝ}
    (hd : 0 < δ) (hl : 0 < L)
    (hr : Returns Y N) (hj : 2*R ≤ J)
    (bad : (((Icc 1 N).filter fun x => ¬ Descent 2 R Y x).card : ℝ) ≤ δ*N)
    (base : ((2^J*Y : ℕ):ℝ) ≤ δ*N)
    (e : ((2^(J+1) : ℕ):ℝ) ≤ δ*L)
    (s : ((Y+1 : ℕ):ℝ) ≤ δ*L) :
    ((removeRows N R Y J L).card : ℝ) ≤ 4*δ*N := by
  have c1 : ((Icc 1 (2^J*Y)).card : ℝ) ≤ δ*N := by simpa [Nat.card_Icc] using base
  have c2 : ((everEarly N R Y J L).card : ℝ) ≤ δ*N := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < L by exact_mod_cast hl)
    calc _ ≤ (N:ℝ) * ((2^(J+1) : ℕ):ℝ) := by exact_mod_cast everEarly_bound N R Y J L hr hj
         _ ≤ (N:ℝ)*(δ*L) := mul_le_mul_of_nonneg_left e (by positivity)
         _ = _ := by ring
  have c3 : ((everSmall N Y (N/L)).card : ℝ) ≤ δ*N := by
    have div : ((N/L : ℕ):ℝ)*L ≤ N := by exact_mod_cast Nat.div_mul_le_self N L
    calc _ ≤ ((Y+1 : ℕ):ℝ)*((N/L : ℕ):ℝ) := by exact_mod_cast everSmall_bound N Y (N/L)
         _ ≤ δ*L*((N/L : ℕ):ℝ) := mul_le_mul_of_nonneg_right s (by positivity)
         _ = δ*(((N/L : ℕ):ℝ)*L) := by ring
         _ ≤ δ*N := mul_le_mul_of_nonneg_left div hd.le
  let A := (Icc 1 N).filter fun x => ¬ Descent 2 R Y x
  let B := Icc 1 (2^J * Y)
  let C := everEarly N R Y J L
  let D := everSmall N Y (N/L)
  have sub : (removeRows N R Y J L).card ≤ A.card + B.card + C.card + D.card := by
    have q := card_union_le A B
    have r := card_union_le (A ∪ B) C
    have v := card_union_le (A ∪ B ∪ C) D
    change (A ∪ B ∪ C ∪ D).card ≤ _
    omega
  calc _ ≤ (A.card:ℝ) + B.card + C.card + D.card := by exact_mod_cast sub
       _ ≤ δ*N + δ*N + δ*N + δ*N := add_le_add (add_le_add (add_le_add bad c1) c2) c3
       _ = _ := by ring

/-- All the quantifiers after the exceptional set are simultaneous.
A threshold can be chosen after the entire graph has been seen. -/
theorem simultaneous_heights (ε : ℝ) (hε : 0 < ε) : ∃ J₀ Y : ℕ, ∀ J ≥ J₀,
    ∃ L B : ℕ, 0 < L ∧ ∀ N ≥ B, ∃ E : Finset ℕ,
      E ⊆ Icc 1 N ∧ (E.card : ℝ) ≤ ε*N ∧ ExactRows N J L Y E := by
  let δ := ε/4
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,Y,d⟩ := delayed_descent δ hd
  obtain ⟨A,r⟩ := finite_returns Y
  obtain ⟨B,q⟩ := finite_decisions Y
  refine ⟨2*R,Y,fun J hJ => ?_⟩
  obtain ⟨C,_,base⟩ := scale_up (2^J*Y) hd
  obtain ⟨L₁,h₁,e⟩ := scale_up (2^(J+1)) hd
  obtain ⟨L₂,_,s⟩ := scale_up (Y+1) hd
  let L := max L₁ L₂
  have hl : 0 < L := h₁.trans_le (le_max_left ..)
  refine ⟨L,max A (max B C),hl,fun N hN => ?_⟩
  obtain ⟨hA,hB,hC⟩ := (show A ≤ N ∧ B ≤ N ∧ C ≤ N by simpa only [max_le_iff] using hN)
  let F := removeRows N R Y J L
  have hcard := discarded_size hd hl (r _ hA) hJ (d _ le_rfl N)
    (base _ hC) (e _ (le_max_left ..)) (s _ (le_max_right ..))
  refine ⟨Icc 1 N ∩ F,inter_subset_left,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
      (hcard.trans (le_of_eq (by dsimp [δ]; ring)))
  · apply exact_remove hJ hl
    · intro H hH
      obtain ⟨p,b,o⟩ := q H (hB.trans hH)
      exact ⟨p,b,o⟩
    exact fun _ m h c => h (mem_inter.mpr ⟨m,c⟩)

variable {E : Finset ℕ}

theorem ExactRows.low (q : ExactRows N J L Y E) (m : x ∈ Icc 1 N)
    (he : x ∉ E) (hH : N ≤ H) (hL : L ≤ t) (ht : t*L ≤ N) (hh : Heavy N H t x) :
    Low H Y x :=
  q.lands x m he H hH ((peak_le hH).mp ((q.rises x m he H hH t hL ht).mp hh))

theorem ExactRows.labels (q : ExactRows N J L Y E) (m : x ∈ Icc 1 N)
    (he : x ∉ E) (hH : N ≤ H) (hL : L ≤ t) (ht : t*L ≤ N) (hh : Heavy N H t x) :
    (Stays H x ↔ Bounded x) ∧ (Inside H x 1 ↔ One x) := by
  have l := q.low m he hH hL ht hh
  exact ⟨l.stays (q.resolved H hH),l.one (q.resolved H hH)⟩

theorem ExactRows.pair (q : ExactRows N J L Y E) (a : x ∈ Icc 1 N) (b : y ∈ Icc 1 N)
    (ax : x ∉ E) (by' : y ∉ E) (hH : N ≤ H) (hL : L ≤ t) (ht : t*L ≤ N)
    (hx : Heavy N H t x) (hy : Heavy N H t y) : Join H x y ↔ Same x y :=
  (q.low a ax hH hL ht hx).compare (q.low b by' hH hL ht hy) (q.resolved H hH)

end CollatzConjecture.Ceiling

/-!
# The entire agreement matrix, simultaneously in every larger graph

Two exceptional rows cost at most twice their fraction in the matrix.
The union of all meetings in small components costs at most L entries
per row, even when the height can be chosen separately for each pair.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H J L Y x y : ℕ} {E : Finset ℕ}

noncomputable def thin (N L x : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun y => ∃ H ≥ N, Join H x y ∧ ¬ Heavy N H L x

theorem thin_bound (N L x : ℕ) : (thin N L x).card ≤ L := by
  rcases (thin N L x).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨H,⟨_,_,_,_,ht⟩,hw⟩ := top_witness h
    (fun y H => N ≤ H ∧ Join H x y ∧ ¬ Heavy N H L x)
    (fun _ hx => (mem_filter.mp hx).2)
  refine (card_le_card (t:=piece N H x) ?_).trans (lt_of_not_ge ht).le
  intro u hu
  obtain ⟨h,hH,_,p,_⟩ := hw _ hu
  exact mem_piece.mpr ⟨(mem_filter.mp hu).1,p.mono hH⟩

/-- After deleting the few exceptions, the first possible common
height is just the larger of the two early maxima, clipped below by N. -/
theorem ExactRows.meeting (q : ExactRows N J L Y E) (hL : L*L ≤ N)
    (a : x ∈ Icc 1 N) (b : y ∈ Icc 1 N) (ax : x ∉ E) (ay : y ∉ E) (small : y ∉ thin N L x)
    (hH : N ≤ H) : Join H x y ↔
      Same x y ∧ max (peak N J x) (peak N J y) ≤ H := by
  rw [max_le_iff]
  have px := q.rises _ a ax H hH L le_rfl hL
  have py := q.rises _ b ay H hH L le_rfl hL
  refine ⟨fun h => ?_,fun ⟨g,i,j⟩ => (q.pair a b ax ay hH le_rfl hL (px.mpr i) (py.mpr j)).mpr g⟩
  have hx : Heavy N H L x := by
    by_contra c
    exact small (mem_filter.mpr ⟨b,H,hH,h,c⟩)
  have hy : Heavy N H L y := by unfold Heavy at hx ⊢; rwa [← piece_eq h]
  exact ⟨h.same,px.mp hx,py.mp hy⟩

theorem stays_of_one (h : Inside H x 1) (hH : 4 ≤ H) : Stays H x := by
  obtain ⟨i,e,p⟩ := h
  intro t
  rcases le_or_gt t i with ht | ht
  · exact p t ht
  have q : collatzStep^[t] x = collatzStep^[t-i] 1 := by
    rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel ht.le]
  rw [q]
  rcases iterate_one_mem (t-i) with h | h | h <;> omega

theorem ExactRows.terminals (q : ExactRows N J L Y E)
    (a : x ∈ Icc 1 N) (ax : x ∉ E) (hN : 4 ≤ N) (hH : N ≤ H) :
    (Stays H x ↔ Bounded x ∧ peak N J x ≤ H) ∧
    (Inside H x 1 ↔ One x ∧ peak N J x ≤ H) := by
  have p : Stays H x → peak N J x ≤ H :=
    fun h => (peak_le hH).mpr fun i _ => h i
  have low (h : peak N J x ≤ H) := q.lands _ a ax _ hH ((peak_le hH).mp h)
  have r := q.resolved _ hH
  exact ⟨⟨fun h => ⟨⟨H,h⟩,p h⟩,fun ⟨b,h⟩ => ((low h).stays r).mpr b⟩,
    ⟨fun h => ⟨by obtain ⟨i,e,_⟩ := h; exact ⟨i,e⟩,p (stays_of_one h (hN.trans hH))⟩,
    fun ⟨o,h⟩ => ((low h).one r).mpr o⟩⟩

def Mismatch (N J x y : ℕ) : Prop :=
  ∃ H ≥ N, ¬ (Join H x y ↔ Same x y ∧ max (peak N J x) (peak N J y) ≤ H)

noncomputable def mistakes (N J : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => Mismatch N J p.1 p.2

lemma ExactRows.mistake_bound (q : ExactRows N J L Y E) (hL : L*L ≤ N) :
    (mistakes N J).card ≤ 2*E.card*N + N*L := by
  let I := Icc 1 N
  let T := (I ×ˢ I).filter fun p => p.2 ∈ thin N L p.1
  have sub : mistakes N J ⊆ E ×ˢ I ∪ I ×ˢ E ∪ T := by
    rintro ⟨x,y⟩ h
    obtain ⟨p,H,hH,c⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp p
    by_cases ax : x ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ax,b⟩))
    by_cases ay : y ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨a,ay⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨p,?_⟩)
    by_contra h0
    exact c (q.meeting hL a b ax ay h0 hH)
  have ic : I.card = N := by simp [I,Nat.card_Icc]
  have tc : T.card ≤ N*L := by
    calc T.card = ∑ x ∈ I, (I.filter fun y => y ∈ thin N L x).card := by
           simp only [T,card_filter,sum_product]
         _ ≤ ∑ _x ∈ I, L := by
           exact sum_le_sum fun x _ => (card_le_card fun _ h => (mem_filter.mp h).2).trans
             (thin_bound N L x)
         _ = _ := by simp [ic]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ tc))
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_product,ic]
  exact le_of_eq (by ring)

/-- One set of exceptional ordered pairs works over the entire height
filtration. The location of the supremum is inside the pair count. -/
theorem matrix_filtration (ε : ℝ) (he : 0 < ε) : ∃ J₀ : ℕ, ∀ J ≥ J₀,
    ∃ B, ∀ N ≥ B, ((mistakes N J).card : ℝ) ≤ ε*(N:ℝ)^2 := by
  obtain ⟨j,Y,h⟩ := simultaneous_heights (ε/4) (by positivity)
  refine ⟨j,fun J hJ => ?_⟩
  obtain ⟨L,B,_,g⟩ := h J hJ
  obtain ⟨M,_,u⟩ := scale_up L (half_pos he)
  refine ⟨max B (max (L*L) M),fun N hN => ?_⟩
  obtain ⟨b,l,m⟩ := (show B ≤ N ∧ L*L ≤ N ∧ M ≤ N by simpa only [max_le_iff] using hN)
  obtain ⟨E,_,hc,q⟩ := g N b
  have st : ((mistakes N J).card : ℝ) ≤ 2*E.card*N+(N:ℝ)*L := by
    exact_mod_cast q.mistake_bound l
  exact st.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg N))
    (mul_le_mul_of_nonneg_left (u N m) (Nat.cast_nonneg N))) (le_of_eq (by ring)))

end CollatzConjecture.Ceiling
