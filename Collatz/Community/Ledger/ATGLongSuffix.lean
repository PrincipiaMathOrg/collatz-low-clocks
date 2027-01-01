import Collatz.Community.Ledger.ATGExitBlock
import Collatz.Ledger.MinimumShortcutScore
import Collatz.Ledger.LastExit

/-!
# A long final segment at one freely chosen clock

Use the actual overlapping cells, with no cap or repeat test. The only
observation is whether some suffix beginning by 27 k has multiplier
larger than B at the common time t ≥ 28 k. Tightness along freely
chosen large scales and clocks suffices for boundedness.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset Filter

def suffixPass (k t B x : ℕ) : Bool :=
  decide (∀ i : Fin (27*k+1), 3^shortcutOddCount (t-i.val) (shortcutStep^[i.val] x)
    ≤ B*2^(t-i.val))

def TightSuffix : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, 0 < B ∧ ∀ M : ℕ, ∃ k t : ℕ, M ≤ k ∧ 28*k ≤ t ∧
    RelativeAt (suffixPass k t B) (2^k) ε

theorem growing_multiplier {a B : ℕ} (ha : 0 < a) (hd : HasUnboundedOrbit a)
    (_hb : 0 < B) : ∃ K : ℕ, ∀ t ≥ K, B*2^t < 3^shortcutOddCount t a := by
  obtain ⟨C,hC⟩ := bddAbove_shortcutEndpointScore_of_unbounded ha hd
  obtain ⟨R,hR⟩ := exists_nat_gt ((B:ℝ)*C)
  have esc : ∀ L, ∃ j, L < shortcutStep^[j] a := by
    intro L
    obtain ⟨y,j,h⟩ := exits_of_unbounded hd L
    obtain ⟨hl,he,_⟩ := (exit_spec _ _ _ _).mp h
    exact ⟨j,by rwa [he]⟩
  obtain ⟨i,_,hi⟩ := exists_last_visit_of_unbounded (le_max_left a R) esc
  refine ⟨i+1,fun t ht => ?_⟩
  have hlarge : (B:ℝ) * C < (shortcutStep^[t] a : ℝ) :=
    hR.trans (by exact_mod_cast (le_max_right a R).trans_lt (hi t ht))
  have hs : shortcutEndpointScore t a ≤ C := hC (Set.mem_range_self t)
  rw [shortcutEndpointScore,div_le_iff₀ (by positivity)] at hs
  have hp : (0:ℝ) < shortcutStep^[t] a := by exact_mod_cast shortcut_pos ha t
  have hh : (B:ℝ)*2^t < 3^shortcutOddCount t a := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg B)
    have hg := mul_lt_mul_of_pos_right hlarge
      (show (0:ℝ) < 3^shortcutOddCount t a by positivity)
    nlinarith only [hs',hg]
  exact_mod_cast hh

theorem mark_suffix {x a u k t B K : ℕ} (ha : 0 < a)
    (hx : 0 < x) (hy : x ≤ 2^(40*u)) (hk : 40*u ≤ k) (hk' : K ≤ k) (ht : 28*k ≤ t)
    (h : ∃ D, 2*D+2 ≤ 5*u ∧ Sheltered a D (500*u) x)
    (hg : ∀ n ≥ K, B*2^n < 3^shortcutOddCount n a) :
    liftBit (2^k) (suffixPass k t B) x = false := by
  obtain ⟨_,_,r,hr,hc,_⟩ := h
  have htime : (2:ℕ)^r ≤ 2^(2*(500*u)+40*u) := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_right _ ha).trans (hc.trans (Nat.mul_le_mul_left _ hy))
  have hr' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp htime
  have hxy : x ≤ 2^k := hy.trans (Nat.pow_le_pow_right (by decide) hk)
  have hhi : 2^k < (2^k+1)*x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hx)
  obtain ⟨_,hl,hu,_⟩ := liftTime_spec (fun _ => false) (fun _ _ _ => rfl) hx hxy hhi rfl
  let i := liftTime (2^k) x
  have hi : i ≤ k := by
    have hpow : (2:ℕ)^i < 2^(k+1) := by
      rw [pow_succ']
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hx) hu
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)
  apply (liftBit_off _ _ _).mpr
  refine ⟨i,hl,hu,?_⟩
  rw [suffixPass,decide_eq_false_iff_not]
  intro hp
  have hh : 3^shortcutOddCount (t-(r+i)) (shortcutStep^[r+i] (2^i*x)) ≤
      B*2^(t-(r+i)) := hp ⟨r+i,by omega⟩
  rw [iterate_add_apply,halve_to,hr] at hh
  exact (not_lt_of_ge hh) (hg _ (by omega))

theorem stay_of_tight_suffix (h : TightSuffix) : NoDivergentOrbit := by
  classical
  intro n hn
  change HasBoundedOrbit n
  by_contra hu
  have hd := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hu
  obtain ⟨i,hi,hthree⟩ := unit_step hn
  obtain ⟨a,ha,⟨r,hr⟩,δ,hδ,u₀,hm⟩ := sheltered_anchor hi hthree
  have ha' : HasUnboundedOrbit a := by
    intro R
    obtain ⟨t,ht⟩ := hasUnboundedOrbit_iterate hd i R
    exact ⟨t+r,by rwa [iterate_add_apply,hr]⟩
  obtain ⟨K,hk,hK⟩ := pick_K (by positivity : 0 < δ / (2:ℝ)^40)
  obtain ⟨B,hB,hb⟩ := h (1 / (4*(K : ℝ)^4)) (by positivity)
  obtain ⟨D,hD⟩ := growing_multiplier ha ha' hB
  obtain ⟨k,t,hk',ht,hs⟩ := hb (40*u₀+K^2+D)
  let u := k/40
  have hk0 : 40*u ≤ k := by dsimp [u]; omega
  have hu' : u₀ ≤ u := by dsimp [u]; omega
  have hk1 : k ≤ 40*u+40 := by dsimp [u]; omega
  have hkg : k < 2^k := Nat.lt_two_pow_self
  have hS : ∀ j ∈ shelteredStarts a u, j < 2^k ∧
      liftBit (2^k) (suffixPass k t B) (j+1) = false := by
    intro j hj
    obtain ⟨hl,he⟩ := mem_filter.mp hj
    have hy := mem_range.mp hl
    exact ⟨hy.trans_le (Nat.pow_le_pow_right (by decide) hk0),
      mark_suffix ha (by omega) hy hk0 (by omega) ht he hD⟩
  have he : δ/(2:ℝ)^40 ≤ ((shelteredStarts a u).card : ℝ) / (↑(2^k : ℕ) : ℝ) := by
    have hc := hm u hu'
    push_cast at hc ⊢
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ δ * (2:ℝ)^(40*u+40) := by gcongr; norm_num
      _ = δ * (2:ℝ)^(40*u) * 2^40 := by rw [pow_add,mul_assoc]
      _ ≤ _ := by gcongr
  refine relative_contradiction hk hK (by omega) _ (liftBit_double _ _) _ hS he ?_
  exact le_trans (by exact_mod_cast liftBit_errors (2^k) (suffixPass k t B)) hs

end CollatzConjecture.ATG.Hankel

/-!
# A square root moment on final parity words

The terminal quantity has genuinely overlapping addresses. The identity
on complete periods does not assert that later bits on the initial X starts
are distributed like the complete period.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

noncomputable def gain (d x : ℕ) : ℝ :=
  Real.sqrt (3 ^ shortcutOddCount d x / 2 ^ d : ℝ)

noncomputable def suffixCost (k t x : ℕ) : ℝ :=
  ∑ i ∈ range (27*k+1), gain (t-i) (shortcutStep^[i] x)

noncomputable def drift : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem drift_pos : 0 < drift := by unfold drift; positivity

theorem drift_lt_one : drift < 1 := by
  unfold drift
  rw [div_lt_iff₀ (by positivity)]
  have h1 : Real.sqrt 3 < 7/4 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have h2 : 7/5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem shortcut_count_end (d x : ℕ) : shortcutOddCount (d+1) x =
    shortcutOddCount d x + if Even (shortcutStep^[d] x) then 0 else 1 := by
  induction d generalizing x with
  | zero => simp [shortcutOddCount]; congr 1
  | succ d ih =>
      rw [shortcutOddCount,ih,iterate_succ_apply]
      conv => rhs; lhs; rw [shortcutOddCount]
      omega

theorem shortcut_count_eq (d x : ℕ) : shortcutOddCount d x = oddCount d x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [shortcut_count_end,oddCount,ih]

theorem gain_nonneg (d x : ℕ) : 0 ≤ gain d x := Real.sqrt_nonneg _

theorem gain_step (d x : ℕ) :
    gain (d+1) x =
      (if Even (shortcutStep^[d] x) then 1 else Real.sqrt 3) *
        gain d x / Real.sqrt 2 := by
  unfold gain
  rw [shortcut_count_end,pow_add,pow_succ,Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity)]
  split <;> simp <;> ring

theorem gain_pair (i d x : ℕ) :
    gain (d+1) (shortcutStep^[i] x) +
    gain (d+1) (shortcutStep^[i] (x+2^(i+d))) =
      2 * drift * gain d (shortcutStep^[i] x) := by
  have hv := (mult_lift i x (2^d)).2
  rw [← pow_add] at hv
  have hp := (mult_lift d (shortcutStep^[i] x) (mult i x))
  rw [hv,mul_comm (mult i x),gain_step,gain_step,hp.2]
  have hc : gain d (shortcutStep^[i] x + 2^d * mult i x) = gain d (shortcutStep^[i] x) := by
    have hc' := hp.1
    rw [mult_eq_count d,mult_eq_count d] at hc'
    have ho := Nat.pow_right_injective (by decide : 2 ≤ 3) hc'
    simp only [gain,shortcut_count_eq,ho]
  rw [hc]
  have he : (mult d (shortcutStep^[i] x) * mult i x) % 2 = 1 := by
    rw [Nat.mul_mod,mult_odd,mult_odd]
  unfold drift
  simp only [Nat.even_iff]
  split_ifs <;> first | omega | ring

theorem gain_period (i d : ℕ) :
    ∑ j ∈ range (2^(i+d)), gain d (shortcutStep^[i] (j+1)) = 2^(i+d) * drift^d := by
  induction d with
  | zero => simp [gain,shortcutOddCount]
  | succ d ih =>
      rw [← add_assoc,pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
      calc
        _ = ∑ j ∈ range (2^(i+d)), 2 * drift * gain d (shortcutStep^[i] (j+1)) := by
          apply sum_congr rfl
          intro j _
          simpa only [show 2^(i+d)+j+1 = j+1+2^(i+d) by omega] using gain_pair i d (j+1)
        _ = _ := by rw [← mul_sum,ih,pow_succ,pow_succ]; ring

theorem suffixCost_nonneg (k t x : ℕ) : 0 ≤ suffixCost k t x :=
  sum_nonneg fun _ _ => gain_nonneg _ _

theorem complete_period_upper {k t : ℕ} (ht : 28*k ≤ t) :
    ∑ j ∈ range (2^t), suffixCost k t (j+1) ≤
      (↑(27*k+1 : ℕ) : ℝ) * (2^t * drift^(t-27*k)) := by
  unfold suffixCost
  rw [sum_comm]
  have he : (↑(27*k+1 : ℕ) : ℝ) * (2^t * drift^(t-27*k)) =
      ∑ _i ∈ range (27*k+1), 2^t * drift^(t-27*k) := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [he]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h := gain_period i (t-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ t)] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one drift_pos.le drift_lt_one.le (by omega)) (by positivity)

end CollatzConjecture.ATG.Hankel

/-!
# The moment on actual matrix addresses

The sum at each cell may be clipped at a scale tending to infinity. It suffices
for the mean of their sum to stay bounded by one fixed constant along
arbitrarily large matrix sizes and clocks.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

noncomputable def tableMoment (k t : ℕ) : ℝ :=
  ∑ p ∈ (range (2^k)) ×ˢ (range (2^k/32)),
    min (k : ℝ) (suffixCost k t (2^k+p.1+p.2))

def BoundedTableMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ k t : ℕ, M ≤ k ∧ 28*k ≤ t ∧
    tableMoment k t ≤ C * (↑(2^k : ℕ) : ℝ) * (↑(2^k/32 : ℕ) : ℝ)

theorem cost_large {k t x b : ℕ} (h : suffixPass k t (b^2) x = false) :
    (b:ℝ) ≤ suffixCost k t x := by
  unfold suffixPass at h
  rw [decide_eq_false_iff_not] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have h' : (b:ℝ)^2 * 2^(t-i.val) <
      (3:ℝ)^shortcutOddCount (t-i.val) (shortcutStep^[i.val] x) := by exact_mod_cast hi
  have hl : (b:ℝ) < gain (t-i.val) (shortcutStep^[i.val] x) := by
    rw [gain,Real.lt_sqrt (by positivity),lt_div_iff₀ (by positivity)]
    exact h'
  exact hl.le.trans (single_le_sum (f := fun j => gain (t-j) (shortcutStep^[j] x))
    (fun _ _ => gain_nonneg _ _) (mem_range.mpr i.isLt))

theorem clipped_cost {k t b : ℕ} (hb : b ≤ k) :
    (b:ℝ) * ((errors (suffixPass k t (b^2)) (2^k)).card : ℝ) ≤ tableMoment k t := by
  let f : ℕ × ℕ → ℝ := fun p => min (k:ℝ) (suffixCost k t (2^k+p.1+p.2))
  calc
    _ = ∑ _p ∈ errors (suffixPass k t (b^2)) (2^k), (b:ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ errors (suffixPass k t (b^2)) (2^k), f p := by
      apply sum_le_sum
      intro p hp
      exact le_min (by exact_mod_cast hb) (cost_large (mem_filter.mp hp).2)
    _ ≤ tableMoment k t := by
      unfold tableMoment
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => le_min (by positivity) (suffixCost_nonneg _ _ _))

theorem tight_of_table_moment (h : BoundedTableMoment) : TightSuffix := by
  obtain ⟨C,hC,h⟩ := h
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (C/ε)
  have hb' : (0:ℝ) < b := (div_pos hC hε).trans hb
  have hc := (div_lt_iff₀ hε).mp hb
  refine ⟨b^2,by exact_mod_cast pow_pos hb' 2,?_⟩
  intro M
  obtain ⟨k,t,hk,ht,hk'⟩ := h (M+b)
  refine ⟨k,t,by omega,ht,?_⟩
  apply le_of_mul_le_mul_left _ hb'
  refine (clipped_cost (t:=t) (by omega : b ≤ k)).trans (hk'.trans ?_)
  rw [← mul_assoc,← mul_assoc]
  gcongr

theorem stay_of_table_moment (h : BoundedTableMoment) : NoDivergentOrbit :=
  stay_of_tight_suffix (tight_of_table_moment h)

end CollatzConjecture.ATG.Hankel
