import Collatz.Community.Ledger.WalletChartBothEscapes
import Collatz.Community.Ledger.PairedDistortion
import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ordinary times from summable reciprocal shortcut heights

A step on an odd input skips the intermediate 3x+1 in shortcut time.
The finite inequality below charges that point to the same visit as x.
It applies also to lower-interval indicators, so the resulting ordinary
density inequality uses the original two shortcut tails.
-/

namespace CollatzConjecture.PairedOrdinary
noncomputable section
open Finset Function Filter Topology

private theorem step_extra {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hd : ∀ x, 0 < x → f (3*x+1) ≤ f x) {x : ℕ} (hx : 0<x) (N : ℕ) :
    ∑ i ∈ range N, f (collatzStep^[i] (collatzStep x)) ≤
      (∑ i ∈ range N, f (collatzStep^[i] (shortcutStep x))) + f x := by
  by_cases e : Even x
  · rw [show collatzStep x = shortcutStep x by simp [collatzStep,shortcutStep,e]]
    exact le_add_of_nonneg_right (hf _)
  have a : collatzStep x = 3*x+1 := by simp [collatzStep,e]
  have b : collatzStep (3*x+1) = shortcutStep x := by
    have h : Even (3*x+1) := by rw [Nat.even_iff] at *; omega
    simp [collatzStep,shortcutStep,h,e]
  rw [a]
  cases N with
  | zero => simpa using hf x
  | succ n =>
    rw [sum_range_succ',sum_range_succ]
    simp only [iterate_succ_apply,b,iterate_zero_apply]
    linarith only [hd x hx,hf (collatzStep^[n] (shortcutStep x))]

theorem transfer {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hd : ∀ x, 0 < x → f (3*x+1) ≤ f x) {x : ℕ} (hx : 0<x) (N : ℕ) :
    ∑ i ∈ range N, f (collatzStep^[i] x) ≤ 2 * ∑ i ∈ range N, f (shortcutStep^[i] x) := by
  induction N generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',sum_range_succ']
    simp only [iterate_succ_apply,iterate_zero_apply]
    linarith only [step_extra hf hd hx n,ih (shortcutStep_pos hx)]

def recips (x i : ℕ) : ℝ := 1 / (shortcutStep^[i] x : ℝ)
def tail (x m : ℕ) : ℝ := ∑' j, recips x (j+m)

theorem ordinary_summable {x : ℕ} (hx : 0<x) (sx : Summable (recips x)) :
    Summable (fun i : ℕ => 1/(collatzStep^[i] x : ℝ)) := by
  refine summable_of_sum_range_le (c := 2 * ∑' i, recips x i) (fun n => by positivity) ?_
  intro n
  have hd (z : ℕ) (hz : 0<z) : 1/((3*z+1:ℕ):ℝ) ≤ 1/(z:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show z≤3*z+1 by omega))
  exact (transfer (f:=fun u => 1/(u:ℝ)) (fun i => by positivity) hd hx n).trans
    (mul_le_mul_of_nonneg_left (sx.sum_le_tsum _ (fun i _ => by positivity))
      (by norm_num))

theorem tail_zero (x : ℕ) : Tendsto (tail x) atTop (𝓝 0) := tendsto_sum_nat_add (recips x)

def low (B : ℝ) (z : ℕ) : ℝ := if (z:ℝ) ≤ B then 1 else 0

private theorem low_nonneg (B : ℝ) (z : ℕ) : 0 ≤ low B z := by
  unfold low; split <;> norm_num

theorem count_tail {x : ℕ} (hx : 0<x) (sx : Summable (recips x))
    (N m : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    ∑ i ∈ range N, low B (collatzStep^[i] x) ≤ 2 * (m + B * tail x m) := by
  have hd (z : ℕ) (_ : 0<z) : low B (3*z+1) ≤ low B z := by
    have h : (z:ℝ) ≤ ((3*z+1:ℕ):ℝ) := by exact_mod_cast (show z≤3*z+1 by omega)
    unfold low
    split_ifs <;> linarith
  refine (transfer (low_nonneg B) hd hx N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show N ≤ m+N by omega))
    (fun i _ _ => low_nonneg _ _)).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ range m, (1:ℝ) := by
        apply sum_le_sum; intro i _; unfold low; split <;> norm_num
      _ = _ := by simp
  · have hsum : Summable (fun j : ℕ => recips x (j+m)) :=
      sx.comp_injective (show Injective (fun j : ℕ => j+m) from fun _ _ h => Nat.add_right_cancel h)
    unfold tail
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (range N) (fun i _ => by unfold recips; positivity)) hb)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [Nat.add_comm m j]
    have hz : (0:ℝ) < shortcutStep^[j+m] x := by exact_mod_cast shortcutIterate_pos hx _
    unfold low recips
    rw [← mul_div_assoc,mul_one]
    split
    · exact (one_le_div hz).mpr (by assumption)
    · positivity

def jointMiss (x y : ℕ) (A : ℝ) (N : ℕ) : ℝ :=
    (((range N).filter fun i => (↑(min (collatzStep^[i] x) (collatzStep^[i] y)) : ℝ)
      ≤ A*N).card : ℝ) / N

theorem joint_bound {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (sx : Summable (recips x)) (sy : Summable (recips y)) {A : ℝ} (ha : 0<A)
    (N m : ℕ) (hn : 0<N) :
    jointMiss x y A N ≤ (4*m:ℝ)/N + 2*A*(tail x m + tail y m) := by
  have B := show 0 ≤ A * N by positivity
  have h := add_le_add (count_tail hx sx N m _ B) (count_tail hy sy N m _ B)
  unfold jointMiss
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  · rw [←sum_boole,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Nat.cast_min,min_le_iff,low]
    split_ifs <;> norm_num
    tauto
  · field_simp
    ring

theorem joint_density {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (sx : Summable (recips x)) (sy : Summable (recips y)) {A : ℝ} (ha : 0<A) :
    Tendsto (jointMiss x y A) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have half := half_pos he
  have h : Tendsto (fun m => 2*A*(tail x m + tail y m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=2*A)).mul ((tail_zero x).add (tail_zero y))
  obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds half)).exists
  have H : Tendsto (fun N : ℕ => (4*m:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (gt_mem_nhds half),eventually_ge_atTop 1] with N hn hp
  have u : 0 ≤ jointMiss x y A N := by unfold jointMiss; positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg u]
  have b := joint_bound hx hy sx sy ha N m hp
  change (4*m:ℝ)/N < ε/2 at hn
  change 2*A*(tail x m + tail y m) < ε/2 at hm
  linarith only [b,hn,hm]

end
end CollatzConjecture.PairedOrdinary

/-!
# A dyadic visit bound for ordinary Collatz clocks

Shortcut clocks occur among the ordinary clocks. In the other direction, the
one intermediate value skipped on an odd input is twice the shortcut result.
This transfers the shortcut moment estimate with a factor of at most two.
-/

namespace CollatzConjecture.PairedOrdinary

open Finset Function

private theorem no_ordinary_repeat {x : ℕ}
    (hi : Injective (fun i : ℕ => shortcutStep^[i] x))
    {i j : ℕ} (hij : i < j) (he : collatzStep^[i] x = collatzStep^[j] x) :
    False := by
  let S := (range j).image (fun n => collatzStep^[n] x)
  have hall (n : ℕ) : collatzStep^[n] x ∈ S := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n < j
      · exact mem_image.mpr ⟨n, mem_range.mpr h, rfl⟩
      have h' : collatzStep^[n-j+i] x = collatzStep^[n] x := by
        rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ n)]
      exact h' ▸ ih (n-j+i) (by omega)
  have hcard : (range (j+1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun n => shortcutStep^[n] x) _ hi.injOn
    intro n _
    obtain ⟨m, hm⟩ := exists_collatzIterate_eq_shortcutIterate n x
    change shortcutStep^[n] x ∈ S
    exact hm ▸ hall m
  have hle : S.card ≤ (range j).card := card_image_le
  rw [card_range] at hcard hle
  omega

/-- An ordinary repeat would trap the infinite injective shortcut orbit
    inside a finite set. -/
theorem k_inj {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] x)) :
    Injective (fun i : ℕ => collatzStep^[i] x) := by
  cases x with
  | zero => omega
  | succ x =>
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (no_ordinary_repeat hi h e).elim
    · exact h
    · exact (no_ordinary_repeat hi h e.symm).elim

/-- Every ordinary iterate occurs, up to a factor of two, at a shortcut
    index no larger than its own index. -/
theorem k_cover (x i : ℕ) :
    ∃ j ≤ i, collatzStep^[i] x = shortcutStep^[j] x ∨
      collatzStep^[i] x = 2 * shortcutStep^[j] x := by
  induction i with
  | zero => exact ⟨0, le_rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨j, hj, h|h⟩ := ih
    · refine ⟨j+1, Nat.succ_le_succ hj, ?_⟩
      rw [iterate_succ_apply', iterate_succ_apply', h]
      by_cases he : Even (shortcutStep^[j] x)
      · left
        rw [collatzStep, ite_eq_left he, shortcutStep_of_even he]
      · right
        rw [collatzStep, ite_eq_right he, two_mul_shortcutStep_of_mod_two_eq_one
          (by rw [Nat.even_iff] at he; omega)]
    · refine ⟨j, Nat.le_succ_of_le hj, Or.inl ?_⟩
      rw [iterate_succ_apply', h, collatzStep, ite_eq_left (even_two_mul _)]
      omega

/-- Small-value counts in an arbitrary ordinary prefix. -/
theorem k_count {x : ℕ} (hi : Injective (fun i : ℕ => shortcutStep^[i] x)) (N k : ℕ) :
    25 * ((range N).filter fun i => collatzStep^[i] x < 2^k).card * 64^k ≤
      64 * 125^k := by
  have hx : 0 < x := by
    by_contra h
    have bad : 0 = 1 := hi (by simp [show x = 0 by omega, shortcutStep_zero])
    omega
  let S := (range N).filter fun i => shortcutStep^[i] x < 2^k
  let D := (range N).filter fun i => collatzStep^[i] x < 2^k
  let L := S.image (fun i => shortcutStep^[i] x)
  let R := S.image (fun i => 2 * shortcutStep^[i] x)
  have hcard : D.card ≤ (L ∪ R).card := by
    apply card_le_card_of_injOn (fun i => collatzStep^[i] x) _ (k_inj hx hi).injOn
    intro i h
    obtain ⟨hN, hs⟩ := mem_filter.mp h
    obtain ⟨j,hj,e⟩ := k_cover x i
    have hjN := mem_range.mpr (hj.trans_lt (mem_range.mp hN))
    apply mem_union.mpr
    rcases e with e|e
    · exact Or.inl (mem_image.mpr ⟨j, mem_filter.mpr ⟨hjN, e ▸ hs⟩, e.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨j, mem_filter.mpr ⟨hjN, by omega⟩, e.symm⟩)
  have hle : D.card ≤ S.card + S.card :=
    hcard.trans ((card_union_le L R).trans (Nat.add_le_add card_image_le card_image_le))
  calc
    _ ≤ 25 * (S.card + S.card) * 64^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
    _ = 2 * (25 * S.card * 64^k) := by ring
    _ ≤ 2 * (32 * 125^k) := Nat.mul_le_mul_left _ (PairedDistortion.moment_count hi N k)
    _ = _ := by ring

end CollatzConjecture.PairedOrdinary

namespace CollatzConjecture.PairedOrdinary
noncomputable section
open Finset Function Filter Topology

theorem no_return {x : ℕ} (hx : 0<x) (sx : Summable (recips x)) :
    Injective (fun i : ℕ => shortcutStep^[i] x) := by
  suffices h : ∀ i j : ℕ, i<j → shortcutStep^[i] x ≠ shortcutStep^[j] x by
    intro i j eq
    rcases lt_trichotomy i j with hi|hi|hi
    · exact (h _ _ hi eq).elim
    · exact hi
    · exact (h _ _ hi eq.symm).elim
  intro i j hij he
  have hp : IsPeriodicPt shortcutStep (j-i) (shortcutStep^[i] x) := by
    change shortcutStep^[j-i] (shortcutStep^[i] x) = shortcutStep^[i] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, he]
  have hi : Injective (fun n : ℕ => (j-i)*n+i) := by
    intro n m eq
    exact mul_left_cancel₀ (show j-i≠0 by omega) (Nat.add_right_cancel eq)
  have hc := (sx.comp_injective hi).tendsto_atTop_zero
  have hc' : recips x ∘ (fun n : ℕ => (j-i)*n+i) = (fun _ => recips x i) := by
    funext n
    change 1/(shortcutStep^[(j-i)*n+i] x:ℝ) = _
    rw [iterate_add_apply, show shortcutStep^[(j-i)*n] (shortcutStep^[i] x) =
      shortcutStep^[i] x from hp.mul_const n]
    rfl
  rw [hc'] at hc
  have z : recips x i = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  have v := shortcutIterate_pos hx i
  exact (show 0 < recips x i by unfold recips; positivity).ne' z

/-- Joint low visits even on a moving window. The two time offsets need not coincide. -/
def below (x y r s N k : ℕ) :=
  ((range N).filter fun i =>
    min (collatzStep^[i+r] x) (collatzStep^[i+s] y) < 2^k).card

theorem joint_raw {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (sx : Summable (recips x)) (sy : Summable (recips y)) (r s N k : ℕ) :
    25 * below x y r s N k * 64^k ≤ 128 * 125^k := by
  let S (z n : ℕ) := (range (N+n)).filter fun i => collatzStep^[i] z < 2^k
  let B (z n : ℕ) := (range N).filter fun i => collatzStep^[i+n] z < 2^k
  have cap (z n : ℕ) : (B z n).card ≤ (S z n).card := by
    refine card_le_card_of_injOn (fun i => i+n) ?_ ?_
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hi) n),he⟩
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  have C : below x y r s N k ≤ (B x r ∪ B y s).card := by
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_union.mpr ((min_lt_iff.mp b).imp (fun h => mem_filter.mpr ⟨a,h⟩)
      (fun h => mem_filter.mpr ⟨a,h⟩))
  have u := C.trans ((card_union_le (B x r) (B y s)).trans (Nat.add_le_add (cap _ _) (cap _ _)))
  have e := Nat.mul_le_mul_right (64^k) (Nat.mul_le_mul_left 25 u)
  have v : 25 * (S x r).card * 64^k ≤ 64 * 125^k := k_count (no_return hx sx) _ _
  have w : 25 * (S y s).card * 64^k ≤ 64 * 125^k := k_count (no_return hy sy) _ _
  linarith only [e,v,w]

def ratio : ℝ := 125^31/(64^31 * 2^30)

theorem ratio_range : 0 < ratio ∧ ratio < 1 := by
  unfold ratio; norm_num

/-- A dyadic speed strictly above linear. For length 2^(30m) the tested
height is 2^(31m). The bound is uniform over both time shifts. -/
theorem joint_geometric {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (sx : Summable (recips x)) (sy : Summable (recips y)) (r s N m : ℕ)
    (hN : 2^(30*m) ≤ N) :
    (below x y r s N (31*m):ℝ) / N ≤ (128/25:ℝ) * ratio^m := by
  have pos : (0:ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le (by positivity) hN
  have hn : (2:ℝ)^(30*m) ≤ N := by exact_mod_cast hN
  have hb : 25 * (below x y r s N (31*m):ℝ) * 64^(31*m) ≤ 128 * 125^(31*m) := by
    exact_mod_cast joint_raw hx hy sx sy r s N (31*m)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hn).trans ?_
  unfold ratio
  rw [div_pow, mul_pow, ←pow_mul,←pow_mul,←pow_mul]
  field_simp
  linarith only [hb]

theorem superlinear {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (sx : Summable (recips x)) (sy : Summable (recips y)) (r s N : ℕ → ℕ)
    (hN : ∀ m, 2^(30*m) ≤ N m) :
    Tendsto (fun m => (below x y (r m) (s m) (N m) (31*m) : ℝ) / N m) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_range.1.le ratio_range.2
  have hl : Tendsto (fun m : ℕ => (128/25:ℝ)*ratio^m) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(128/25:ℝ))).mul hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro m
    dsimp
    positivity
  · intro m
    exact joint_geometric hx hy sx sy _ _ _ _ (hN m)

end
end CollatzConjecture.PairedOrdinary

namespace CollatzConjecture.PairedOrdinary
open Filter Topology
noncomputable section

/-- Joint ordinary conclusions at the literal two arms of one candidate.
The same c works simultaneously for all thresholds, cutoffs, windows and
pairs of time offsets. -/
def OrdinaryPair (c : ℕ) : Prop :=
    Summable (fun i : ℕ => 1/(collatzStep^[i] c:ℝ)) ∧
    Summable (fun i : ℕ => 1/(collatzStep^[i] (9*c-1):ℝ)) ∧
    (∀ A : ℝ, 0<A → ∀ N m : ℕ, 0<N →
      jointMiss c (9*c-1) A N ≤ (4*m:ℝ)/N + 2*A*(tail c m + tail (9*c-1) m)) ∧
    (∀ A : ℝ, 0<A → Tendsto (jointMiss c (9*c-1) A) atTop (𝓝 0)) ∧
    (∀ r s N k : ℕ, 25 * below c (9*c-1) r s N k * 64^k ≤ 128 * 125^k) ∧
    (∀ r s N : ℕ → ℕ, (∀ m, 2^(30*m) ≤ N m) →
      Tendsto (fun m => (below c (9*c-1) (r m) (s m) (N m) (31*m) : ℝ) / N m)
        atTop (𝓝 0))

theorem ordinary_pair {c : ℕ} (hc : 0<c) (sx : Summable (recips c))
    (sy : Summable (recips (9*c-1))) : OrdinaryPair c := by
  have hy : 0<9*c-1 := by omega
  exact ⟨ordinary_summable hc sx,ordinary_summable hy sy,
    fun _ ha N m hn => joint_bound hc hy sx sy ha N m hn,
    fun _ ha => joint_density hc hy sx sy ha,
    joint_raw hc hy sx sy, superlinear hc hy sx sy⟩

end
end CollatzConjecture.PairedOrdinary

namespace CollatzConjecture.PairedOrdinary
open WalletChartNaturalPrice (W)
open WalletCriticalSampleCheck (axis)
open WalletChartNaturalCenter (LineCenter)

/-- Part lean-ae12d689652c. The wallet center and the line are unchanged.
No sequence of replacement candidates is used. -/
theorem ordinary_center {z r} (acc : WalletChartAccumulation.Center z r) :
    ∃ b g d c, WalletChartFaultTables.Mem z g d ∧ 2^g*c = W*axis z r+d ∧ 0<c ∧
      LineCenter z b r g d ∧ Summable (recips c) ∧
        Summable (recips (9*c-1)) ∧ OrdinaryPair c := by
  obtain ⟨b,g,d,c,hit,base,hc,line,sx,sy⟩ := WalletChartBothEscapes.joint acc
  exact ⟨b,g,d,c,hit,base,hc,line,sx,sy,ordinary_pair hc sx sy⟩

end CollatzConjecture.PairedOrdinary
