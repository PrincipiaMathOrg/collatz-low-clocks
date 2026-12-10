import Mathlib
import Collatz.Community.Ledger.WidePaidShortPhysical
import Collatz.Community.Ledger.WidePaidClockCover

/-! Vanishing short and long accepting fractions on the complete paid blocks. -/
namespace CollatzConjecture.WidePaidVanishing
open Finset Function Filter WidePaidProgression WidePaidEnumeration WidePaidShortPhysical
open WidePaidLongCount WidePaidLateVisitors WidePaidPathGeometry WidePaidResidues WidePaidDiophantine

private theorem no_return {C n d : ℕ} (large : 2 < C) (one : shortcutStep^[n] C = 1)
    (pos : 0 < d) (looped : shortcutStep^[d] C = C) : False := by
  have cycle (k : ℕ) : shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => rw [iterate_succ_apply']; rcases ih with h | h <;> rw [h] <;> decide
  have rep (k : ℕ) : shortcutStep^[d*k] C = C := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,iterate_add_apply,looped,ih]
  have big : n ≤ d*n := Nat.le_mul_of_pos_left n pos
  have back : shortcutStep^[d*n-n] 1 = C := by
    rw [←one,←iterate_add_apply,Nat.sub_add_cancel big,rep]
  rcases cycle (d*n-n) with h | h <;> omega

/-- At either positive transient center a reference start determines its odd count uniquely. -/
theorem disjoint_references {m n C : ℕ} (mn : m ≠ n) (center : C=32 ∨ C=97) :
    Disjoint (references m C) (references n C) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, shortcutStep^[k] C = 1 := by
    rcases center with rfl | rfl
    · exact ⟨5,by decide +kernel⟩
    · exact ⟨75,by decide +kernel⟩
  have large : 2 < C := by omega
  have unique {i j z : ℕ} (hi : shortcutStep^[i] z = C) (hj : shortcutStep^[j] z = C) : ¬ i < j := by
    intro lt
    apply no_return large hk (show 0 < j-i by omega)
    rw [←hi,←iterate_add_apply,Nat.sub_add_cancel lt.le,hj,hi]
  rw [Finset.disjoint_left]
  intro z ha hb
  obtain ⟨i,_,hi,oi⟩ := (mem_filter.mp ha).2.2
  obtain ⟨j,_,hj,oj⟩ := (mem_filter.mp hb).2.2
  have eq : i = j := by have := unique hi hj; have := unique hj hi; omega
  subst j; omega

/-- Reference mass in each transient center tends to zero as the ternary depth grows. -/
theorem reference_mass {C : ℕ} (center : C=32 ∨ C=97) :
    Tendsto (fun m => ∑ z ∈ references m C, WideShortClockCount.w z) atTop (nhds 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_sum_le (c := 3)
  · intro m; exact sum_nonneg fun z _ => by unfold WideShortClockCount.w; positivity
  intro I
  have disj : (I : Set ℕ).PairwiseDisjoint (fun m => references m C) :=
    fun _ _ _ _ mn => disjoint_references mn center
  rw [←sum_biUnion disj]
  apply WideShortClockCount.sum_w_le
  intro z hz
  obtain ⟨m,_,mem⟩ := mem_biUnion.mp hz
  exact (mem_Icc.mp (mem_filter.mp mem).1).1

open private grid_size from Collatz.Community.Ledger.WidePaidLongCount

/-- Every late-clock triple admits at most 6N/H⁶ indices, uniformly in large blocks. -/
theorem late_each (cz : CZRational23) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ i : ℕ × ℕ × ℕ,
    (visitors m i).card * (1000*m)^6 ≤ 6 * count m := by
  classical
  obtain ⟨start,grid⟩ := slope_approximant cz
  refine ⟨max start 33,?_⟩
  intro m hm i
  have mh : 33 ≤ m := (Nat.le_max_right ..).trans hm
  obtain ⟨j,a,d⟩ := i
  by_cases live : admissible m j a
  case neg =>
    have empty : visitors m (j,a,d) = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => live ((mem_filter.mp ht).2.1)
    simp [empty]
  obtain ⟨late,clock,lo,hi⟩ := live
  let H := 1000*m
  let k := prefixLength H
  let J : ℕ := 2^k
  let Q : ℕ := 2^(100*m)
  have cap : 10*k ≤ 1000*m := prefix_fits (by omega)
  obtain ⟨p,q,big,top,cop,err⟩ := grid m ((Nat.le_max_left ..).trans hm) j a k late clock cap lo hi
  have range_a := (slope_window (by omega : 1 ≤ m) late clock cap lo hi).1
  have slope := reduced_slope (by omega : 1 ≤ m) (by omega : k ≤ 1000*m+109+j) range_a
  rw [←slope] at err
  have disc : ((visitors m (j,a,d)).card:ℝ) ≤ (count m:ℝ) *
      (((eligible k).card:ℝ)/(J:ℝ) + 2*(J:ℝ)/(Q:ℝ) + 2*(J:ℝ)/(q:ℝ)) + q := by
    apply WidePaidRotation.count_floor_bins (x := intercept m j a) (d := (d:ℤ)) (by positivity) (by omega : 1 ≤ q) top cop err
    · exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    · intro t ht
      rcases mem_filter.mp ht with ⟨ti,_,y,residue,offset⟩
      exact ⟨mem_range.mp ti,y % 2^k,residue, floor_residue (by omega) offset⟩
  have population : Q^2 ≤ count m := by dsimp [Q]; rw [←pow_mul,show 100*m*2=200*m by ring]; exact count_lower (by omega)
  apply one_grid (H := H) (J := J) (by change 1 ≤ 1000*m; omega) Nat.one_le_two_pow (card_bound_at_height H) ((grid_size (H := H) (by dsimp [H]; omega)).trans big.le) top population
  exact disc

/-- Multiplying the short accepting count by any fixed factor eventually costs at most N. -/
theorem short_scaled (K : ℕ) : ∀ᶠ m in atTop,
    K*(accepts m).card ≤ count m := by
  let f : ℝ := 6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - WideShortClockCount.ρ)⁻¹
  let mass (m C : ℕ) := ∑ z ∈ references m C, WideShortClockCount.w z
  have vanish : Tendsto (fun m => ((K:ℝ)*f) * (mass m 32 + mass m 97)) atTop (nhds 0) := by
    simpa only [mul_zero,zero_add,mass] using (reference_mass (Or.inl rfl : (32:ℕ)=32 ∨ 32=97)).add (reference_mass (Or.inr rfl : (97:ℕ)=32 ∨ 97=97)) |>.const_mul ((K:ℝ)*f)
  filter_upwards [eventually_ge_atTop 4,vanish.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm h
  have bound := mul_le_mul_of_nonneg_left (short_weighted hm) (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  have upper := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (count m) : (0:ℝ) ≤ count m)
  change ((K:ℝ) * (accepts m).card) ≤ K * ((count m:ℝ)*(f*(mass m 32+mass m 97))) at bound
  change (count m:ℝ)*((K*f)*(mass m 32+mass m 97)) ≤ (count m:ℝ)*1 at upper
  exact_mod_cast (bound.trans (by linarith only [upper]) : (K:ℝ)*(accepts m).card ≤ count m)

/-- The late-envelope count is eventually below any prescribed positive fraction. -/
theorem long_scaled (cz : CZRational23) (K : ℕ) : ∀ᶠ m in atTop,
    K*((triples (1000*m)).biUnion (visitors m)).card ≤ count m := by
  obtain ⟨cut,each⟩ := late_each cz
  filter_upwards [eventually_ge_atTop cut,eventually_ge_atTop K,eventually_ge_atTop 1] with m hcut hK hm
  let H := 1000*m
  have hp : 0 < H := by dsimp [H]; omega
  have every := Finset.sum_le_sum (s := triples H) (fun i _ => each m hcut i)
  rw [←sum_mul,sum_const,nsmul_eq_mul] at every
  have union := card_biUnion_le (s := triples H) (t := visitors m)
  have bound := (Nat.mul_le_mul_right (H^6) union).trans every
  have many : (triples H).card ≤ (3*H)^3 := calc
    _ = (2*H+1)^3 := by simp [triples,pow_succ,Nat.mul_assoc]
    _ ≤ (3*H)^3 := Nat.pow_le_pow_left (by omega) 3
  have high : 162*K ≤ H^3 := calc
    162*K ≤ H := by dsimp [H]; omega
    _ = H^1 := (pow_one _).symm
    _ ≤ H^3 := Nat.pow_le_pow_right hp (by decide)
  have budget : K*(triples H).card*6 ≤ H^6 := calc
    K*(triples H).card*6 ≤ K*(3*H)^3*6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ many)
    _ = (162*K)*H^3 := by ring
    _ ≤ H^3*H^3 := Nat.mul_le_mul_right _ high
    _ = H^6 := by ring
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < H^6)
  calc
    K*((triples H).biUnion (visitors m)).card*H^6 = K*(((triples H).biUnion (visitors m)).card*H^6) := Nat.mul_assoc ..
    _ ≤ K*((triples H).card*(6*count m)) := Nat.mul_le_mul_left _ bound
    _ = (K*(triples H).card*6)*count m := by ring
    _ ≤ H^6*count m := Nat.mul_le_mul_right _ budget
    _ = count m*H^6 := Nat.mul_comm ..

/-- The complement of the simultaneous short- and late-path exclusion has vanishing share. -/
theorem remaining_scaled (cz : CZRational23) (K : ℕ) : ∀ᶠ m in atTop,
    K*(count m - (WidePaidClockCover.remaining m).card) ≤ count m := by
  filter_upwards [short_scaled (2*K),long_scaled cz (2*K)] with m short late
  let L := (triples (1000*m)).biUnion (visitors m)
  change 2*K*L.card ≤ count m at late
  have union := card_union_le (accepts m) L
  have diff := le_card_sdiff (accepts m ∪ L) (range (count m))
  rw [card_range] at diff
  have small : count m - (WidePaidClockCover.remaining m).card ≤ (accepts m).card + L.card := by
    change count m - ((range (count m)) \ (accepts m ∪ L)).card ≤ _
    omega
  have totals := Nat.mul_le_mul_left K small
  rw [Nat.mul_add] at totals
  rw [Nat.mul_assoc] at short late
  omega

/-- A finite-population share tends to one when its deficit eventually fits every 1/K bound. -/
theorem fraction_tends_one {a b : ℕ → ℕ} (inside : ∀ m, a m ≤ b m)
    (positive : ∀ᶠ m in atTop, 0 < b m)
    (deficit : ∀ K : ℕ, ∀ᶠ m in atTop, K*(b m-a m) ≤ b m) :
    Tendsto (fun m => (a m:ℝ)/b m) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨K,large⟩ := exists_nat_gt (1/ε)
  have kp : (0:ℝ) < K := (by positivity : (0:ℝ)<1/ε).trans large
  have small : (1:ℝ)/K < ε := (div_lt_iff₀ kp).mpr (by simpa only [mul_comm ε] using (div_lt_iff₀ ep).mp large)
  filter_upwards [positive,deficit K] with m bp bound
  have bpos : (0:ℝ) < b m := by exact_mod_cast bp
  have ale : (a m:ℝ) ≤ b m := by exact_mod_cast inside m
  have frac : (a m:ℝ)/b m ≤ 1 := (div_le_one bpos).mpr ale
  have cast : (K:ℝ)*((b m-a m:ℕ):ℝ) ≤ b m := by exact_mod_cast bound
  rw [Nat.cast_sub (inside m)] at cast
  change dist ((a m:ℝ)/b m) 1 < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr frac),neg_sub]
  apply lt_of_le_of_lt _ small
  rw [show 1-(a m:ℝ)/b m = ((b m:ℝ)-a m)/b m by rw [sub_div,div_self bpos.ne']]
  apply (div_le_div_iff₀ bpos kp).mpr
  linarith only [cast]

#print axioms disjoint_references
#print axioms reference_mass
#print axioms short_scaled
#print axioms long_scaled
#print axioms remaining_scaled
#print axioms fraction_tends_one

end CollatzConjecture.WidePaidVanishing
