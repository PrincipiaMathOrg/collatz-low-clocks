import Collatz.Community.Ledger.GridVisitPacking
import Collatz.Community.Ledger.FirstVisitThird

/-! A table of pointwise upper bounds on visit counts controls the
reciprocal sum by summation by parts. No differences of counts need to
be bounded by differences of upper bounds. Attach C7's analytic tail. -/
namespace CollatzConjecture.WeightedVisitGrid
open Function Finset AllLengthMerger VisitShellCompression ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

def seen (x : ℕ → ℕ) (L s : ℕ) := (range L).filter fun i => x i < s

def weight (x : ℕ → ℕ) (L s : ℕ) : ℝ := ∑ i ∈ seen x L s, 1 / (x i : ℝ)

theorem one_band (x : ℕ → ℕ) (L s t : ℕ) (hs : 0<s) (ht : s≤t) :
    weight x L t ≤ weight x L s +
      (((seen x L t).card:ℝ) - (seen x L s).card)/s := by
  have sub : seen x L s ⊆ seen x L t := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, ((mem_filter.mp hi).2).trans_le ht⟩
  let f (i : ℕ) := 1 / (x i : ℝ)
  have hd : (∑ i ∈ seen x L t \ seen x L s, f i) ≤
      (((seen x L t).card:ℝ) - (seen x L s).card)/s := by
    calc
      _ ≤ ∑ _i ∈ seen x L t \ seen x L s, 1/(s:ℝ) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        have h : s ≤ x i := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩))
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast h
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
        ring
  have h := sum_sdiff sub (f:=f)
  unfold weight
  change (∑ i ∈ seen x L t, f i) ≤ (∑ i ∈ seen x L s, f i) + _
  linarith only [hd,h]

def bill (S : ℕ → ℕ) (C : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range d, (C (i+1)-C i)/(S i:ℝ)

theorem finite_grid (x : ℕ → ℕ) (L : ℕ) (S : ℕ → ℕ) (C : ℕ → ℝ)
    (hs : ∀ i, 0<S i) (hm : Monotone S) (hz : C 0=0)
    (d : ℕ) (hc : ∀ i ≤ d, ((seen x L (S i)).card:ℝ) ≤ C i) :
    weight x L (S d) + (C d - (seen x L (S d)).card)/(S d:ℝ) ≤ bill S C d := by
  induction d with
  | zero =>
    have hh := hc 0 le_rfl
    rw [hz] at hh
    have he : (seen x L (S 0)).card = 0 := by exact_mod_cast le_antisymm hh (by positivity)
    simp [weight,card_eq_zero.mp he,hz,bill]
  | succ d ih =>
    have h := ih (fun i hi => hc i (by omega))
    have he := one_band x L _ _ (hs d) (hm (Nat.le_succ d))
    have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr (hc (d+1) le_rfl))
      (show 0 < (S d:ℝ) by exact_mod_cast hs d)
      (show (S d:ℝ) ≤ S (d+1) by exact_mod_cast hm (Nat.le_succ d))
    unfold bill at h ⊢
    rw [sum_range_succ]
    simp only [sub_div] at h he hd ⊢
    linarith only [h,he,hd]

def tail (N : ℕ) : ℝ :=
  25/2 * DyadicGainBudget.r^N + (2*(N:ℝ)+4)/(3*2^N)

theorem budget {n L N d : ℕ} (ho : ¬Even n) (hN : 69≤N)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (S : ℕ → ℕ) (C : ℕ → ℝ) (hs : ∀ i, 0<S i) (hm : Monotone S)
    (hz : C 0=0) (he : S d = 3*2^N)
    (hc : ∀ i ≤ d, ((seen (fun t => shortcutStep^[t+1] n) L (S i)).card:ℝ) ≤ C i) :
    mass n (L+1) ≤ 1/(n:ℝ) + (bill S C d + tail N) := by
  let x (i : ℕ) := shortcutStep^[i+1] n
  have hw : weight x L (S d) ≤ bill S C d :=
    le_trans (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr (hc d le_rfl)) (Nat.cast_nonneg _)))
      (finite_grid x L S C hs hm hz d hc)
  rw [he] at hw
  have aux (j : ℕ) :
      (∑ i ∈ visits n L (N+j), 1 / (shortcutStep^[i+1] n : ℝ)) ≤
        bill S C d + ∑ t ∈ range j, cost (N+t) := by
    induction j with
    | zero => simp only [sum_range_zero,add_zero]; exact hw
    | succ j ih =>
      rw [sum_range_succ,← Nat.add_assoc,← add_assoc]
      exact (band ho L (N+j) hi).trans (add_le_add_left ih _)
  let M := (range L).sup x
  have hall : visits n L (N+M) = range L := by
    ext i
    simp only [visits,mem_filter,and_iff_left_iff_imp]
    intro h
    have hl : shortcutStep^[i+1] n ≤ M := le_sup (f:=x) h
    have ht := Nat.lt_two_pow_self (n:=M)
    have hp := Nat.pow_le_pow_right (by norm_num : 0<2) (by omega : M ≤ N+M)
    omega
  have hh := (aux M).trans (add_le_add_right (TiltedVisitSeries.top_series hN M) (bill S C d))
  rw [hall] at hh
  rw [mass_next]
  apply add_le_add_right
  simpa only [mass,iterate_succ_apply,tail] using hh

#print axioms one_band
#print axioms finite_grid
#print axioms budget
end
end CollatzConjecture.WeightedVisitGrid
