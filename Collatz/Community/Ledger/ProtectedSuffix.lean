import Collatz.Community.Ledger.QuantitativeOrbitSparsity
import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.ProtectedShortcutClocks

namespace CollatzConjecture.ProtectedSuffix
open Function Finset

private theorem low_suffix {k n : ℕ} (hk : 0<k) (hn : 2*2^(41*k)≤n)
    (hc : shortcutOddCount (40*k) (shortcutStep^[k] n)≤24*k) :
    shortcutStep^[41*k] n<n := by
  have hc' : shortcutOddCount (41*k) n≤25*k := by
    rw [show 41*k=k+40*k by omega,shortcutOddCount_add]
    have := shortcutOddCount_le k n
    omega
  have hb := QuantitativeOrbitSparsity.low_count_iterate_bound _ _ _ hc'
  let q : ℝ := 3^25/2^41
  have hq : q≤1/2 := by norm_num [q]
  have hs : (3:ℝ)^(25*k)/2^(41*k)≤1/2 := by
    rw [pow_mul,pow_mul,←div_pow]
    change q^k≤_
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [ht,pow_succ]
    apply (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num [q]) (by norm_num [q] : q≤1)) (by norm_num [q] : 0≤q)).trans
    simpa using hq
  have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : (0:ℝ)≤n)
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) (by norm_num : (3/2:ℝ)≤2) (41*k)
  have hn' : (2:ℝ)*2^(41*k)≤n := by exact_mod_cast hn
  exact_mod_cast (show (shortcutStep^[41*k] n : ℝ)<n by linarith)

def start (k a j : ℕ) := a+6^k*j

/-- The starts in this block that fail to descend at the prescribed clock. -/
noncomputable def failures (k a : ℕ) := (range (2^(80*k))).filter
  (fun j => start k a j ≤ shortcutStep^[41*k] (start k a j))

private theorem large_failures_bound {k a : ℕ} (hk : 0<k) :
    (((failures k a).filter (fun j => 2*2^(41*k) ≤ start k a j)).card : ℝ) ≤ 2^(80*k)*(3125/3456 : ℝ)^(8*k) := by
  classical
  let H := 2^(80*k)
  let y := shortcutStep^[k] a
  let d := shortcutSlope k a*3^k
  let f (j : ℕ) := (y+d*j)%H
  have hp : 0<H := by dsimp [H]; positivity
  have hc : Nat.Coprime H d := by
    dsimp [d,H]
    rw [shortcutSlope_eq_three_pow,←pow_add]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hy (j : ℕ) : shortcutStep^[k] (start k a j)=y+d*j := by
    rw [start,show (6:ℕ)=2*3 by decide,mul_pow,mul_assoc,shortcutIterate_add_pow]
    dsimp [y,d];ring
  let bad := (range H).filter (fun j => 24*k<shortcutOddCount (40*k) j)
  have hsub : ((failures k a).filter (fun j => 2*2^(41*k) ≤ start k a j)).image f ⊆ bad := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj',hsize⟩ := mem_filter.mp hj
    obtain ⟨_,hfail⟩ := mem_filter.mp hj'
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    have hm : Nat.ModEq (2^(40*k)) (f j) (y+d*j) := by
      apply Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : 40*k≤80*k))
      exact Nat.mod_modEq _ _
    have he : shortcutOddCount (40*k) (f j)=shortcutOddCount (40*k) (y+d*j) := by
      rw [←shortcutOddCount_mod_pow (40*k) (f j),←shortcutOddCount_mod_pow (40*k) (y+d*j),hm]
    by_contra! hlow
    rw [he,←hy] at hlow
    exact (not_lt_of_ge hfail) (low_suffix hk hsize hlow)
  have hinj : Set.InjOn f ↑((failures k a).filter (fun j => 2*2^(41*k) ≤ start k a j)) := by
    intro i hi j hj he
    have hm : Nat.ModEq H (y+d*i) (y+d*j) := he
    have hr := (Nat.ModEq.add_left_cancel' y hm).cancel_left_of_coprime hc
    have hi' : i<H := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have hj' : j<H := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hr
  have hcnt := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcnt
  have hb := shortcutOddCount_high_card_le (8*k)
  simp only [show 10*(8*k)=80*k by omega,show 5*(8*k)=40*k by omega,
    show 3*(8*k)=24*k by omega] at hb
  exact (show (((failures k a).filter (fun j => 2*2^(41*k) ≤ start k a j)).card : ℝ)≤bad.card by exact_mod_cast hcnt).trans hb

/-- Valid even in the first block of a protected progression. The additive
term covers all starts below the uniform affine-remainder threshold. -/
theorem failures_bound {k : ℕ} (hk : 0<k) (a : ℕ) :
    ((failures k a).card : ℝ) ≤ 2*2^(41*k)+2^(80*k)*(3125/3456 : ℝ)^(8*k) := by
  classical
  let T : ℕ := 2*2^(41*k)
  let large := (failures k a).filter (fun j => T ≤ start k a j)
  have hs : failures k a ⊆ range T ∪ large := by
    intro j hj
    by_cases h : T ≤ start k a j
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,h⟩))
    · have hpow : 1≤(6:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      have hle : j ≤ start k a j := by dsimp [start];nlinarith
      exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at h
  have hr : ((failures k a).card : ℝ) ≤ (T:ℝ)+large.card := by exact_mod_cast h
  have hb : (large.card : ℝ)≤_ := large_failures_bound (a:=a) hk
  dsimp [T] at hr
  push_cast at hr
  linarith

theorem protected_merger {k a j : ℕ} (hk : 12≤k) (ha : 0<a)
    (h2 : 2^k ∣ a+1) (h3 : 3^k ∣ a) (hj : j<2^(80*k))
    (hgood : j∉failures k a) :
    let n := start k a j
    MixedShortcutCandidate n ∧ ShortcutClockProtected k k n ∧
      shortcutStep^[41*k] n<n ∧ MeetsSmaller n := by
  let n := start k a j
  have hn : 0<n := ha.trans_le (Nat.le_add_right _ _)
  have hd2 : 2^k ∣ n+1 := by
    obtain ⟨v,hv⟩ := h2
    refine ⟨v+3^k*j,?_⟩
    dsimp [n,start]
    rw [show a+6^k*j+1=a+1+6^k*j by omega,hv,show (6:ℕ)=2*3 by decide,mul_pow];ring
  have hd3 : 3^k ∣ n := by
    obtain ⟨v,hv⟩ := h3
    refine ⟨v+2^k*j,?_⟩
    dsimp [n,start]
    rw [hv,show (6:ℕ)=2*3 by decide,mul_pow];ring
  have hlt : shortcutStep^[41*k] n<n := by
    by_contra! hh
    exact hgood (mem_filter.mpr ⟨mem_range.mpr hj,hh⟩)
  have hpos := QuantitativeOrbitSparsity.shortcut_iterate_pos hn (41*k)
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (41*k) n
  exact ⟨mixedShortcutCandidate_of_dvd ((pow_dvd_pow 2 hk).trans hd2)
    ((pow_dvd_pow 3 (by omega : 7≤k)).trans hd3),shortcutClockProtected_of_dvd hn hd2 hd3,
    hlt,⟨_,i,0,hpos,hlt,hi⟩⟩

end CollatzConjecture.ProtectedSuffix
