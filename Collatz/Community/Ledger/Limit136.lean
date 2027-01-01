import Collatz.Community.Ledger.ContactCap
import Collatz.Community.Ledger.CommonLimit

/-!
# The occupied fraction through excess 1.36 (N+5)

An address gained by raising the cap from 1.35 to 1.36 requires a
supported lift. The number of new addresses divided by the number of
cells tends to zero at the indicated depths.
-/
namespace CollatzConjecture.ChebLimit

open Function Finset Filter CellBase Real ShallowTail
open scoped Topology

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ 10000*shortcutOddCount j y ≤ 10000*q+13600*(N+5)

def Occupied (N d a : ℕ) : Prop := ∃ k, k % 3^d = a ∧ Pay N k

private theorem extend {N k : ℕ} (p : WideCells.Pay N k) : Pay N k := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := p
  refine ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct.trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 13500 ≤ 13600)) _

theorem split {N k : ℕ} (p : Pay N k) :
    WideCells.Pay N k ∨ WideData.Supported 1.36 (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := p
  rcases le_or_gt (shortcutOddCount j y) (q+(N+5)) with low | high
  · refine .inl ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,(Nat.mul_le_mul_left 10000 low).trans ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 13500)) _
  obtain ⟨height,hu,lt⟩ := RiseCount.data fit
  refine .inr ⟨hu,lt,972*k+67,mq,q,j,y,height,by omega,rise,by omega,hit,by omega,?_⟩
  have excess : 25*(shortcutOddCount j y-q) ≤ 34*(N+5) := by omega
  have cast : 25*((shortcutOddCount j y-q:ℕ):ℝ) ≤ 34*((N+5:ℕ):ℝ) := by exact_mod_cast excess
  linarith only [cast]

/-- The deterministic map from a lift to its address suffices for the
upper bound even when several lifts lead to the same address. -/
theorem compare {N d : ℕ} (hd : 11 ≤ d) :
    actual WideCells.Occupied N d ≤ actual Occupied N d ∧
    actual Occupied N d ≤ actual WideCells.Occupied N d +
      100*3^16*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.9999999*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) := by
  classical
  let cells (occ : ℕ → ℕ → ℕ → Prop) :=
    (range (3^d)).filter fun a => a % 3^11 = 1 ∧ occ N d a
  let V := (range (3^(N+5))).filter (WideData.Supported 1.36 (N+5))
  let address := fun u : ℕ => ((2^(4*(N+5)+82)*u-68)/972)%3^d
  have lo : cells WideCells.Occupied ⊆ cells Occupied := by
    intro a ha
    obtain ⟨rng,cyl,k,addr,p⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨rng,cyl,k,addr,extend p⟩
  have hi : cells Occupied ⊆ cells WideCells.Occupied ∪ V.image address := by
    intro a ha
    obtain ⟨rng,cyl,k,addr,p⟩ := mem_filter.mp ha
    rcases split p with old | extra
    · exact mem_union_left _ (mem_filter.mpr ⟨rng,cyl,k,addr,old⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨RiseCount.number N k,
        mem_filter.mpr ⟨mem_range.mpr extra.2.1,extra⟩,?_⟩)
      unfold address
      rw [← (RiseCount.data p.1).1, show (972*k+67+1-68)/972 = k by omega, addr]
  have count : (cells Occupied).card ≤ (cells WideCells.Occupied).card + V.card :=
    (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  have real : ((cells Occupied).card:ℝ) ≤ (cells WideCells.Occupied).card + (V.card:ℝ) :=
    by exact_mod_cast count
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card lo)) (by positivity),?_⟩
  refine (div_le_div_of_nonneg_right real (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  have high := ChebAll.at_136 (U := V) (fun _ h => (mem_filter.mp h).2)
  refine (div_le_div_of_nonneg_right high (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans_eq ?_
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 3), Real.rpow_natCast,
    show (3:ℝ)^(d+5) = 3^(d-11)*3^16 by rw [← pow_add,show d-11+16=d+5 by omega]]
  field_simp

private noncomputable def b : ℝ := 3^(-0.00000005:ℝ)

private theorem high {N d : ℕ} (dep : 99999995*(N+5) ≤ 100000000*(d+5)) :
    100*3^16*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.9999999*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤
      (100*3^16*4^9:ℝ)*(((N+5:ℕ):ℝ)^9*b^(N+5)) := by
  have dep' : (99999995:ℝ)*((N+5:ℕ):ℝ) ≤ 100000000*((d+5:ℕ):ℝ) := by exact_mod_cast dep
  have hs : 3*((N+5:ℕ):ℝ)+1 ≤ 4*((N+5:ℕ):ℝ) := by push_cast; linarith
  have h := pow_le_pow_left₀ (by positivity) hs 9
  rw [mul_pow] at h
  have exp : (3:ℝ)^(0.9999999*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤ b^(N+5) := by
    rw [b, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    exact rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by linarith only [dep'])
  calc
    _ ≤ (100*3^16:ℝ)*(4^9*((N+5:ℕ):ℝ)^9)*b^(N+5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100*3^16))
        exp (by positivity) (by positivity)
    _ = _ := by simp only [mul_assoc]

theorem main {d : ℕ → ℕ} {D : ℝ} (lim : Tendsto frac atTop (𝓝 D))
    (depth : ∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
      99999995*(n+5) ≤ 100000000*(d n+5)) :
    Tendsto (fun n => actual Occupied n (d n)) atTop (𝓝 D) := by
  have old := CellWide.main (d := d) lim (by
    filter_upwards [depth] with n h
    exact ⟨h.1,h.2.1,by omega⟩)
  have hb : b < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have db : Tendsto (fun n : ℕ => (100*3^16*4^9:ℝ)*(((n+5:ℕ):ℝ)^9*b^(n+5))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 9 (by unfold b; positivity) hb).comp
        (tendsto_add_atTop_nat 5)).const_mul (100*3^16*4^9:ℝ)
  have ub := old.add db
  rw [add_zero] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' old ub ?_ ?_
  · filter_upwards [depth] with n h
    exact (compare h.1).1
  · filter_upwards [depth] with n h
    exact (compare h.1).2.trans (add_le_add le_rfl (high h.2.2))

/-- All three excess caps give the same positive limiting fraction. -/
theorem occupancy : ∃ D : ℝ,
    (3:ℝ)^(-47:ℤ) ≤ D ∧ D ≤ (32*3^16/5308443^2:ℝ) ∧
    Tendsto frac atTop (𝓝 D) ∧
    (∀ d : ℕ, 11 ≤ d → frac d ≤ D ∧ D ≤ frac d + (7/9:ℝ)*theta^(d+5)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       999999*(n+5) ≤ 1000000*(d n+5)) →
       Tendsto (fun n => actual WideCells.Occupied n (d n)) atTop (𝓝 D)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       3^(n-d n) ≤ (n+5)^2) →
       Tendsto (fun n => actual MovingCap.Occupied n (d n)) atTop (𝓝 D)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       99999995*(n+5) ≤ 100000000*(d n+5)) →
       Tendsto (fun n => actual Occupied n (d n)) atTop (𝓝 D)) := by
  obtain ⟨D,lo,hi,lim,rate,wide,moving⟩ := CommonLimit.occupancy
  exact ⟨D,lo,hi,lim,rate,wide,moving,fun _ h => main lim h⟩

end CollatzConjecture.ChebLimit
