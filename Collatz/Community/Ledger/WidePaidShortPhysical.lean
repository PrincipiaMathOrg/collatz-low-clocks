import Mathlib
import Collatz.Community.Ledger.WidePaidShortSum
import Collatz.Community.Ledger.WidePaidShortPaths

namespace CollatzConjecture.WidePaidShortPhysical
open Finset Function WidePaidProgression WidePaidEnumeration WidePaidShortPaths WidePaidShortSum

/-! Count every affordable short path using its shortest terminal suffix with the given odd count. -/

private theorem odd_suffix {R : ℕ} (positive : 0 < R) (n y : ℕ)
    (enough : R ≤ shortcutOddCount n y) :
    ∃ e s, e+s = n ∧ ¬Even (shortcutStep^[e] y) ∧
      shortcutOddCount s (shortcutStep^[e] y) = R := by
  induction n generalizing y
  case zero => simp only [shortcutOddCount] at enough; omega
  case succ n ih =>
    by_cases tail : R ≤ shortcutOddCount n (shortcutStep y)
    · obtain ⟨e,s,es,odd,odds⟩ := ih (shortcutStep y) tail
      exact ⟨e+1,s,by omega,by simpa only [iterate_succ_apply] using odd,by simpa only [iterate_succ_apply] using odds⟩
    have odd : ¬Even y := by intro even; simp only [shortcutOddCount,if_pos even,Nat.add_zero] at enough; exact tail enough
    exact ⟨0,n+1,Nat.zero_add _,odd,by change shortcutOddCount (n+1) y = R; rw [shortcutOddCount] at enough ⊢; simp only [if_neg odd] at enough ⊢; omega⟩

noncomputable def references (m C : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (97*2^(100*m))).filter fun z => ¬Even z ∧
    ∃ s ≤ 100*m, shortcutStep^[s] z = C ∧ shortcutOddCount s z = 10*m

private theorem mem_center {m t c C B Z u y n : ℕ} (hm : 0 < m) (ht : t < count m)
    (cp : 0 < C) (small : C ≤ 97) (yp : 0 < y) (paid : 196609*y ≤ B)
    (cheap : C*y < Z) (scale : C*B ≤ 6*Z) (large : 3^n ≤ y) (clock : n ≤ 100*m)
    (phase : Z = C+3^(10*m)*(c*(u+2^(1000*m+110)*t))) (hit : shortcutStep^[n] y = Z) :
    t ∈ centerIndices m c u (suffixLength C (10*m)) (references m C) := by
  classical
  let w := c*(u+2^(1000*m+110)*t)
  change Z = C+3^(10*m)*w at phase
  rw [phase] at cheap scale hit
  have enough : 10*m ≤ shortcutOddCount n y := by
    by_contra! few
    let b := shortcutOddCount n y
    have split : 3^(10*m)*w = 3^b*(3^(10*m-b)*w) := by
      rw [←Nat.mul_assoc (3^b) (3^(10*m-b)) w,←pow_add,Nat.add_sub_of_le few.le]
    rw [split] at hit cheap
    obtain ⟨z,zp,_,_,_,cmp⟩ := lift_from_center cp (show shortcutOddCount n y = b from rfl) hit
    exact (Nat.not_lt_of_ge ((Nat.le_mul_of_pos_right _ zp).trans cmp)) cheap
  obtain ⟨e,s,es,odd,odds⟩ := odd_suffix (by omega : 0 < 10*m) n y enough
  have last : shortcutStep^[s] (shortcutStep^[e] y) = C+3^(10*m)*w := by
    rw [←iterate_add_apply,Nat.add_comm s e,es,hit]
  obtain ⟨z,zp,arrive,shift,refOdds,ratio⟩ := lift_from_center cp odds last
  have sp : 0 < s := by have := shortcutOddCount_le s z; omega
  have refOdd : ¬Even z := by
    intro even
    apply odd
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
    rw [shift,pow_succ]
    exact even.add (by exact ⟨2^i*w,by ring⟩)
  have refBound := shortcutSlope_mul_le_shortcutIterate s z
  rw [arrive] at refBound
  have zcap : z ≤ 97*2^(100*m) := calc
    z ≤ shortcutSlope s z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^s*C := refBound
    _ ≤ 2^(100*m)*97 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) small
    _ = 97*2^(100*m) := Nat.mul_comm ..
  have member : z ∈ references m C :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,zcap⟩,refOdd,s,by omega,arrive,refOdds⟩
  have lifted : B*z ≤ 6*shortcutStep^[e] y := by
    apply Nat.le_of_mul_le_mul_left _ cp
    calc
      C*(B*z) = (C*B)*z := (Nat.mul_assoc ..).symm
      _ ≤ (6*(C+3^(10*m)*w))*z := Nat.mul_le_mul_right _ scale
      _ = 6*((C+3^(10*m)*w)*z) := Nat.mul_assoc ..
      _ ≤ 6*(C*shortcutStep^[e] y) := Nat.mul_le_mul_left _ ratio
      _ = C*(6*shortcutStep^[e] y) := by ring
  have growth := prefix_growth yp paid ((Nat.pow_le_pow_right (by decide : 0 < 3) (show e ≤ n by omega)).trans large) lifted
  have residue := prefix_residue e y
  dsimp only at residue
  rw [shift] at residue
  exact mem_biUnion.mpr ⟨z,member,mem_biUnion.mpr
    ⟨e,mem_range.mpr (by omega),mem_biUnion.mpr ⟨y%2^e,mem_range.mpr (Nat.mod_lt _ (by positivity)),
    mem_filter.mpr ⟨mem_range.mpr ht,growth,by rwa [suffixLength_eq cp arrive refOdds]⟩⟩⟩⟩

def ShortPath (m t : ℕ) : Prop :=
  let B := parent m (term m t)
  ∃ y j : ℕ, 0 < y ∧ 196609*y ≤ B ∧ j ≤ 100*m ∧ shortcutStep^[j] y = 9*B-1

noncomputable def accepts (m : ℕ) : Finset ℕ := by
  classical
  exact (range (count m)).filter (ShortPath m)

private theorem cover {m t u : ℕ} (hm : 4 ≤ m) (ht : t < count m) (path : ShortPath m t) :
    let B := parent m (term m t)
    let v := u+2^(1000*m+110)*t
    6*B-1 = 32+3^(10*m)*v → 2*(9*B-1) = 97+3^(10*m)*(3*v) →
    t ∈ centerIndices m 1 u (suffixLength 32 (10*m)) (references m 32) ∪
      centerIndices m 3 u (suffixLength 97 (10*m)) (references m 97) := by
  classical
  intro B v ph₁ ph₂
  obtain ⟨y,j,yp,paid,clock,hit⟩ := path
  change 196609*y ≤ B at paid
  change shortcutStep^[j] y = 9*B-1 at hit
  have Bbig : 10 ≤ B := by dsimp [B,parent]; omega
  obtain ⟨wlo,_,phase⟩ := (member_iff hm).mpr ⟨t,ht,rfl⟩
  have wp : 0 < term m t := (by unfold firstBound; positivity : 0 < firstBound m).trans_le wlo
  have addr := (address (by omega : 1 ≤ m) phase).1
  have target : 2^(1000*m) ≤ 9*B-1 := calc
    2^(1000*m) ≤ 2^(1000*m)*term m t := Nat.le_mul_of_pos_right _ wp
    _ = 77+2187*index m (term m t) := addr
    _ ≤ 9*B-1 := by dsimp [B,parent]; omega
  have ys : 3^j ≤ y := source_size ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*j ≤ 1000*m by omega)).trans (target.trans_eq hit.symm))
  cases j
  case zero => change y = 9*B-1 at hit; omega
  case succ n =>
    let Z := shortcutStep^[n] y
    have step : shortcutStep Z = 9*B-1 := by simpa only [Z,iterate_succ_apply'] using hit
    have size : 3^n ≤ y := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans ys
    by_cases even : Even Z
    · apply mem_union_right
      rw [shortcutStep,if_pos even] at step
      have parity := Nat.even_iff.mp even
      have ez : Z = 2*(9*B-1) := by omega
      exact mem_center (by omega : 0 < m) ht (by decide : 0 < 97) (by decide) yp paid (by omega : 97*y < Z) (by omega : 97*B ≤ 6*Z) size (by omega) (ez.trans ph₂) rfl
    · apply mem_union_left
      rw [shortcutStep,if_neg even] at step
      have parity := mt Nat.even_iff.mpr even
      have ez : Z = 6*B-1 := by omega
      apply mem_center (by omega : 0 < m) ht (by decide : 0 < 32) (by decide) yp paid (by omega : 32*y < Z) (by omega : 32*B ≤ 6*Z) size (by omega) _ rfl
      simpa only [one_mul] using ez.trans ph₁

private theorem positive_ref {m C z : ℕ} (hz : z ∈ references m C) : 1 ≤ z :=
  (mem_Icc.mp (mem_filter.mp hz).1).1

private noncomputable def factor : ℝ :=
  6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - WideShortClockCount.ρ)⁻¹

private theorem center_weight {m c u C : ℕ} (hm : 4 ≤ m) (coef : c=1 ∨ c=3) :
    ((centerIndices m c u (suffixLength C (10*m)) (references m C)).card:ℝ) ≤
      (count m:ℝ) * (factor * ∑ z ∈ references m C, WideShortClockCount.w z) := by
  apply (center_bound hm coef _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact sum_le_sum fun z hz => WideShortClockCount.prefix_sum_bound z (positive_ref hz) _

/-- Each positive reference start is counted for the suffix beginning at its first odd input.
Its contribution is bounded by the original two-center weight. -/
theorem short_weighted {m : ℕ} (hm : 4 ≤ m) :
    ((accepts m).card:ℝ) ≤ (count m:ℝ) *
      (6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - WideShortClockCount.ρ)⁻¹ *
        (∑ z ∈ references m 32, WideShortClockCount.w z +
          ∑ z ∈ references m 97, WideShortClockCount.w z)) := by
  classical
  obtain ⟨u,ph⟩ := WidePaidShortClasses.center_phases (by omega : 1 ≤ m)
  let A := centerIndices m 1 u (suffixLength 32 (10*m)) (references m 32)
  let B := centerIndices m 3 u (suffixLength 97 (10*m)) (references m 97)
  have incl : accepts m ⊆ A ∪ B := by
    intro t ht
    have entry := mem_filter.mp ht
    exact cover hm (mem_range.mp entry.1) entry.2 (ph t).1 (ph t).2
  have size : ((accepts m).card:ℝ) ≤ (A.card:ℝ)+B.card := by
    exact_mod_cast (card_le_card incl).trans (card_union_le A B)
  have a := center_weight (u := u) (C := 32) hm (Or.inl rfl : (1:ℕ)=1 ∨ 1=3)
  have b := center_weight (u := u) (C := 97) hm (Or.inr rfl : (3:ℕ)=1 ∨ 3=3)
  exact size.trans ((add_le_add a b).trans_eq (by unfold factor; ring))

/-- Less than one percent of the actual indices admit an affordable source at any short clock. -/
theorem short_count {m : ℕ} (hm : 4 ≤ m) : 100*(accepts m).card < count m := by
  have mass := WideShortClockCount.short_clock_constant_lt (references m 32) (references m 97)
    (fun _ hz => positive_ref hz) (fun _ hz => positive_ref hz)
  have positive : (0:ℝ) < count m := by
    exact_mod_cast (by positivity : 0 < 2^(200*m)).trans_le (count_lower hm)
  have bound := (short_weighted hm).trans_lt (mul_lt_mul_of_pos_left mass positive)
  exact_mod_cast (by linarith only [bound] : (100:ℝ)*(accepts m).card < count m)

#print axioms short_weighted
#print axioms short_count

end CollatzConjecture.WidePaidShortPhysical
