import Collatz.Community.Ledger.GapCriterionAncestor
import Collatz.Community.Ledger.AdjacentMergeRow18717

/-! The least predecessor of a phase-zero merged endpoint with its visible
odd budget, irrespective of the number of halvings. -/
namespace CollatzConjecture.OriginalSparsePhaseZeroBudget

open Function GapCriterionAncestor

private theorem odd_count_le (j y : ℕ) : od j y ≤ j := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [od_succ]
    have bound := ih (shortcutStep y)
    split_ifs <;> omega

private theorem odd_step_twice {y : ℕ} (odd : y % 2 = 1) :
    2*shortcutStep y = 3*y+1 := by
  have notEven : ¬ Even y := by rw [Nat.even_iff]; omega
  change 2*(if Even y then y/2 else (3*y+1)/2) = _
  rw [if_neg notEven]
  omega

private theorem even_step_twice {y : ℕ} (even : y % 2 = 0) :
    2*shortcutStep y = y := by
  change 2*(if Even y then y/2 else (3*y+1)/2) = _
  rw [if_pos (Nat.even_iff.mpr even)]
  omega

/-- The endpoint is bounded by putting the same number of halves before
all the odds. The induction uses only the actual chronological orbit. -/
theorem iterate_affine_upper (j y : ℕ) :
    2^j*(shortcutStep^[j] y+1) ≤ 3^(od j y)*(y+2^(j-od j y)) := by
  induction j generalizing y with
  | zero => simp [od]
  | succ j ih =>
    rw [iterate_succ_apply, od_succ]
    let o := od j (shortcutStep y)
    let e := j-o
    have ho : o ≤ j := odd_count_le j (shortcutStep y)
    have he : 1 ≤ 2^e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have bound := Nat.mul_le_mul_left 2 (ih (shortcutStep y))
    change 2*(2^j*(shortcutStep^[j] (shortcutStep y)+1)) ≤
      2*(3^o*(shortcutStep y+2^e)) at bound
    by_cases odd : y%2=1
    · rw [if_pos odd, show j+1-(1+o)=e by dsimp [e]; omega]
      rw [show 1+o=o+1 by omega, pow_succ]
      calc
        2^(j+1)*(shortcutStep^[j] (shortcutStep y)+1) =
            2*(2^j*(shortcutStep^[j] (shortcutStep y)+1)) := by rw [pow_succ]; ac_rfl
        _ ≤ 2*(3^o*(shortcutStep y+2^e)) := bound
        _ = 3^o*(2*shortcutStep y+2*2^e) := by ring
        _ ≤ 3^o*(3*(y+2^e)) := Nat.mul_le_mul_left _ (by rw [odd_step_twice odd]; omega)
        _ = 3^o*3*(y+2^e) := by ring
    · have even : y%2=0 := by omega
      rw [if_neg odd, zero_add, show j+1-o=e+1 by dsimp [e]; omega]
      calc
        2^(j+1)*(shortcutStep^[j] (shortcutStep y)+1) =
            2*(2^j*(shortcutStep^[j] (shortcutStep y)+1)) := by rw [pow_succ]; ac_rfl
        _ ≤ 2*(3^o*(shortcutStep y+2^e)) := bound
        _ = 3^o*(2*shortcutStep y+2*2^e) := by ring
        _ = 3^o*(y+2^(e+1)) := by rw [even_step_twice even, pow_succ]; ring

private theorem last_two_odd (r y : ℕ) (allOdd : od (r+2) y=r+2) :
    ∃ a, a%2=1 ∧ shortcutStep a%2=1 ∧ shortcutStep (shortcutStep a)=shortcutStep^[r+2] y := by
  induction r generalizing y with
  | zero =>
    simp only [zero_add, od] at allOdd
    split_ifs at allOdd with first second <;> try omega
    exact ⟨y,first,second,rfl⟩
  | succ r ih =>
    change od (r+2+1) y=r+2+1 at allOdd
    rw [od_succ] at allOdd
    have full : od (r+2) (shortcutStep y)=r+2 := by
      have bound := odd_count_le (r+2) (shortcutStep y)
      split_ifs at allOdd <;> omega
    obtain ⟨a, first, second, arrives⟩ := ih (shortcutStep y) full
    exact ⟨a,first,second,by rw [show r+1+2=r+2+1 by omega, iterate_succ_apply]; exact arrives⟩

private theorem no_all_odd {k q z j y : ℕ} (hk : 1≤k) (clock : 2≤j)
    (shape : 4*z+1=3^(k+1)*q) (hit : shortcutStep^[j] y=z) : od j y≠j := by
  intro allOdd
  obtain ⟨r, rfl⟩ : ∃ r, j=r+2 := ⟨j-2,by omega⟩
  obtain ⟨a, first, second, two⟩ := last_two_odd r y allOdd
  rw [hit] at two
  have one := odd_step_twice first
  have two' := odd_step_twice second
  rw [two] at two'
  have div : 3 ∣ 3^k*q := by
    obtain ⟨k',rfl⟩ : ∃ k', k=k'+1 := ⟨k-1,by omega⟩
    exact ⟨3^k'*q,by rw [pow_succ]; ring⟩
  obtain ⟨b, hb⟩ := div
  have shape' : 4*z+1=3*(3^k*q) := by rw [shape, pow_succ]; ring
  rw [hb] at shape'
  omega

private theorem rational_estimate (j y z : ℕ) (hit : shortcutStep^[j] y=z) :
    (z:ℚ)+1 ≤ ((3:ℚ)/2)^(od j y)*((y:ℚ)/(2:ℚ)^(j-od j y)+1) := by
  let o := od j y
  let e := j-o
  have je : j=e+o := by dsimp [e,o]; have := odd_count_le j y; omega
  have nat := iterate_affine_upper j y
  rw [hit] at nat
  have rat : (2:ℚ)^j*((z:ℚ)+1) ≤ (3:ℚ)^o*((y:ℚ)+(2:ℚ)^e) := by
    exact_mod_cast nat
  rw [je, pow_add] at rat
  calc
    (z:ℚ)+1 ≤ ((3:ℚ)^o*((y:ℚ)+(2:ℚ)^e))/((2:ℚ)^e*(2:ℚ)^o) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using rat)
    _ = ((3:ℚ)/2)^o*((y:ℚ)/(2:ℚ)^e+1) := by rw [div_pow]; field_simp

/-- Any pure predecessor of this meeting point using at most `k+1` odd
shortcuts is at least the canonical odd-tower donor. No clock cap is used. -/
theorem min_of_odd_budget {k q z j y : ℕ} (hk : 2≤k)
    (shape : 4*z+1=3^(k+1)*q) (hit : shortcutStep^[j] y=z)
    (budget : od j y≤k+1) : 2^k*q-1≤y := by
  by_contra! small
  let o := od j y
  let e := j-o
  have ho : o ≤ j := odd_count_le j y
  have cut : (y:ℚ)+2 ≤ (2:ℚ)^k*(q:ℚ) := by
    exact_mod_cast (by omega : y+2≤2^k*q)
  have bound := rational_estimate j y z hit
  change (z:ℚ)+1 ≤ ((3:ℚ)/2)^o*((y:ℚ)/(2:ℚ)^e+1) at bound
  have scale : ((3:ℚ)/2)^o*((y:ℚ)/(2:ℚ)^e+1) ≤
      ((3:ℚ)/2)^(k+1)*((2:ℚ)^k*(q:ℚ)/2) := by
    by_cases he : e=0
    · have one : o≤1 := by
        by_contra! long
        exact no_all_odd (by omega : 1≤k) (by omega) shape hit (by omega)
      have B₁ : ((3:ℚ)/2)^o ≤ (3:ℚ)/2 := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3/2) one
      have B₂ : (3:ℚ)/2 ≤ ((3:ℚ)/2)^(k+1)/2 := by
        have := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3/2) (by omega : 3≤k+1)
        norm_num at this
        linarith only [this]
      rw [he,pow_zero,div_one]
      calc
        _ ≤ (((3:ℚ)/2)^(k+1)/2)*((y:ℚ)+1) :=
          mul_le_mul_of_nonneg_right (B₁.trans B₂) (by positivity)
        _ = ((3:ℚ)/2)^(k+1)*(((y:ℚ)+1)/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [cut]) (by positivity)
    · have scaleO : ((3:ℚ)/2)^o ≤ ((3:ℚ)/2)^(k+1) :=
        pow_le_pow_right₀ (by norm_num) budget
      have leastEven : (2:ℚ)≤(2:ℚ)^e := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : 1≤e)
      have smallerDenom : (y:ℚ)/(2:ℚ)^e ≤ (y:ℚ)/2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) leastEven
      have scaleY : (y:ℚ)/(2:ℚ)^e+1 ≤ (2:ℚ)^k*(q:ℚ)/2 := by
        linarith only [smallerDenom,cut]
      exact mul_le_mul scaleO scaleY (by positivity) (by positivity)
  have target : ((3:ℚ)/2)^(k+1)*((2:ℚ)^k*(q:ℚ)/2)=(3:ℚ)^(k+1)*(q:ℚ)/4 := by
    rw [div_pow, pow_succ (2:ℚ) k]
    field_simp
    ring
  rw [target] at scale
  have exactEnd : 4*(z:ℚ)+1 = (3:ℚ)^(k+1)*(q:ℚ) := by exact_mod_cast shape
  linarith only [bound.trans scale, exactEnd]

private theorem phase_mod {k q : ℕ} (hk : 1≤k) (hx : (3^(k-1)*q)%4=1) :
    q%4=3^(k+1)%4 := by
  have bound : q%4<4 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_mod] at hx
  rw [show k+1=(k-1)+2 by omega, pow_add, Nat.mul_mod]
  rcases AdjacentMergeRow18717.three_pow_mod_four (k-1) with eq | eq <;>
    rw [eq] at hx ⊢ <;> norm_num at hx ⊢ <;> omega

/-- The two economical signed-odd starts give the affine endpoint pair. -/
theorem split_donors {k q s : ℕ} (hk : 2≤k) (shape : 4*s+1=3^(k-1)*q) :
    shortcutStep^[k+1] (2^(k-1)*q-1)=s ∧
      shortcutStep^[k+2] (2^k*q-1)=9*s+2 := by
  have hq : 0<q := by by_contra! closed; simp [show q=0 by omega] at shape
  have power : 0<2^(k-1)*q := by positivity
  have form : 2^k*q-2=2*(2^(k-1)*q-1) := by
    have twice : (2:ℕ)^k=2^(k-1)*2 := by
      conv_lhs => rw [show k=(k-1)+1 by omega, pow_succ]
    rw [twice, show 2^(k-1)*2*q=2*(2^(k-1)*q) by ring]
    omega
  have h₁ : (3^(k-1)*q-1)/4=s := by omega
  have h₂ : (3^(k-1)*q)%4=1 := by omega
  obtain ⟨lo,hi⟩ := AdjacentMergeRow18717.adjacent_split k q (by omega) (phase_mod (by omega) h₂)
  rw [h₁] at lo hi
  rw [show k+2=(k+1)+1 by omega, form, iterate_succ_apply, AdjacentMergeRow18717.step_even] at lo
  exact ⟨lo,hi⟩

theorem split_endpoint_shape {k q s : ℕ} (hk : 2≤k) (shape : 4*s+1=3^(k-1)*q) :
    4*(9*s+2)+1=3^(k+1)*q := by
  rw [show k+1=(k-1)+2 by omega, pow_add]
  norm_num
  nlinarith only [shape]

/-- The minimum is attained by the explicit orbit, with the claimed odd budget. -/
theorem minimum_attained {k q s : ℕ} (hk : 2≤k) (shape : 4*s+1=3^(k-1)*q) :
    shortcutStep^[k+2] (2^k*q-1)=9*s+2 ∧ od (k+2) (2^k*q-1)≤k+1 := by
  have hit := (split_donors hk shape).2
  have bound := odd_count_le (k+2) (2^k*q-1)
  have notFull := no_all_odd (by omega : 1≤k) (by omega) (split_endpoint_shape hk shape) hit
  exact ⟨hit,by omega⟩

#print axioms iterate_affine_upper
#print axioms min_of_odd_budget
#print axioms split_donors
#print axioms minimum_attained

end CollatzConjecture.OriginalSparsePhaseZeroBudget
