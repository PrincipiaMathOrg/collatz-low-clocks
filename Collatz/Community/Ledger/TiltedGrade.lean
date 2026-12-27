import Collatz.Community.Ledger.PairClockApplications
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tilted occupation of a nonzero signed grade

The first arm has odd probability 3/4. Use the signed Green function and
an offset correction at the target to control every physical clock.
The grade is never folded. The last section bounds the inverse square
sum over actual affine starts, including the 3199029553 family. It
overcounts consistent cells by all words at the correct grade.
-/

namespace CollatzConjecture.TiltedGrade
open PairClockTail
noncomputable section

/-- Green function of the grade walk at odd-offset updates.
The probability of moving up is 1/4 and that of moving down is 3/4. -/
def G (g e : ℤ) : ℝ := 2 * (1/3:ℝ)^((g-e).toNat)

theorem G_nonneg (g e : ℤ) : 0 ≤ G g e := by
  unfold G
  positivity

theorem G_le (g e : ℤ) : G g e ≤ 2 := by
  unfold G
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem G_self (g : ℤ) : G g g = 2 := by simp [G]

theorem G_step (g e : ℤ) :
    G g e = (G g (e+1) + 3*G g (e-1))/4 + (if e=g then 1 else 0) := by
  rcases lt_trichotomy e g with h | rfl | h
  · have down : (g-(e-1)).toNat = (g-e).toNat + 1 := by omega
    have up : (g-e).toNat = (g-(e+1)).toNat + 1 := by omega
    simp only [G,ite_eq_right h.ne,down,up,pow_succ]
    ring
  · rw [G_self]
    have lo : (e-(e-1)).toNat = 1 := by omega
    have hi : (e-(e+1)).toNat = 0 := by omega
    norm_num [G,lo,hi]
  · have here : (g-e).toNat = 0 := by omega
    have lo : (g-(e-1)).toNat = 0 := by omega
    have hi : (g-(e+1)).toNat = 0 := by omega
    norm_num [G,here,lo,hi,h.ne']

theorem branches_odd (x : State) (h : ¬Even x.2) :
    (left x).1 = x.1+1 ∧ (right x).1 = x.1-1 := by
  rcases x with ⟨e,d⟩
  change ¬Even d at h
  rcases e with (_ | k) | (_ | k) <;>
    simp [left,right,AffinePairAbsorptionKernel.step,h]
  omega

theorem branches_even (x : State) (h : Even x.2) :
    (left x).1 = x.1 ∧ (right x).1 = x.1 := by
  rcases x with ⟨e,d⟩
  change Even d at h
  cases e <;> simp [left,right,AffinePairAbsorptionKernel.step,h]

#print axioms G_nonneg
#print axioms G_le
#print axioms G_self
#print axioms G_step
#print axioms branches_odd
#print axioms branches_even
end
end CollatzConjecture.TiltedGrade

/-!
# Delay at a positive grade under the 1:3 tilt

Below saturation, halving on the left costs exactly one unit, so
the fair drift already controls the right branch separately. At
saturation at most one child stays saturated. Two extra units in
the saturated value pay for the larger branch probability.
-/
namespace CollatzConjecture.TiltedGrade
open PairClockTail
noncomputable section

def valuation (n : ℕ) : ℕ := 1 + (if Even n then 1 else 0) + n.factorization 2

theorem valuation_spec (n : ℕ) (h : 0<n) :
    (2:ℤ)^valuation n ∣ 3^n-1 ∧ ¬(2:ℤ)^(valuation n+1) ∣ 3^n-1 := by
  by_cases e : Even n
  · have gt : 1 < (3:ℕ)^n := Nat.one_lt_pow h.ne' (by decide)
    have val : ((3:ℕ)^n-1).factorization 2 = valuation n := by
      have t := Nat.multiplicity_pow_two_sub_one (by decide : 1<3) (by decide) h.ne' e
      simp only [Nat.multiplicity_eq_factorization Nat.prime_two,
        show (3+1:ℕ)=2^2 by decide,show (3-1:ℕ)=2 by decide,
        Nat.prime_two.factorization_pow,Finsupp.single_eq_same,Nat.prime_two.factorization_self] at t
      rw [valuation,ite_eq_left e]
      omega
    have spec (j : ℕ) : (2:ℤ)^j ∣ 3^n-1 ↔ j ≤ valuation n := by
      rw [←val,←Nat.prime_two.pow_dvd_iff_le_factorization (by omega : (3:ℕ)^n-1≠0),
        ←Int.natCast_dvd_natCast,Int.natCast_sub gt.le]
      push_cast
      rfl
    exact ⟨(spec _).mpr le_rfl,mt (spec _).mp (Nat.not_succ_le_self _)⟩
  have f : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt even_iff_two_dvd.mpr e)
  have r : (3:ℤ)^n%4 = 3 := by
    obtain ⟨m,rfl⟩ := Nat.not_even_iff_odd.mp e
    have mod4 (j : ℕ) : ((3:ℤ)^2)^j%4 = 1 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ];omega
    rw [pow_succ,pow_mul,Int.mul_emod,mod4]
    decide
  rw [valuation,ite_eq_right e,f]
  norm_num
  omega

def biasedDelay (x : State) : ℝ :=
  if level x=0 then 0 else
    if (2:ℤ)^valuation (level x) ∣ x.2 then (valuation (level x) : ℝ)+3
    else (x.2.natAbs.factorization 2 : ℝ)

theorem bd_nonneg (x : State) : 0 ≤ biasedDelay x := by
  unfold biasedDelay
  split_ifs <;> positivity

private theorem at_level (x : State) (h : 0 < level x) :
    delay x = ((if (2:ℤ)^valuation (level x) ∣ x.2 then valuation (level x)+1
      else x.2.natAbs.factorization 2 : ℕ) : ℝ) := by
  rw [delay,ite_eq_right h.ne']
  rfl

private theorem compare (x : State) (h : 0 < level x) :
    (delay x = (valuation (level x) : ℝ) + 1 ∧ biasedDelay x = delay x + 2) ∨
    (delay x ≤ (valuation (level x) : ℝ) ∧ biasedDelay x = delay x) := by
  rw [biasedDelay,ite_eq_right h.ne',at_level x h]
  by_cases s : (2:ℤ)^valuation (level x) ∣ x.2
  · left
    rw [ite_eq_left s,ite_eq_left s,Nat.cast_add,Nat.cast_one]
    exact ⟨rfl,by ring⟩
  right
  rw [ite_eq_right s,ite_eq_right s]
  have nz : x.2 ≠ 0 := by intro z;rw [z] at s;exact s (dvd_zero _)
  have lt : x.2.natAbs.factorization 2 < valuation (level x) := by
    by_contra! no
    apply s
    have u := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : x.2.natAbs≠0)).mpr no
    rw [←Int.natCast_dvd] at u
    push_cast at u
    exact u
  exact ⟨by exact_mod_cast lt.le,rfl⟩

theorem bd_le (x : State) (h : 0 < level x) :
    biasedDelay x ≤ (valuation (level x) : ℝ) + 3 := by
  rcases compare x h with a|a <;> linarith

theorem bd_odd (x : State) (h : 0 < level x) (ho : ¬Even x.2) : biasedDelay x = 0 := by
  have d := delay_odd x h ho
  rcases compare x h with a|a
  · linarith [Nat.cast_nonneg (α:=ℝ) (valuation (level x))]
  exact a.2.trans d

private theorem left_drop (x : State) (h : 0 < level x) (he : Even x.2)
    (small : delay x ≤ (valuation (level x) : ℝ)) :
    delay x = delay (left x) + 1 := by
  have hl := (level_even x he).1
  have ld : x.2=2*(left x).2 := by
    have m : (left x).2=x.2/2 := by simp [left,AffinePairAbsorptionKernel.step,he]
    rw [m]
    rw [Int.even_iff] at he
    omega
  have nd : ¬(2:ℤ)^valuation (level x) ∣ x.2 := by
    intro d
    rw [at_level x h,ite_eq_left d,Nat.cast_add,Nat.cast_one] at small
    linarith
  have nl : ¬(2:ℤ)^valuation (level x) ∣ (left x).2 :=
    fun l => nd (ld.symm ▸ l.mul_left 2)
  have nz : (left x).2.natAbs ≠ 0 := by
    intro z
    exact nl (by rw [show (left x).2=0 by omega];exact dvd_zero _)
  have v : x.2.natAbs.factorization 2 = 1+(left x).2.natAbs.factorization 2 := by
    rw [ld,Int.natAbs_mul,Nat.factorization_mul (by decide) nz,Finsupp.add_apply]
    exact congrArg (· + (left x).2.natAbs.factorization 2) Nat.prime_two.factorization_self
  rw [at_level x h,at_level (left x) (by omega),hl,ite_eq_right nd,ite_eq_right nl,v]
  simp [add_comm]

theorem bd_even (x : State) (h : 0 < level x) (he : Even x.2) :
    (biasedDelay (left x) + 3*biasedDelay (right x)) / 4 + 1 ≤ biasedDelay x := by
  obtain ⟨hl,hr⟩ := level_even x he
  have a := compare (left x) (by omega)
  have b := compare (right x) (by omega)
  rw [hl] at a
  rw [hr] at b
  have d := delay_even x h he
  rcases compare x h with ⟨s,z⟩|⟨s,z⟩
  · rcases a with a|a <;> rcases b with b|b <;> linarith
  have := left_drop x h he s
  rcases a with a|a <;> rcases b with b|b <;> linarith

#print axioms valuation_spec
#print axioms bd_nonneg
#print axioms bd_le
#print axioms bd_odd
#print axioms bd_even
end
end CollatzConjecture.TiltedGrade

namespace CollatzConjecture.TiltedGrade
open PairClockTail AffinePairAbsorptionKernel Finset
noncomputable section

/-- Grade distribution when the driving arm has odds of three to one for an odd bit. -/
def mass (g : ℤ) : ℕ → State → ℝ
  | 0, x => if x.1 = g then 1 else 0
  | n+1, x => (mass g n (left x) + 3 * mass g n (right x)) / 4

private theorem split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N * 2), f j) =
      (∑ j ∈ range N, f (2*j)) + ∑ j ∈ range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N prev =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, prev, sum_range_succ, sum_range_succ,
      Nat.mul_comm N 2]
    ring

private def weighted (g : ℤ) (n : ℕ) (x : State) (z : ℕ) : ℝ :=
  if (run x.1 x.2 z n).1 = g then (3:ℝ)^shortcutOddCount n z / 4^n else 0

private theorem branch (g : ℤ) (n : ℕ) (x : State) (a b j : ℕ) :
    weighted g (n+1) x (2*(a*j)+b) =
    ((3:ℝ)^(b%2) / 4) * weighted g n (if b%2 = 0 then left x else right x)
      (((if b%2 = 0 then 1 else 3) * a) * j + shortcutStep b) := by
  have parity : (2*(a*j)+b)%2 = b%2 := by omega
  have state : step x.1 x.2 ((2*(a*j)+b:ℕ):ℤ) = if b%2 = 0 then left x else right x := by
    split
    · have he : Even ((2*(a*j)+b:ℕ):ℤ) := by rw [Int.even_iff]; omega
      simp only [step, left, he, show Even (0:ℤ) by decide, ↓reduceIte]
    · have ho : ¬Even ((2*(a*j)+b:ℕ):ℤ) := by rw [Int.even_iff]; omega
      simp only [step, right, ho, show ¬Even (1:ℤ) by decide, ↓reduceIte]
  have val : shortcutStep (2*(a*j)+b) =
      ((if b%2 = 0 then 1 else 3) * a) * j + shortcutStep b := by
    rw [Nat.add_comm, shortcutStep_add_two_mul, mul_assoc, Nat.add_comm]
  unfold weighted
  rw [run, state, cast_shortcut, shortcutOddCount_succ_mod, parity, val, pow_add, pow_succ]
  split_ifs <;> ring

private theorem weighted_sum (g : ℤ) (n : ℕ) (x : State) (a b : ℕ) (ha : Odd a) :
    (∑ j ∈ range (2^n), weighted g n x (a*j+b)) = mass g n x := by
  induction n generalizing x a b with
  | zero => simp [weighted, run, mass, shortcutOddCount]
  | succ n ih =>
    have half (c : ℕ) :
        (∑ j ∈ range (2^n), weighted g (n+1) x (2*(a*j)+c)) =
          ((3:ℝ)^(c%2) / 4) * mass g n (if c%2 = 0 then left x else right x) := by
      simp only [branch, ← mul_sum]
      rw [ih]
      split <;> exact Odd.mul (by decide) ha
    have even (j : ℕ) : a*(2*j)+b = 2*(a*j)+b := by ring
    have odd (j : ℕ) : a*(2*j+1)+b = 2*(a*j)+(a+b) := by ring
    rw [pow_succ, split_sum]
    simp only [even, odd, half]
    have par := Nat.odd_iff.mp ha
    rw [mass]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (a+b)%2 = 1 by omega]
      simp only [↓reduceIte, one_ne_zero]
      ring
    · rw [h, show (a+b)%2 = 0 by omega]
      simp only [↓reduceIte, one_ne_zero]
      ring

/-- Every odd affine stride reads the same tilted parity tree, with the
physical target determined by the signed difference of the two odd counts. -/
theorem mass_physical (g : ℤ) (n : ℕ) (x : State) (a b : ℕ) (ha : Odd a) (Y : ℕ → ℕ)
    (h : ∀ t ∈ range (2^n), Inv x.1 x.2 ((a*t+b:ℕ):ℤ) (Y t : ℤ)) :
    mass g n x = ∑ t ∈ range (2^n),
      if x.1 + (shortcutOddCount n (Y t):ℤ) - (shortcutOddCount n (a*t+b):ℤ) = g
      then (3:ℝ)^shortcutOddCount n (a*t+b) / 4^n else 0 := by
  rw [← weighted_sum g n x a b ha]
  refine sum_congr rfl fun t ht => ?_
  rw [weighted, run_grade n _ _ _ _ (h t ht)]

end
end CollatzConjecture.TiltedGrade

namespace CollatzConjecture.TiltedGrade
open PairClockTail Finset
noncomputable section

def cap (g : ℤ) : ℝ := valuation g.natAbs + (4 : ℝ)

private theorem cap_big (g : ℤ) : 4 ≤ cap g := by unfold cap; simp

/-- The walk pays a complete residence per embedded visit. At the target
only the current residence is charged at the actual remaining delay. -/
def budget (g : ℤ) (x : State) : ℝ :=
  if x.1 = g then cap g + 1 + biasedDelay x else cap g * G g x.1

theorem budget_nonneg (g : ℤ) (x : State) : 0 ≤ budget g x := by
  have hc : 0 ≤ cap g := by linarith [cap_big g]
  unfold budget
  split
  · linarith [bd_nonneg x]
  · exact mul_nonneg hc (G_nonneg _ _)

theorem budget_le {g : ℤ} (hg : g ≠ 0) (x : State) :
    budget g x ≤ cap g * G g x.1 := by
  unfold budget
  split
  · rename_i h
    rw [h,G_self]
    have up := bd_le x (by unfold level; omega)
    rw [level,h] at up
    unfold cap
    linarith
  · exact le_rfl

theorem budget_step {g : ℤ} (hg : g ≠ 0) (x : State) :
    (if x.1 = g then (1:ℝ) else 0) +
    (budget g (left x) + 3 * budget g (right x))/4 ≤ budget g x := by
  have l := budget_le hg (left x)
  have r := budget_le hg (right x)
  by_cases he : Even x.2
  · obtain ⟨a,b⟩ := branches_even x he
    by_cases ht : x.1 = g
    · have d := bd_even x (by unfold level; omega) he
      simp only [budget,a,b,ht,ite_true]
      linarith
    · rw [a] at l
      rw [b] at r
      rw [ite_eq_right ht, budget.eq_def g x, ite_eq_right ht]
      linarith
  · obtain ⟨a,b⟩ := branches_odd x he
    rw [a] at l
    rw [b] at r
    have w := congrArg (fun t => cap g * t) (G_step g x.1)
    by_cases ht : x.1 = g
    · rw [ite_eq_left ht, budget.eq_def g x, ite_eq_left ht, bd_odd x (by unfold level; omega) he]
      rw [ite_eq_left ht,ht,G_self] at w
      rw [ht] at l r
      linarith
    · rw [ite_eq_right ht] at w
      rw [ite_eq_right ht, budget.eq_def g x, ite_eq_right ht]
      linarith

theorem mass_nonneg (g : ℤ) (n : ℕ) (x : State) : 0 ≤ mass g n x := by
  induction n generalizing x with
  | zero => simp only [mass]; split <;> norm_num
  | succ n ih =>
    rw [mass]
    exact div_nonneg (add_nonneg (ih _) (mul_nonneg (by norm_num) (ih _))) (by norm_num)

theorem occupation {g : ℤ} (hg : g ≠ 0) (n : ℕ) (x : State) :
    ∑ j ∈ range n, mass g j x ≤ budget g x := by
  induction n generalizing x with
  | zero => simpa using budget_nonneg g x
  | succ n ih =>
    rw [sum_range_succ']
    simp only [mass,div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum]
    linarith only [ih (left x),ih (right x),budget_step hg x]

theorem occupation_cap {g : ℤ} (hg : g ≠ 0) (n : ℕ) (x : State) :
    ∑ j ∈ range n, mass g j x ≤ 2 * cap g := by
  apply (occupation hg n x).trans
  rw [mul_comm]
  exact (budget_le hg x).trans (mul_le_mul_of_nonneg_left (G_le _ _) (by linarith [cap_big g]))

theorem occupation_series {g : ℤ} (hg : g ≠ 0) (x : State) :
    Summable (fun j => mass g j x) ∧ (∑' j, mass g j x) ≤ 2 * cap g := by
  have h := summable_of_sum_range_le (f:=fun j => mass g j x)
    (fun j => mass_nonneg _ j _) (fun n => occupation_cap hg n x)
  exact ⟨h,le_of_tendsto h.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => occupation_cap hg n x)⟩

#print axioms occupation_series
end
end CollatzConjecture.TiltedGrade

namespace CollatzConjecture.TiltedGrade
open PairClockTail AffinePairAbsorptionKernel Finset
noncomputable section

/-- The inverse-square charge at a physical clock. Subtraction in the
exponent of the first denominator truncates at zero. -/
def fee (g : ℤ) (x : State) (a b : ℕ) (Y : ℕ → ℕ) (p : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range (2^n),
    if x.1 + (shortcutOddCount n (Y t):ℤ) - (shortcutOddCount n (a*t+b):ℤ) = g then
      1 / (3:ℝ)^(19 + shortcutOddCount n (a*t+b) - p) /
        (c * 2^n / 3^shortcutOddCount n (a*t+b))^2
    else 0

private theorem fee_point (n h p : ℕ) {c : ℝ} (hc : 0 < c) :
    1 / (3:ℝ)^(19+h-p) / (c * 2^n / 3^h)^2 ≤
      3^h / 4^n * (3^p / (3^19 * c^2)) := by
  have trunc : (3:ℝ)^19 * 3^h / 3^p ≤ 3^(19+h-p) := by
    rw [div_le_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 1 / ((3:ℝ)^19 * 3^h / 3^p) / (c * 2^n / 3^h)^2 :=
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) trunc) (by positivity)
    _ = _ := by
      rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
      field_simp

theorem fee_le_mass (g : ℤ) (x : State) (a b : ℕ) (ha : Odd a) (Y : ℕ → ℕ)
    (h : ∀ t, Inv x.1 x.2 ((a*t+b:ℕ):ℤ) (Y t : ℤ)) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) :
    fee g x a b Y p c n ≤ mass g n x * (3^p / (3^19 * c^2)) := by
  rw [fee, mass_physical g n x a b ha Y (fun t _ => h t), sum_mul]
  refine sum_le_sum fun t _ => ?_
  split
  · exact fee_point n _ p hc
  · rw [zero_mul]

/-- The inverse second moment is summable on each nonzero signed grade. -/
theorem fee_series {g : ℤ} (hg : g ≠ 0) (x : State) (a b : ℕ) (ha : Odd a) (Y : ℕ → ℕ)
    (h : ∀ t, Inv x.1 x.2 ((a*t+b:ℕ):ℤ) (Y t : ℤ)) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fee g x a b Y p c) ∧
      (∑' n, fee g x a b Y p c n) ≤ 2 * cap g * (3^p / (3^19 * c^2)) := by
  obtain ⟨hs, hb⟩ := occupation_series hg x
  have hs' := hs.mul_right (3^p / (3^19 * c^2))
  have bound := fee_le_mass g x a b ha Y h p hc
  have nn (n : ℕ) : 0 ≤ fee g x a b Y p c n := by
    refine sum_nonneg fun t _ => ?_
    split <;> positivity
  have summ := Summable.of_nonneg_of_le nn bound hs'
  refine ⟨summ, (summ.tsum_le_tsum bound hs').trans ?_⟩
  rw [hs.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

def fee319 (g : ℤ) (p : ℕ) (c : ℝ) : ℕ → ℝ :=
  fee g (6, -496) (3^19) 3199029553 (fun t => 729 * (3^19*t + 3199029553) - 496) p c

theorem fee319_series {g : ℤ} (hg : g ≠ 0) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fee319 g p c) ∧
      (∑' n, fee319 g p c n) ≤ 2 * cap g * (3^p / (3^19 * c^2)) := by
  unfold fee319
  refine fee_series hg _ _ _ (by decide) _ (fun t => ?_) p hc
  change ((729 * (3^19*t + 3199029553) - 496 : ℕ):ℤ) -
    3^6 * ((3^19*t + 3199029553:ℕ):ℤ) = -496
  rw [show (3:ℤ)^6 = 729 by norm_num]
  generalize 3^19*t = u
  omega

end
end CollatzConjecture.TiltedGrade

#print axioms CollatzConjecture.TiltedGrade.fee319_series
