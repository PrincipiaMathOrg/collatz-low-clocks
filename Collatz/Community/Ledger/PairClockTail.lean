import Collatz.Community.Ledger.AffinePairAbsorptionKernel
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Sharp physical-clock survival for the affine-pair kernel

Part lean-6149a20a05af, based on n-f4a0c39a84 and n-07513ada43.
A finite-horizon proof for the exact step function in AffinePairAbsorptionKernel.
All expectations are finite recursions over fair bits. No independence between arms
is assumed. The combination of a radial Green potential and a distance bonus for
the compact states gives a single-step inequality at physical clocks.

* surv_eq_fraction and joint_bounds identify the measured events.
* clipped_bound bounds the time charged to one radial excursion.
* wallet_returns instantiates return_contract and return_sum on the actual chain.
* sharp gives the two-sided tail. uniform_tail allows a varying initial state.

An exceptional set of density zero can still contain a failing input. These
results support the direct merger and binary-column arguments. They do not
decide the two open steps.
-/

namespace CollatzConjecture.PairClockTail
noncomputable section
abbrev State := ℤ × ℤ
def left (x : State) : State := AffinePairAbsorptionKernel.step x.1 x.2 0
def right (x : State) : State := AffinePairAbsorptionKernel.step x.1 x.2 1
def level (x : State) : ℕ := x.1.natAbs
def energy (x : State) : ℝ := Real.sqrt ((x.2.natAbs : ℝ) / 3 ^ level x)
def waitCap (n : ℕ) : ℕ := 2 + (if Even n then 1 else 0) + n.factorization 2
def surv : ℕ → State → ℝ
  | 0, x => if x = (0,0) then 0 else 1
  | t+1, x => (surv t (left x) + surv t (right x)) / 2
end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

def Q (x : State) : ℝ := (9/10 : ℝ) ^ level x * energy x

theorem level_even (x : State) (he : Even x.2) :
    level (left x) = level x ∧ level (right x) = level x := by
  rcases x with ⟨e,D⟩
  change Even D at he
  cases e <;> simp [left,right,level,AffinePairAbsorptionKernel.step,he]

theorem level_odd (x : State) (ho : ¬Even x.2) :
    (level (left x) = level x + 1 ∧ level (right x) + 1 = level x) ∨
    (level (right x) = level x + 1 ∧ level (left x) + 1 = level x) ∨
    (level x = 0 ∧ level (left x) = 1 ∧ level (right x) = 1) := by
  rcases x with ⟨e,D⟩
  change ¬Even D at ho
  rcases e with (_ | k) | (_ | k) <;>
    simp [left,right,level,AffinePairAbsorptionKernel.step,ho]
  omega

private theorem energy_nonneg' (x : State) : 0 ≤ energy x := Real.sqrt_nonneg _

private theorem energy_sq' (x : State) :
    energy x ^ 2 = (x.2.natAbs : ℝ) / 3 ^ level x :=
  Real.sq_sqrt (by positivity)

private theorem energy_step {x y : State} (p q b : ℕ)
    (e : 3 ^ level y * (p : ℝ) = 3 ^ level x * (q : ℝ))
    (h : (2 : ℤ) * y.2.natAbs ≤ (q : ℤ) * x.2.natAbs + 2 * (b : ℤ) * 3 ^ level y)
    (a : ℝ) (ha : 0 ≤ a) (hp : (p : ℝ) ≤ 2 * a^2) :
    energy y ≤ a * energy x + (b : ℝ) := by
  have hr : (2 : ℝ) * y.2.natAbs ≤ (q : ℝ) * x.2.natAbs + 2 * (b : ℝ) * 3 ^ level y := by
    exact_mod_cast h
  have bound : 2 * energy y ^ 2 ≤ (p : ℝ) * energy x ^ 2 + 2 * (b : ℝ) := by
    rw [energy_sq', energy_sq']
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (3:ℝ)^level x),
      congrArg (fun t : ℝ => t * x.2.natAbs) e]
  have hx := energy_nonneg' x
  have bb : (b : ℝ) ≤ (b : ℝ)^2 := by
    exact_mod_cast (show b ≤ b^2 by nlinarith)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [bound, bb, mul_le_mul_of_nonneg_right hp (sq_nonneg (energy x)),
    show 0 ≤ a * energy x * (b : ℝ) by positivity]

private theorem even_estimates (x : State) (he : Even x.2) :
    energy (left x) ≤ (709 / 1000) * energy x ∧
    energy (right x) ≤ (49 / 40) * energy x + 1 := by
  obtain ⟨hl, hr⟩ := level_even x he
  constructor
  · have H : (2:ℤ) * (left x).2.natAbs ≤ 1 * (x.2.natAbs:ℤ) + 2 * 0 * 3 ^ level (left x) := by
      rcases x with ⟨e,D⟩
      change Even D at he
      simp [left,AffinePairAbsorptionKernel.step,he,abs_eq_max_neg]
      rw [Int.even_iff] at he
      omega
    simpa only [Nat.cast_zero, add_zero] using
      energy_step (x:=x) (y:=left x) 1 1 0 (by rw [hl]) H (709/1000) (by norm_num) (by norm_num)
  · have H : (2:ℤ) * (right x).2.natAbs ≤ 3 * (x.2.natAbs:ℤ) + 2 * 1 * 3 ^ level (right x) := by
      rw [hr]
      have hp : (1:ℤ) ≤ 3 ^ level x := one_le_pow₀ (by norm_num)
      rcases x with ⟨e,D⟩
      change Even D at he
      cases e <;> simp [right,level,AffinePairAbsorptionKernel.step,he,pow_succ,abs_eq_max_neg] at hp ⊢ <;> omega
    simpa only [Nat.cast_one] using
      energy_step (x:=x) (y:=right x) 3 3 1 (by rw [hr]) H (49/40) (by norm_num) (by norm_num)

private theorem odd_up {x y : State} (hy : y = left x ∨ y = right x)
    (ho : ¬Even x.2) (hl : level y = level x + 1) :
    energy y ≤ (709 / 1000) * energy x + 1 := by
  have H : (2:ℤ) * y.2.natAbs ≤ 3 * (x.2.natAbs:ℤ) + 2 * 1 * 3 ^ level y := by
    have hp : (1:ℤ) ≤ 3 ^ level y := one_le_pow₀ (by norm_num)
    generalize ht : (3:ℤ) ^ level y = z at hp ⊢
    clear ht
    rcases x with ⟨e,D⟩
    change ¬Even D at ho
    rcases hy with rfl|rfl <;> rcases e with (_ | k) | (_ | k) <;>
      simp [left,right,level,AffinePairAbsorptionKernel.step,ho,abs_eq_max_neg] at hl ⊢ <;> omega
  simpa only [Nat.cast_one] using energy_step (x:=x) (y:=y) 1 3 1
    (by rw [hl,pow_succ]; norm_num) H (709/1000) (by norm_num) (by norm_num)

private theorem odd_down {x y : State} (hy : y = left x ∨ y = right x)
    (ho : ¬Even x.2) (hl : level y + 1 = level x) :
    energy y ≤ (49 / 40) * energy x + 1 := by
  have H : (2:ℤ) * y.2.natAbs ≤ 1 * (x.2.natAbs:ℤ) + 2 * 1 * 3 ^ level y := by
    have hp : (1:ℤ) ≤ 3 ^ level y := one_le_pow₀ (by norm_num)
    rcases x with ⟨e,D⟩
    change ¬Even D at ho
    rcases hy with rfl|rfl <;> rcases e with (_ | k) | (_ | k) <;>
      simp [left,right,level,AffinePairAbsorptionKernel.step,ho,abs_eq_max_neg,pow_succ]
        at hp hl ⊢ <;> omega
  simpa only [Nat.cast_one] using energy_step (x:=x) (y:=y) 3 1 1
    (by rw [← hl,pow_succ]; norm_num) H (49/40) (by norm_num) (by norm_num)

theorem Q_even (x : State) (he : Even x.2) :
    (Q (left x) + Q (right x)) / 2 ≤ Q x + (9/10:ℝ)^level x := by
  obtain ⟨hl,hr⟩ := level_even x he
  obtain ⟨el,er⟩ := even_estimates x he
  unfold Q
  rw [hl,hr, ←mul_add, mul_div_assoc, ←mul_add_one]
  exact mul_le_mul_of_nonneg_left (by linarith [energy_nonneg' x]) (by positivity)

private theorem Q_jump {x y z : State}
    (hy : level y = level x + 1) (hz : level z + 1 = level x)
    (uy : energy y ≤ (709 / 1000) * energy x + 1)
    (dz : energy z ≤ (49 / 40) * energy x + 1) :
    (Q y + Q z) / 2 ≤ Q x + (9/10:ℝ)^(level x - 1) := by
  have e : ((9/10:ℝ) * ((9/10) * energy y) + energy z) / 2 ≤
      (9/10:ℝ) * energy x + 1 := by linarith [energy_nonneg' x]
  unfold Q
  rw [hy,← hz, Nat.add_sub_cancel, pow_succ,pow_succ, mul_assoc, mul_assoc, ←mul_add,
    mul_div_assoc, mul_assoc, ←mul_add_one]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem Q_odd (x : State) (h : 0 < level x) (ho : ¬Even x.2) :
    (Q (left x) + Q (right x)) / 2 ≤ Q x + (9/10:ℝ)^(level x - 1) := by
  rcases level_odd x ho with ⟨hl,hr⟩|⟨hr,hl⟩|⟨hx,_⟩
  · exact Q_jump hl hr (odd_up (Or.inl rfl) ho hl) (odd_down (Or.inr rfl) ho hr)
  · rw [add_comm]
    exact Q_jump hr hl (odd_up (Or.inr rfl) ho hr) (odd_down (Or.inl rfl) ho hl)
  · omega

theorem Q_zero_even (x : State) (h : level x = 0) (he : Even x.2) :
    (Q (left x) + Q (right x))/2 ≤ 97/100 * energy x := by
  obtain ⟨hl,hr⟩ := level_even x he
  have H : (2:ℤ) * (right x).2.natAbs ≤ 3 * (x.2.natAbs:ℤ) + 2 * 0 * 3 ^ level (right x) := by
    rcases x with ⟨e,D⟩
    change Even D at he
    have e0 : e = 0 := by change e.natAbs = 0 at h; omega
    subst e
    simp [right,AffinePairAbsorptionKernel.step,he,abs_eq_max_neg]
    rw [Int.even_iff] at he
    omega
  have er : energy (right x) ≤ (49 / 40) * energy x := by
    simpa only [Nat.cast_zero,add_zero] using
      energy_step (x:=x) (y:=right x) 3 3 0 (by rw [hr]) H (49/40) (by norm_num) (by norm_num)
  unfold Q
  rw [hl,hr,h,pow_zero]
  linarith [energy_nonneg' x, (even_estimates x he).1]

theorem Q_zero_odd (x : State) (h : level x = 0) (ho : ¬Even x.2) :
    (Q (left x) + Q (right x))/2 ≤ 2/3 * energy x + 1 := by
  have hl : level (left x) = level x + 1 := by
    rcases level_odd x ho with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩ <;> omega
  have hr : level (right x) = level x + 1 := by
    rcases level_odd x ho with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩ <;> omega
  unfold Q
  rw [hl,hr,h,zero_add,pow_one]
  linarith [energy_nonneg' x, odd_up (Or.inl rfl) ho hl, odd_up (Or.inr rfl) ho hr]

theorem energy_drift (x : State) :
    (energy (left x) + energy (right x)) / 2 ≤ 97/100 * energy x + 1 := by
  have hx := energy_nonneg' x
  by_cases he : Even x.2
  · obtain ⟨hl,hr⟩ := even_estimates x he
    linarith
  rcases level_odd x he with ⟨hl,hr⟩|⟨hr,hl⟩|⟨h,hl,hr⟩
  · linarith [odd_up (Or.inl rfl) he hl, odd_down (Or.inr rfl) he hr]
  · linarith [odd_up (Or.inr rfl) he hr, odd_down (Or.inl rfl) he hl]
  · have hl' : level (left x) = level x + 1 := by omega
    have hr' : level (right x) = level x + 1 := by omega
    linarith [odd_up (Or.inl rfl) he hl', odd_up (Or.inr rfl) he hr']


end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

private def twos (n : ℕ) : ℕ := 1 + (if Even n then 1 else 0) + n.factorization 2

private theorem twos_pos (n : ℕ) : 0 < twos n := by unfold twos; omega
private theorem cap_eq (n : ℕ) : waitCap n = twos n + 1 := by
  unfold waitCap twos
  omega

theorem waitCap_le (n : ℕ) (h : 0 < n) : waitCap n ≤ 2*n := by
  have v := Nat.factorization_lt 2 h.ne'
  by_cases h1 : n = 1
  · subst n
    simp [waitCap]
  unfold waitCap
  split <;> omega

private theorem three_mod (n : ℕ) :
    (3:ℤ)^n % 8 = if Even n then 1 else 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    simp only [Nat.even_iff] at ih ⊢
    split_ifs at ih ⊢ <;> omega

private theorem lifted (n : ℕ) (h : 0 < n) :
    ∃ z : ℤ, (3:ℤ)^n - 1 = 2^twos n * z ∧ z%2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have mod8 := three_mod n
    by_cases he : Even n
    · obtain ⟨m,rfl⟩ := he
      have hp : 0 < m := by omega
      obtain ⟨u,eu,ou⟩ := ih m (by omega) hp
      have fv : (m+m).factorization 2 = 1 + m.factorization 2 := by
        rw [←two_mul, Nat.factorization_mul (by decide) hp.ne',
          Finsupp.add_apply,Nat.prime_two.factorization_self]
      let k : ℕ := if Even m then 1 else 2
      have val : twos (m+m) = twos m + k := by
        unfold twos k
        rw [ite_eq_left (show Even (m+m) from ⟨m,rfl⟩),fv]
        split <;> omega
      have oth : ∃ v : ℤ, (3:ℤ)^m + 1 = 2^k*v ∧ v%2 = 1 := by
        have tm := three_mod m
        unfold k
        split
        · rename_i e
          rw [ite_eq_left e] at tm
          refine ⟨(3^m+1)/2,?_,?_⟩ <;> norm_num <;> omega
        · rename_i e
          rw [ite_eq_right e] at tm
          refine ⟨(3^m+1)/4,?_,?_⟩ <;> norm_num <;> omega
      obtain ⟨v,ev,ov⟩ := oth
      refine ⟨u*v,?_,by rw [Int.mul_emod,ou,ov];decide⟩
      rw [val,pow_add,pow_add]
      calc
        _ = ((3:ℤ)^m - 1) * (3^m + 1) := by ring
        _ = _ := by rw [eu,ev];ring
    · rw [ite_eq_right he] at mod8
      have fv : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (mt even_iff_two_dvd.mpr he)
      have val : twos n = 1 := by simp [twos,he,fv]
      rw [val,pow_one]
      exact ⟨(3^n-1)/2,by omega,by omega⟩

private theorem lift_dvd (n : ℕ) (h : 0 < n) :
    (2:ℤ)^twos n ∣ 3^n-1 ∧ ¬(2:ℤ)^(twos n+1) ∣ 3^n-1 := by
  obtain ⟨u,eq,hu⟩ := lifted n h
  refine ⟨⟨u,eq⟩,?_⟩
  rw [eq,pow_succ,mul_dvd_mul_iff_left (by positivity)]
  omega

private def waitAt (s : ℕ) (D : ℤ) : ℕ :=
  if (2:ℤ)^s ∣ D then s+1 else D.natAbs.factorization 2

private theorem dvd_at {D : ℤ} (h : D ≠ 0) (j : ℕ) :
    (2:ℤ)^j ∣ D ↔ j ≤ D.natAbs.factorization 2 := by
  rw [←Nat.prime_two.pow_dvd_iff_le_factorization (by omega : D.natAbs ≠ 0),←Int.natCast_dvd]
  push_cast
  rfl

private theorem waitAt_le (s : ℕ) (D : ℤ) : waitAt s D ≤ s+1 := by
  unfold waitAt
  split
  · exact le_rfl
  · rename_i h
    have hz : D ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    rw [dvd_at hz] at h
    omega

private theorem waitAt_lt {s j : ℕ} {D : ℤ} (le : j ≤ s)
    (no : ¬(2:ℤ)^j ∣ D) : waitAt s D < j := by
  have ne : D ≠ 0 := by rintro rfl; exact no (dvd_zero _)
  have nd : ¬(2:ℤ)^s ∣ D := fun h => no (dvd_trans (pow_dvd_pow 2 le) h)
  rw [waitAt,ite_eq_right nd]
  rw [dvd_at ne] at no
  omega

private theorem waitAt_even {s : ℕ} {D H L R : ℤ}
    (ld : D = 2*L) (rd : 3*D+H = 2*R)
    (hi : (2:ℤ)^s ∣ H) (lo : ¬ (2:ℤ)^(s+1) ∣ H) :
    waitAt s L + waitAt s R + 2 ≤ 2 * waitAt s D := by
  have up {j : ℕ} {x y : ℤ} (e : x = 2*y) (hy : (2:ℤ)^j ∣ y) :
      (2:ℤ)^(j+1) ∣ x := by
    rw [e,pow_succ']
    exact mul_dvd_mul_left _ hy
  by_cases hs : (2:ℤ)^s ∣ D
  · rw [show waitAt s D = s+1 by rw [waitAt,ite_eq_left hs]]
    by_cases l : (2:ℤ)^s ∣ L
    · have r : ¬ (2:ℤ)^s ∣ R := by
        intro hr
        exact lo ((dvd_add_right ((up ld l).mul_left 3)).mp (up rd hr))
      have := waitAt_lt (le_refl s) r
      have := waitAt_le s L
      omega
    · have := waitAt_lt (le_refl s) l
      have := waitAt_le s R
      omega
  · have ne : D ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
    let j := D.natAbs.factorization 2
    have small : j < s := lt_of_not_ge (mt (dvd_at ne s).mpr hs)
    have good : (2:ℤ)^j ∣ D := (dvd_at ne j).mpr le_rfl
    have bad : ¬ (2:ℤ)^(j+1) ∣ D := mt (dvd_at ne _).mp (Nat.not_succ_le_self j)
    have l : ¬ (2:ℤ)^j ∣ L := fun h => bad (up ld h)
    have r : ¬ (2:ℤ)^j ∣ R := by
      intro h
      have hH := dvd_trans (pow_dvd_pow (2:ℤ) (show j+1 ≤ s from small)) hi
      have h3 := (dvd_add_left hH).mp (up rd h)
      have h2 : (2:ℤ)^(j+1) ∣ 2*D := up rfl good
      exact bad (by simpa only [show (3:ℤ)*D-2*D=D by ring] using dvd_sub h3 h2)
    have le := waitAt_lt small.le l
    have re := waitAt_lt small.le r
    rw [show waitAt s D = j from ite_eq_right hs]
    omega

private theorem wait_branches (x : State) (h : 0 < level x) (he : Even x.2) :
    level (left x) = level x ∧ level (right x) = level x ∧
    x.2 = 2*(left x).2 ∧ ∃ H : ℤ, 3*x.2+H = 2*(right x).2 ∧
      (2:ℤ)^twos (level x) ∣ H ∧ ¬ (2:ℤ)^(twos (level x)+1) ∣ H := by
  obtain ⟨hi,lo⟩ := lift_dvd (level x) h
  have even : (2:ℤ) ∣ 3^(level x) - 1 :=
    dvd_trans (dvd_pow_self _ (twos_pos _).ne') hi
  have ez : Even (0:ℤ) := by norm_num
  have no : ¬Even (1:ℤ) := by norm_num
  rcases x with ⟨e|e,D⟩
  · change (2:ℤ) ∣ 3^e - 1 at even
    refine ⟨?_,?_,?_, -(3^e-1), ?_,dvd_neg.mpr hi,mt dvd_neg.mp lo⟩
    all_goals simp only [left,right,AffinePairAbsorptionKernel.step,level,he,ez,no,↓reduceIte]
    all_goals simp only [Int.even_iff] at he; omega
  · change (2:ℤ) ∣ 3^(e+1) - 1 at even
    refine ⟨?_,?_,?_, 3^(e+1)-1, ?_,hi,lo⟩
    all_goals simp only [left,right,AffinePairAbsorptionKernel.step,level,he,ez,no,↓reduceIte]
    all_goals simp only [Int.even_iff] at he; omega

/-- The saturated delay starts at ν₂(3^level−1), including offset zero. -/
def delay (x : State) : ℝ :=
  if level x = 0 then 0 else (waitAt (twos (level x)) x.2 : ℝ)

theorem delay_nonneg (x : State) : 0 ≤ delay x := by
  unfold delay
  split <;> positivity

theorem delay_le (x : State) (h : 0 < level x) : delay x ≤ waitCap (level x) := by
  rw [delay,ite_eq_right h.ne',cap_eq]
  exact_mod_cast waitAt_le (twos (level x)) x.2

theorem delay_odd (x : State) (h : 0 < level x) (ho : ¬Even x.2) : delay x = 0 := by
  have nd : ¬ (2:ℤ)^1 ∣ x.2 := by simpa only [pow_one,←even_iff_two_dvd] using ho
  have lo := waitAt_lt (show 1 ≤ twos (level x) from twos_pos _) nd
  rw [delay,ite_eq_right h.ne',show waitAt (twos (level x)) x.2 = 0 by omega,Nat.cast_zero]

theorem delay_even (x : State) (h : 0 < level x) (he : Even x.2) :
    (delay (left x) + delay (right x)) / 2 + 1 ≤ delay x := by
  obtain ⟨a,b,ld,H,rd,hi,lo⟩ := wait_branches x h he
  have w := waitAt_even ld rd hi lo
  simp only [delay,a,b,ite_eq_right h.ne']
  have bound : (waitAt (twos (level x)) (left x).2 : ℝ) +
      waitAt (twos (level x)) (right x).2 + 2 ≤ 2 * waitAt (twos (level x)) x.2 := by
    exact_mod_cast w
  linarith


end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

/-- Killed nearest-neighbor Green function. Nat subtraction extends it by zero
    beyond either end of the interval. -/
def killedGreen (H i j : ℕ) : ℝ :=
  2 * (min i j : ℕ) * ((H - max i j : ℕ) : ℝ) / H

theorem killedGreen_zero (H j : ℕ) : killedGreen H 0 j = 0 := by
  simp [killedGreen]

theorem killedGreen_top (H j : ℕ) : killedGreen H H j = 0 := by
  simp [killedGreen, Nat.sub_eq_zero_of_le (le_max_left H j)]

theorem killedGreen_nonneg (H i j : ℕ) : 0 ≤ killedGreen H i j := by
  unfold killedGreen
  positivity

theorem killedGreen_le (H i j : ℕ) :
    killedGreen H i j ≤ 2 * (i : ℝ) * ((H - j : ℕ) : ℝ) / H := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left i j)) (by norm_num))
    (Nat.cast_le.mpr (Nat.sub_le_sub_left (le_max_right i j) H))
    (Nat.cast_nonneg _) (by positivity)

theorem killedGreen_rec (H n j : ℕ) (hn : 1 ≤ n) (hh : n < H) :
    killedGreen H n j =
       (killedGreen H (n-1) j + killedGreen H (n+1) j) / 2 +
       (if j = n then 1 else 0) := by
  have hm : n - 1 ≤ H := by omega
  have hp : n + 1 ≤ H := by omega
  rcases lt_trichotomy j n with h | rfl | h
  · have h₀ : j ≤ n - 1 := by omega
    have h₁ : j ≤ n + 1 := by omega
    simp only [killedGreen, min_eq_right h.le, min_eq_right h₀, min_eq_right h₁,
      max_eq_left h.le, max_eq_left h₀, max_eq_left h₁, ite_eq_right h.ne,
      Nat.cast_sub hh.le, Nat.cast_sub hm, Nat.cast_sub hp, Nat.cast_sub hn,
      Nat.cast_add, Nat.cast_one]
    ring
  · have hp' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    simp only [killedGreen, min_self, max_self, min_eq_left (Nat.sub_le j 1),
      max_eq_right (Nat.sub_le j 1), min_eq_right (Nat.le_succ j),
      max_eq_left (Nat.le_succ j), ite_true, Nat.cast_sub hh.le, Nat.cast_sub hp,
      Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have h₀ : n - 1 ≤ j := by omega
    have h₁ : n + 1 ≤ j := by omega
    simp only [killedGreen, min_eq_left h.le, min_eq_left h₀, min_eq_left h₁,
      max_eq_right h.le, max_eq_right h₀, max_eq_right h₁, ite_eq_right h.ne',
      Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    ring

/- Prefix counts for the waiting times. The terms are indexed from one.
   Pairing consecutive odd and even indices reduces the valuation sum at
   twice the cutoff to the same sum at the original cutoff. -/

private def tickPrefix (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, f (j+1)

private lemma tickPrefix_succ (f : ℕ → ℕ) (k : ℕ) :
    tickPrefix f (k+1) = tickPrefix f k + f (k+1) := by
  unfold tickPrefix
  rw [Finset.sum_range_succ]

private lemma tickPrefix_pair (f : ℕ → ℕ) (k : ℕ) :
    tickPrefix f (2*k) = ∑ j ∈ Finset.range k, (f (2*j+1) + f (2*(j+1))) := by
  induction k with
  | zero => simp [tickPrefix]
  | succ k ih =>
    rw [Finset.sum_range_succ, show 2*(k+1) = 2*k+1+1 by omega,
        tickPrefix_succ, tickPrefix_succ, ih, Nat.add_assoc]

private def vTwo (n : ℕ) := n.factorization 2

private lemma vTwo_odd (j : ℕ) : vTwo (2*j+1) = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  omega

private lemma vTwo_even (j : ℕ) : vTwo (2*(j+1)) = 1 + vTwo (j+1) := by
  unfold vTwo
  rw [Nat.factorization_mul (by norm_num) (Nat.succ_ne_zero _),
    Finsupp.add_apply, Nat.prime_two.factorization_self]

private lemma tickPrefix_vTwo_even (k : ℕ) :
    tickPrefix vTwo (2*k) = k + tickPrefix vTwo k := by
  rw [tickPrefix_pair]
  simp [vTwo_odd, vTwo_even, Finset.sum_add_distrib, tickPrefix]

private lemma tickPrefix_vTwo_le (k : ℕ) : tickPrefix vTwo k ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · simp [hk, tickPrefix]
    have hs := ih (k/2) (by omega)
    rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he | ho
    · conv_lhs => rw [he, tickPrefix_vTwo_even]
      omega
    · conv_lhs => rw [ho, tickPrefix_succ, vTwo_odd, tickPrefix_vTwo_even]
      omega

private def tick (n : ℕ) := waitCap n + 1

private lemma tick_odd (j : ℕ) : tick (2*j+1) = 3 := by
  simp [tick, waitCap, show (2*j+1).factorization 2 = 0 from vTwo_odd j]

private lemma tick_pair (j : ℕ) : tick (2*j+1) + tick (2*(j+1)) = 8 + vTwo (j+1) := by
  rw [tick_odd]
  unfold tick waitCap
  rw [ite_eq_left (even_two_mul (j+1)),
      show (2*(j+1)).factorization 2 = 1 + vTwo (j+1) from vTwo_even j]
  omega

private lemma tickPrefix_tick_even (k : ℕ) :
    tickPrefix tick (2*k) = k*8 + tickPrefix vTwo k := by
  rw [tickPrefix_pair]
  simp [tick_pair, Finset.sum_add_distrib, tickPrefix]

private lemma tickPrefix_tick_le (k : ℕ) : 2 * tickPrefix tick k ≤ 9*k := by
  have hs := tickPrefix_vTwo_le (k/2)
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he | ho
  · conv_lhs => rw [he, tickPrefix_tick_even]
    omega
  · conv_lhs => rw [ho, tickPrefix_succ, tick_odd, tickPrefix_tick_even]
    omega

private def triangle (H : ℕ) :=
  ∑ j ∈ Finset.range H, (H - (j+1)) * tick (j+1)

private lemma triangle_succ (H : ℕ) :
    triangle (H+1) = triangle H + tickPrefix tick H := by
  unfold triangle tickPrefix
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show H+1-(j+1) = H-(j+1)+1 by omega, Nat.add_mul, Nat.one_mul]

private lemma triangle_le (H : ℕ) : 4 * triangle H ≤ 9 * H * H := by
  induction H with
  | zero => simp [triangle]
  | succ H ih =>
    rw [triangle_succ, show 9 * (H+1) * (H+1) = 9*H*H + 18*H + 9 by ring]
    have := tickPrefix_tick_le H
    omega

/-- The summand for the final endpoint j+1 = H vanishes. -/
def clockCost (H i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range H, killedGreen H i (j+1) * (tick (j+1) : ℝ)

theorem clockCost_zero (H : ℕ) : clockCost H 0 = 0 := by
  simp [clockCost, killedGreen_zero]

theorem clockCost_top (H : ℕ) : clockCost H H = 0 := by
  simp [clockCost, killedGreen_top]

theorem clockCost_nonneg (H n : ℕ) : 0 ≤ clockCost H n := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (killedGreen_nonneg _ _ _) (Nat.cast_nonneg _)

theorem clockCost_rec (H n : ℕ) (hn : 1 ≤ n) (hh : n < H) :
    clockCost H n = (clockCost H (n-1) + clockCost H (n+1)) / 2 +
      (waitCap n : ℝ) + 1 := by
  have hmem : n - 1 ∈ Finset.range H := Finset.mem_range.mpr (by omega)
  unfold clockCost
  calc
    _ = ∑ j ∈ Finset.range H,
        ((killedGreen H (n-1) (j+1) * (tick (j+1) : ℝ) +
          killedGreen H (n+1) (j+1) * (tick (j+1) : ℝ)) * (2 : ℝ)⁻¹ +
          if j = n-1 then (tick n : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [killedGreen_rec H n (j+1) hn hh]
      by_cases e : j + 1 = n
      · rw [ite_eq_left e, ite_eq_left (show j = n-1 by omega), e]
        ring
      · rw [ite_eq_right e, ite_eq_right (show j ≠ n-1 by omega)]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hmem,
        ← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [tick, Nat.cast_add, Nat.cast_one]
      ring

theorem clockCost_le (H n : ℕ) :
    clockCost H n ≤ 9 / 2 * n * H := by
  by_cases hz : H = 0
  · simp [hz, clockCost]
  have hp : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hz
  calc
    _ ≤ (2 * (n : ℝ) / H) * (triangle H : ℝ) := by
      unfold clockCost triangle
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right (killedGreen_le H n (j+1))
        (Nat.cast_nonneg (α := ℝ) (tick (j+1)))).trans_eq ?_
      ring
    _ ≤ _ := by
      have h : (4 : ℝ) * triangle H ≤ 9 * H * H := by exact_mod_cast triangle_le H
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

/-- A prescribed sequence of n parity choices reaching the origin. -/
def Path : ℕ → State → Prop
  | 0, x => x = (0,0)
  | n+1, x => Path n (left x) ∨ Path n (right x)

theorem Path.done : Path 0 (0,0) := by rw [Path]

theorem Path.L {n : ℕ} {x : State} (p : Path n (left x)) : Path (n+1) x := by
  rw [Path]
  exact Or.inl p

theorem Path.R {n : ℕ} {x : State} (p : Path n (right x)) : Path (n+1) x := by
  rw [Path]
  exact Or.inr p

private theorem short_path (d : ℤ) (h : d.natAbs ≤ 1) :
    ∃ n ≤ 3, Path n (0,d) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl | rfl | rfl
  · exact ⟨0,by decide,.done⟩
  · refine ⟨3,le_rfl,.L (.L (.R ?_))⟩
    rw [show right (left (left (0,1))) = (0,0) by decide]
    exact .done
  · refine ⟨3,le_rfl,.R (.L (.L ?_))⟩
    rw [show left (left (right (0,-1))) = (0,0) by decide]
    exact .done

/-- The large-offset branch returns to level zero in at most two choices.
The bound 4/5 includes the small odd offsets ±3 and ±5. -/
private theorem shrink_origin (d : ℤ) (h : 1 < d.natAbs) :
    ∃ z : ℤ, 5*z.natAbs ≤ 4*d.natAbs ∧
      ∀ k, Path k (0,z) → ∃ n ≤ k+2, Path n (0,d) := by
  by_cases even : d % 2 = 0
  · refine ⟨d/2,by omega,fun k hp => ⟨k+1,by omega,.L ?_⟩⟩
    have step : left (0,d) = (0,d/2) := by
      simp [left,AffinePairAbsorptionKernel.step,Int.even_iff,even]
    rwa [step]
  by_cases one : d % 4 = 1
  · refine ⟨(3*d+1)/4,by omega,fun k hp => ⟨k+2,le_rfl,.R (.L ?_)⟩⟩
    have step : left (right (0,d)) = (0,(3*d+1)/4) := by
      have par : (3*d-1)/2 % 2 ≠ 0 := by omega
      simp [left,right,AffinePairAbsorptionKernel.step,Int.even_iff,even,par]
      change ((0:ℤ),((3*d-1)/2+1)/2) = (0,(3*d+1)/4)
      refine Prod.ext rfl ?_
      dsimp
      omega
    rwa [step]
  · refine ⟨(3*d-1)/4,by omega,fun k hp => ⟨k+2,le_rfl,.L (.R ?_)⟩⟩
    have step : right (left (0,d)) = (0,(3*d-1)/4) := by
      have par : (3*d+1)/2 % 2 ≠ 0 := by omega
      simp [left,right,AffinePairAbsorptionKernel.step,Int.even_iff,even,par]
      omega
    rwa [step]

theorem zero_path (m : ℕ) (d : ℤ) (h : 4^m * d.natAbs ≤ 5^m) :
    ∃ n ≤ 2*m+3, Path n (0,d) := by
  induction m generalizing d with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact short_path d h
  | succ m ih =>
    by_cases small : d.natAbs ≤ 1
    · obtain ⟨n,hn,p⟩ := short_path d small
      exact ⟨n,by omega,p⟩
    obtain ⟨z,le,lift⟩ := shrink_origin d (by omega)
    have hz : 4^m * z.natAbs ≤ 5^m := by
      rw [pow_succ,pow_succ] at h
      have hz := Nat.mul_le_mul_left (4^m) le
      rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm _ 5] at hz
      omega
    obtain ⟨k,hk,hp⟩ := ih z hz
    obtain ⟨n,hn,p⟩ := lift k hp
    exact ⟨n,by omega,p⟩

theorem compact_path (x : State) (h : level x = 0) (hm : x.2.natAbs ≤ 100000000) :
    ∃ n ≤ 203, Path n x := by
  obtain ⟨a,d⟩ := x
  change a.natAbs = 0 at h
  have eq : a = 0 := by omega
  subst a
  exact zero_path 100 d ((Nat.mul_le_mul_left (4^100) hm).trans (by decide))

open scoped Classical

/-- Discounted shortest path to the origin, with a finite time cutoff. -/
def bonus (x : State) : ℝ :=
  if h : ∃ n ≤ 203, Path n x then 1 / (4:ℝ)^(Nat.find h) else 0

theorem bonus_nonneg (x : State) : 0 ≤ bonus x := by
  unfold bonus
  split <;> positivity

theorem bonus_le (x : State) : bonus x ≤ 1 := by
  unfold bonus
  split
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · exact zero_le_one

theorem bonus_of_path {x : State} {n : ℕ} (h : n ≤ 203) (p : Path n x) :
    1 / (4:ℝ)^n ≤ bonus x := by
  have reach : ∃ m ≤ 203, Path m x := ⟨n,h,p⟩
  rw [bonus,dite_eq_left reach]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.find_min' reach ⟨h,p⟩))

theorem bonus_origin : bonus (0,0) = 1 := by
  apply le_antisymm (bonus_le _)
  simpa using bonus_of_path (by decide) Path.done

private theorem bonus_child (x : State) (n : ℕ) (hn : n+1 ≤ 203) (hp : Path (n+1) x) :
    1/(4:ℝ)^n ≤ bonus (left x) + bonus (right x) := by
  rw [Path] at hp
  rcases hp with p|p
  · exact (bonus_of_path (by omega) p).trans (le_add_of_nonneg_right (bonus_nonneg _))
  · exact (bonus_of_path (by omega) p).trans (le_add_of_nonneg_left (bonus_nonneg _))

theorem bonus_step (x : State) (h : x ≠ (0,0)) :
    2 * bonus x ≤ (bonus (left x) + bonus (right x))/2 := by
  by_cases reach : ∃ n ≤ 203, Path n x
  · obtain ⟨hn,hp⟩ := Nat.find_spec reach
    rw [bonus,dite_eq_left reach]
    generalize hn' : Nat.find reach = n at hn hp ⊢
    cases n with
    | zero =>
      rw [Path] at hp
      exact False.elim (h hp)
    | succ n =>
      have hh := bonus_child x n hn hp
      rw [pow_succ,div_mul_eq_div_div]
      linarith
  · rw [bonus,dite_eq_right reach]
    linarith [bonus_nonneg (left x),bonus_nonneg (right x)]

theorem bonus_compact (x : State) (h : level x = 0) (hm : x.2.natAbs ≤ 100000000) :
    1 / (4:ℝ)^203 ≤ bonus x := by
  obtain ⟨n,hn,hp⟩ := compact_path x h hm
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hn)).trans (bonus_of_path hn hp)

end
end CollatzConjecture.PairClockTail

/-!
# Return rewards from a one-step drift inequality

The finite horizon consists of times 0 through fuel−1. We count a
level-zero start at time 0 and count later visits only when they
follow a strictly positive level. A reward outside the horizon is
zero, even for an unfinished excursion. The block bound compares
two visit indices at the *same* horizon.
-/
namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset

def returnU (x : State) : ℝ := if x=(0,0) then 0 else 1+energy x
def activeU (x : State) : ℝ := if x=(0,0) then 0 else 1

def ReturnBound (R : State → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ (∀ x, 0 ≤ R x) ∧ R (0,0)=0 ∧
  (∀ x, level x=0 → returnU x ≤ R x ∧ R x ≤ K*returnU x) ∧
  (∀ x, (R (left x)+R (right x))/2 + (if level x=0 then returnU x else 0) ≤ R x)

/-- The flag records a preceding strictly positive level, or the
initial instant. Repeated zero levels do not advance the visit index. -/
def epochPay (f : State → ℝ) : ℕ → ℕ → Bool → State → ℝ
  | 0, _, _, _ => 0
  | t+1, j, b, x =>
    let go (i : ℕ) := (epochPay f t i (decide (0<level x)) (left x) +
      epochPay f t i (decide (0<level x)) (right x))/2
    if b=true ∧ level x=0 then
      match j with
      | 0 => f x
      | i+1 => go i
    else go j

def returnEpoch (fuel j : ℕ) (x : State) := epochPay returnU fuel j true x
def returnActive (fuel j : ℕ) (x : State) := epochPay activeU fuel j true x
def returnEnergy (fuel j : ℕ) (x : State) := epochPay energy fuel j true x

variable {R : State → ℝ} {K : ℝ}

theorem returnU_nonneg (x : State) : 0 ≤ returnU x := by
  unfold returnU energy
  split <;> positivity

private theorem returnU_add (x : State) : returnU x = activeU x + energy x := by
  by_cases e : x=(0,0)
  · simp [e,returnU,activeU,energy]
  simp [returnU,activeU,e]

theorem epochPay_nonneg {f : State → ℝ} (p : ∀ x, 0 ≤ f x) (fuel j : ℕ) (b : Bool) (x : State) :
    0 ≤ epochPay f fuel j b x := by
  induction fuel generalizing j b x with
  | zero => exact le_rfl
  | succ t ih =>
    have next (k : ℕ) := div_nonneg (add_nonneg (ih k (decide (0<level x)) (left x))
      (ih k (decide (0<level x)) (right x))) (by norm_num : (0:ℝ)≤2)
    by_cases e : b=true ∧ level x=0
    · cases j with
      | zero => simpa only [epochPay,ite_eq_left e] using p x
      | succ j => simpa only [epochPay,ite_eq_left e] using next j
    simpa only [epochPay,ite_eq_right e] using next j

theorem epochPay_out (f : State → ℝ) (fuel j : ℕ) (b : Bool) (x : State) (h : fuel ≤ j) :
    epochPay f fuel j b x = 0 := by
  induction fuel generalizing j b x with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [epochPay,ih j _ _ (by omega),ih (j+1) _ _ (by omega),add_zero,zero_div,ite_self]

private theorem split_pay (fuel j : ℕ) (b : Bool) (x : State) :
    epochPay returnU fuel j b x =
      epochPay activeU fuel j b x + epochPay energy fuel j b x := by
  induction fuel generalizing j b x with
  | zero => simp [epochPay]
  | succ t ih =>
    by_cases e : b=true ∧ level x=0
    · cases j <;> simp only [epochPay,ite_eq_left e,returnU_add,ih]; ring
    simp only [epochPay,ite_eq_right e,ih]
    ring

theorem return_split (fuel j : ℕ) (x : State) :
    returnEpoch fuel j x = returnActive fuel j x + returnEnergy fuel j x :=
  split_pay _ _ _ _

private theorem ReturnBound.weak (h : ReturnBound R K) (x : State) :
    (R (left x)+R (right x))/2 ≤ R x := by
  have d := h.2.2.2.2 x
  split at d <;> linarith [returnU_nonneg x]

theorem ReturnBound.discount (h : ReturnBound R K) (x : State) (p : level x=0) :
    (R (left x)+R (right x))/2 ≤ (1-K⁻¹)*R x := by
  have d := h.2.2.2.2 x
  rw [ite_eq_left p] at d
  have bound : R x*K⁻¹ ≤ returnU x := by
    rw [mul_inv_le_iff₀ (show 0<K by linarith [h.1]),mul_comm]
    exact (h.2.2.2.1 x p).2
  linarith

private theorem geometric_pay (h : ReturnBound R K) (fuel j : ℕ) (b : Bool) (x : State) :
    epochPay returnU fuel j b x ≤ (1-K⁻¹)^j*R x := by
  have q : 0 ≤ 1-K⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h.1)
  induction fuel generalizing j b x with
  | zero => exact mul_nonneg (pow_nonneg q j) (h.2.1 x)
  | succ t ih =>
    have avg (k : ℕ) :
        (epochPay returnU t k (decide (0<level x)) (left x) +
         epochPay returnU t k (decide (0<level x)) (right x))/2 ≤
          (1-K⁻¹)^k*((R (left x)+R (right x))/2) := by
      linarith only [ih k (decide (0<level x)) (left x),ih k (decide (0<level x)) (right x)]
    by_cases e : b=true ∧ level x=0
    · cases j with
      | zero =>
        simpa only [epochPay,ite_eq_left e,pow_zero,one_mul] using (h.2.2.2.1 x e.2).1
      | succ j =>
        simp only [epochPay,ite_eq_left e,pow_succ,mul_assoc]
        exact (avg j).trans (mul_le_mul_of_nonneg_left (h.discount x e.2) (pow_nonneg q j))
    simp only [epochPay,ite_eq_right e]
    exact (avg j).trans (mul_le_mul_of_nonneg_left (h.weak x) (pow_nonneg q j))

theorem return_geometric (h : ReturnBound R K) (fuel j : ℕ) (x : State) :
    returnEpoch fuel j x ≤ (1-K⁻¹)^j*R x :=
  geometric_pay h _ _ _ _

/-- A single spacing works for every horizon and starting point. -/
theorem ReturnBound.spacing (h : ReturnBound R K) :
    ∃ r : ℕ, 0<r ∧ (1-K⁻¹)^r*K ≤ 1/2 := by
  have pos : 0<K := by linarith [h.1]
  obtain ⟨r,g⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ)<(1/2)/K by positivity)
    (show 1-K⁻¹<1 by linarith [inv_pos.mpr pos])
  have bound := (lt_div_iff₀ pos).mp g
  refine ⟨r,?_,bound.le⟩
  by_contra! z
  rw [show r=0 by omega,pow_zero,one_mul] at bound
  linarith [h.1]

private theorem step_block (h : ReturnBound R K) {r : ℕ} (cost : (1-K⁻¹)^r*K ≤ 1/2)
    (fuel j : ℕ) (b : Bool) (x : State) :
    epochPay returnU fuel (j+r) b x ≤ (1/2)*epochPay returnU fuel j b x := by
  induction fuel generalizing j b x with
  | zero => simp [epochPay]
  | succ t ih =>
    have next (k : ℕ) := add_le_add
      (ih k (decide (0<level x)) (left x)) (ih k (decide (0<level x)) (right x))
    by_cases e : b=true ∧ level x=0
    · cases j with
      | zero =>
        rw [Nat.zero_add]
        have q : 0 ≤ 1-K⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h.1)
        calc
          _ ≤ (1-K⁻¹)^r*R x := geometric_pay h _ _ _ _
          _ ≤ (1-K⁻¹)^r*(K*returnU x) :=
            mul_le_mul_of_nonneg_left (h.2.2.2.1 x e.2).2 (pow_nonneg q r)
          _ ≤ _ := by
            rw [←mul_assoc]
            simpa only [epochPay,ite_eq_left e] using
              mul_le_mul_of_nonneg_right cost (returnU_nonneg x)
      | succ j =>
        rw [Nat.succ_add]
        simp only [epochPay,ite_eq_left e]
        linarith only [next j]
    simp only [epochPay,ite_eq_right e]
    linarith only [next j]

/-- At any starting visit j, not only the initial visit. -/
theorem return_contract (h : ReturnBound R K) :
    ∃ r : ℕ, 0<r ∧ ∀ (fuel j n : ℕ) (x : State),
      returnEpoch fuel (j+r*n) x ≤ (1/2)^n * returnEpoch fuel j x := by
  obtain ⟨r,o,g⟩ := h.spacing
  refine ⟨r,o,fun fuel j n x => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,pow_succ',mul_assoc]
    exact (step_block h g fuel (j+r*n) true x).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem return_blocks (h : ReturnBound R K) :
    ∃ r : ℕ, 0<r ∧ ∀ (fuel n : ℕ) (x : State), level x=0 →
      returnEpoch fuel (r*n) x ≤ (1/2)^n * returnU x := by
  obtain ⟨r,o,g⟩ := return_contract h
  refine ⟨r,o,fun fuel n x z => ?_⟩
  have a := g fuel 0 n x
  rw [Nat.zero_add] at a
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases fuel with
  | zero => exact returnU_nonneg x
  | succ t => simp [returnEpoch,epochPay,z]

private theorem sum_pay (h : ReturnBound R K) (fuel m : ℕ) (b : Bool) (x : State) :
    ∑ j ∈ range m, epochPay returnU fuel j b x ≤ R x := by
  induction fuel generalizing m b x with
  | zero => simpa only [epochPay,sum_const_zero] using h.2.1 x
  | succ t ih =>
    have avg (k : ℕ) :
        (∑ j ∈ range k, (epochPay returnU t j (decide (0<level x)) (left x) +
          epochPay returnU t j (decide (0<level x)) (right x))/2)
          ≤ (R (left x)+R (right x))/2 := by
      simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (ih k _ _) (ih k _ _)) (by norm_num)
    by_cases e : b=true ∧ level x=0
    · cases m with
      | zero => simpa only [range_zero,sum_empty] using h.2.1 x
      | succ m =>
        rw [sum_range_succ']
        simp only [epochPay,ite_eq_left e]
        have d := h.2.2.2.2 x
        rw [ite_eq_left e.2] at d
        exact (add_le_add_left (avg m) _).trans d
    simp only [epochPay,ite_eq_right e]
    exact (avg m).trans (h.weak x)

/-- Uniform bound on expected active entries plus their energies. -/
theorem return_sum_R (h : ReturnBound R K) (fuel m : ℕ) (x : State) :
    (∑ j ∈ range m, returnActive fuel j x) + (∑ j ∈ range m, returnEnergy fuel j x) ≤ R x := by
  rw [←sum_add_distrib]
  simp only [←return_split]
  exact sum_pay h fuel m true x

theorem return_sum (h : ReturnBound R K) (fuel m : ℕ) (x : State) (z : level x=0) :
    (∑ j ∈ range m, returnActive fuel j x) + (∑ j ∈ range m, returnEnergy fuel j x)
      ≤ K*returnU x :=
  (return_sum_R h fuel m x).trans (h.2.2.2.1 x z).2

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

namespace Radial

/-- Survival of the symmetric walk killed on first reaching zero. -/
def walk : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | t+1, h+1 => (walk t h + walk t (h+2))/2

theorem floor_zero (t : ℕ) : walk t 0 = 0 := by
  cases t <;> rfl

private theorem central_symm (t : ℕ) :
    t.choose ((t+1)/2) = t.choose (t/2) := by
  rw [show (t+1)/2 = t-t/2 by omega]
  exact Nat.choose_symm (by omega)

/-- The discrete spatial derivative counts the unrestricted walks
ending at the corresponding central displacement. -/
theorem difference (t h : ℕ) :
    2^t * (walk t (h+1) - walk t h) = (t.choose ((t+h+1)/2) : ℝ) := by
  induction t generalizing h with
  | zero =>
    cases h with
    | zero => norm_num [walk]
    | succ h =>
      rw [Nat.choose_eq_zero_of_lt (show 0 < (0+h.succ+1)/2 by omega)]
      simp [walk]
  | succ t ih =>
    rw [show (t.succ+h+1)/2 = (t+h)/2+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    cases h with
    | zero =>
      have a := ih 0
      have b := ih 1
      rw [Nat.add_zero,central_symm] at a
      rw [show (t+1+1)/2=t/2+1 by omega] at b
      rw [floor_zero] at a
      rw [Nat.add_zero,floor_zero,walk, floor_zero,pow_succ,Nat.add_zero t,Nat.succ_eq_add_one]
      linarith
    | succ h =>
      have b := ih (h+2)
      rw [show (t+(h+2)+1)/2 = (t+h+1)/2+1 by omega] at b
      rw [walk,walk,pow_succ,←Nat.add_assoc t h 1,Nat.succ_eq_add_one]
      linarith [ih h]

theorem increasing (t : ℕ) : Monotone (walk t) := by
  apply monotone_nat_of_le_succ
  intro h
  have pos : 0 ≤ 2^t * (walk t (h+1) - walk t h) := by
    rw [difference]
    exact Nat.cast_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos (by positivity))

theorem nonneg (t h : ℕ) : 0 ≤ walk t h :=
  (floor_zero t).symm.le.trans (increasing t (Nat.zero_le _))

theorem decreasing (t h : ℕ) : walk (t+1) h ≤ walk t h := by
  induction t generalizing h with
  | zero =>
    rcases h with _|(_|k) <;> norm_num [walk]
  | succ t ih =>
    cases h with
    | zero => rw [floor_zero,floor_zero]
    | succ h =>
      rw [walk,walk]
      exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem central (m : ℕ) :
    2^(2*m) * walk (2*m) 1 = (m.centralBinom : ℝ) := by
  have eq := difference (2*m) 0
  rw [floor_zero,sub_zero,show (2*m+0+1)/2=m by omega] at eq
  exact eq

private theorem ratio (m : ℕ) :
    (2*((m:ℝ)+1)) * walk (2*(m+1)) 1 = (2*m+1:ℝ) * walk (2*m) 1 := by
  have h : ((m:ℝ)+1) * ((m+1).centralBinom : ℝ) =
      2 * (2*(m:ℝ)+1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [←central,←central, Nat.mul_succ, pow_add] at h
  apply mul_left_cancel₀ (show (2:ℝ)^(2*m) ≠ 0 by positivity)
  rw [Nat.mul_succ]
  linarith

/-- The square of the central survival is at least 1/(4m).
The induction step uses (2m+1)² = 4m(m+1)+1. -/
theorem central_sq (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ 4 * (m:ℝ) * (walk (2*m) 1)^2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [walk]
  | succ m _ ih =>
    have scaled := mul_le_mul_of_nonneg_left ih (show 0 ≤ (m:ℝ)+1 by positivity)
    have square := congrArg (fun z : ℝ => z^2) (ratio m)
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [scaled, square, sq_nonneg (walk (2*m) 1)]

theorem lower_at_one (t : ℕ) (ht : 1 ≤ t) :
    1 / (2 * Real.sqrt t) ≤ walk t 1 := by
  let m := (t+1)/2
  have hm : 1 ≤ m := by unfold m; omega
  have mt : m ≤ t := by unfold m; omega
  have dec : Antitone (fun u => walk u 1) := antitone_nat_of_succ_le (fun u => decreasing u 1)
  apply le_trans _ (dec (show t ≤ 2*m by unfold m; omega))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt t)]
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (nonneg _ _) (by positivity))).mp
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mt : (m:ℝ) ≤ t)
    (sq_nonneg (walk (2*m) 1))
  linarith only [w,central_sq m hm]

open AffinePairAbsorptionKernel

/-- At positive grade, a physical step either spends one clock in place
or takes a symmetric radial step. -/
private theorem comparison (t : ℕ) (x : State) :
    walk (t+1) (level x) ≤
      (walk t (level (left x)) + walk t (level (right x))) / 2 := by
  have ev : Even (0:ℤ) := by decide
  have od : ¬ Even (1:ℤ) := by decide
  have hold (k : ℕ) : walk (t+1) (k+1) ≤ (walk t (k+1) + walk t (k+1))/2 := by
    linarith only [decreasing t (k+1)]
  rcases x with ⟨(_ | k) | k,c⟩
  · change walk (t+1) 0 ≤ _
    rw [floor_zero]
    exact div_nonneg (add_nonneg (nonneg _ _) (nonneg _ _)) (by norm_num)
  · by_cases h : Even c
    · simp only [level,left,right,step,h,ev,od,↓reduceIte]
      exact hold k
    · simp only [level,left,right,step,h,ev,od,↓reduceIte]
      change walk (t+1) (k+1) ≤ (walk t (k+2) + walk t k)/2
      rw [walk,add_comm (walk t k)]
  · by_cases h : Even c
    · simp only [level,left,right,step,h,ev,od,↓reduceIte]
      exact hold k
    · cases k <;> simp [level,left,right,step,h,walk]

/-- From zero grade the first step cannot absorb a nonzero pair. -/
private theorem leaves_zero_alive {x : State} (zero : level x = 0) (hx : x ≠ (0,0)) :
    left x ≠ (0,0) ∧ right x ≠ (0,0) := by
  rcases x with ⟨e,c⟩
  simp [level] at zero
  subst e
  simp at hx
  by_cases h : Even c
  · have ev := Int.even_iff.mp h
    simp [left,right,step,h]
    omega
  · simp [left,right,step,h]

theorem dominates (t : ℕ) (x : State) :
    walk t (level x) ≤ surv t x ∧ (x ≠ (0,0) → walk t 1 ≤ surv t x) := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = (0,0)
    · subst x
      simp [surv,level,walk]
    · rw [surv,ite_eq_right hx]
      cases level x <;> norm_num [walk]
  | succ t ih =>
    rw [surv]
    have comp := (comparison t x).trans
      (div_le_div_of_nonneg_right (add_le_add (ih (left x)).1 (ih (right x)).1)
        (by norm_num))
    refine ⟨comp,fun hx => ?_⟩
    by_cases h : level x = 0
    · obtain ⟨hl,hr⟩ := leaves_zero_alive h hx
      linarith only [decreasing t 1,(ih (left x)).2 hl,(ih (right x)).2 hr]
    exact (increasing (t+1) (show 1 ≤ level x by omega)).trans comp

end Radial

/-- Every nonabsorbing start has at least the survival probability of a
simple symmetric walk from one, including when the initial grade is zero. -/
theorem surv_lower (x : State) (hx : x ≠ (0,0)) (t : ℕ) (ht : 1 ≤ t) :
    1 / (2 * Real.sqrt t) ≤ surv t x :=
  (Radial.lower_at_one t ht).trans ((Radial.dominates t x).2 hx)

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset AffinePairAbsorptionKernel

namespace Cylinders

/-- A surviving input contributes one even when the two arms have
returned to equal grade. Only the actual origin is excluded. -/
def live (t : ℕ) (x : State) (z : ℤ) : ℝ :=
  if run x.1 x.2 z t ≠ (0,0) then 1 else 0

private theorem split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N*2), f j) =
      (∑ j ∈ range N, f (2*j)) + ∑ j ∈ range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N prev =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, prev, sum_range_succ, sum_range_succ,
      Nat.mul_comm N 2]
    ring

private theorem step_parity (x : State) {b c : ℤ} (h : Even b ↔ Even c) :
    step x.1 x.2 b = step x.1 x.2 c := by
  simp only [step,h]

private def nextSlope (a b : ℤ) : ℤ := if Even b then a else 3*a

private theorem unfold_row (t : ℕ) (x : State) (a b j : ℤ) :
    live (t+1) x (2*(a*j)+b) =
      live t (step x.1 x.2 b) (nextSlope a b*j+T b) := by
  have h : Even (2*(a*j)+b) ↔ Even b := by rw [Int.even_add]; simp
  have eq : T (2*(a*j)+b) = nextSlope a b*j+T b := by
    simp only [T,nextSlope,h]
    split
    · omega
    · rw [show 3*(2*(a*j)+b)+1 = 2*(3*a*j)+(3*b+1) by ring]
      omega
  simp only [live,run,step_parity x h,eq]

private theorem steps (x : State) {a : ℤ} (ha : Odd a) (b : ℤ) :
    (step x.1 x.2 b, step x.1 x.2 (a+b)) = (left x,right x) ∨
    (step x.1 x.2 b, step x.1 x.2 (a+b)) = (right x,left x) := by
  have odd := Int.odd_iff.mp ha
  by_cases ev : Even b
  · left
    exact Prod.ext (step_parity x (by simp [ev]))
      (step_parity x (by rw [Int.even_iff] at ev; simp only [Int.even_iff]; omega))
  · right
    exact Prod.ext (step_parity x (by simp [ev]))
      (step_parity x (by rw [Int.even_iff] at ev; simp only [Int.even_iff]; omega))

/-- Exact fair-bit count, including negative integer translations and
arbitrary odd strides. The two halves may enter the kernel in either order. -/
theorem count (t : ℕ) (x : State) (a b : ℤ) (ha : Odd a) :
    (∑ j ∈ range (2^t), live t x (a*j+b)) = 2^t * surv t x := by
  induction t generalizing x a b with
  | zero =>
    simp [live,run,surv]
  | succ t ih =>
    have half (c : ℤ) :
        (∑ j ∈ range (2^t), live (t+1) x (2*(a*j)+c)) =
          2^t * surv t (step x.1 x.2 c) := by
      simp only [unfold_row]
      apply ih
      unfold nextSlope
      split
      · exact ha
      · exact Odd.mul (by decide : Odd (3:ℤ)) ha
    have even (j : ℕ) : a*((2*j:ℕ):ℤ)+b = 2*(a*j)+b := by push_cast; ring
    have odd (j : ℕ) : a*((2*j+1:ℕ):ℤ)+b = 2*(a*j)+(a+b) := by push_cast; ring
    rw [pow_succ, split_sum]
    simp only [even,odd,half]
    rw [pow_succ,surv]
    rcases steps x ha b with h | h <;>
      rw [show step x.1 x.2 b = _ from congrArg Prod.fst h,
        show step x.1 x.2 (a+b) = _ from congrArg Prod.snd h] <;>
      simp only <;> ring

end Cylinders

/-- The survival probability is the exact fraction of unmerged
dyadic residues. -/
theorem surv_eq_fraction (t : ℕ) (x : State) :
    surv t x = (((range (2^t)).filter fun j : ℕ =>
      run x.1 x.2 (j:ℤ) t ≠ (0,0)).card : ℝ) / 2^t := by
  have h := Cylinders.count t x 1 0 (by decide)
  simp only [Cylinders.live,one_mul,add_zero,sum_boole] at h
  exact (eq_div_iff (by positivity : (2:ℝ)^t ≠ 0)).mpr (by rw [mul_comm]; exact h.symm)

/-- Read a shared t-bit word through an arbitrary permutation of its
values, followed by an integer affine parametrization. -/
def failures (t : ℕ) (x : State) (σ : Equiv.Perm (Fin (2^t))) (a b : ℤ) :
    Finset (Fin (2^t)) :=
  univ.filter fun i => run x.1 x.2 (a*(σ i).val+b) t ≠ (0,0)

theorem permuted_fraction (t : ℕ) (x : State) (σ : Equiv.Perm (Fin (2^t)))
    (a b : ℤ) (ha : Odd a) :
    ((failures t x σ a b).card : ℝ) / 2^t = surv t x := by
  let f (j : ℕ) := Cylinders.live t x (a*j+b)
  have eq : (∑ i : Fin (2^t), f (σ i).val) = 2^t * surv t x := by
    calc
      _ = ∑ i : Fin (2^t), f i.val := Equiv.sum_comp σ (fun i => f i.val)
      _ = ∑ j ∈ range (2^t), f j := Fin.sum_univ_eq_sum_range f _
      _ = _ := Cylinders.count t x a b ha
  apply (div_eq_iff (by positivity : (2:ℝ)^t ≠ 0)).mpr
  rw [mul_comm (surv t x)]
  simpa only [f,Cylinders.live,sum_boole,failures] using eq

/-- Joint failure means at least one kernel has not reached the origin.
The two tests use the same word. No independence is required. -/
theorem joint_bounds (t : ℕ) (x y : State) (σ τ : Equiv.Perm (Fin (2^t)))
    (a b c d : ℤ) (ha : Odd a) (hc : Odd c) :
    let joint := ((failures t x σ a b ∪ failures t y τ c d).card : ℝ) / 2^t
    max (surv t x) (surv t y) ≤ joint ∧ joint ≤ surv t x + surv t y := by
  let A := failures t x σ a b
  let B := failures t y τ c d
  have pos : 0 ≤ (2:ℝ)^t := by positivity
  rw [← permuted_fraction t x σ a b ha, ← permuted_fraction t y τ c d hc]
  refine ⟨max_le ?_ ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (subset_union_left (s₁:=A) (s₂:=B)))) pos
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (subset_union_right (s₁:=A) (s₂:=B)))) pos
  · rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le A B)) pos

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section



/-- Green potential of the geometric source (2n+1)ρ^(n−1), with ρ=9/10. -/
def ridge (n : ℕ) : ℝ := 7800 - (7800 + 400 * (n:ℝ)) * (9/10:ℝ)^n

theorem ridge_rec (n : ℕ) (hn : 0 < n) :
    ridge n = (ridge (n+1) + ridge (n-1)) / 2 +
      (2*(n:ℝ)+1) * (9/10:ℝ)^(n-1) := by
  cases n with
  | zero => omega
  | succ n => simp only [ridge, Nat.succ_sub_one, 
      Nat.cast_succ, pow_succ]; ring

private theorem ridge_dominates (n : ℕ) :
    (9/10:ℝ)^n * (2*n) ≤ ridge n := by
  induction n with
  | zero => norm_num [ridge]
  | succ n ih =>
    unfold ridge at *
    rw [Nat.cast_succ, pow_succ]
    have h1 : (0:ℝ) ≤ (9/10:ℝ)^n := by positivity
    have h2 : (0:ℝ) ≤ (n:ℝ)*(9/10:ℝ)^n := by positivity
    linarith only [ih,h1,h2]

def waiting (x : State) : ℝ := if level x = 0 then 0 else delay x
def reserve (x : State) : ℝ := ridge (level x) +
    (9/10:ℝ)^level x * (waiting x - 2 * level x)
def capital (x : State) : ℝ := Q x + reserve x

theorem reserve_bounds (x : State) :
    0 ≤ reserve x ∧ reserve x ≤ ridge (level x) := by
  by_cases h : level x = 0
  · simp [reserve,waiting,h,ridge]
  have h1 := delay_nonneg x
  have h2 : delay x ≤ 2 * (level x : ℝ) :=
    (delay_le x (by omega)).trans (by exact_mod_cast waitCap_le _ (by omega))
  have hp : (0:ℝ) ≤ (9/10:ℝ)^level x := by positivity
  simp only [reserve,waiting,ite_eq_right h]
  constructor
  · linarith only [ridge_dominates (level x), mul_nonneg hp h1]
  · linarith only [mul_le_mul_of_nonneg_left h2 hp]

private theorem cap_zero (x : State) (h : level x = 0) :
    capital x = energy x := by simp [capital,Q,reserve,waiting,h,ridge]

private theorem cap_poslevel (x : State) (h : 0 < level x) :
    (capital (left x) + capital (right x))/2 ≤ capital x := by
  unfold capital
  by_cases he : Even x.2
  · obtain ⟨hl,hr⟩ := level_even x he
    have hw := mul_le_mul_of_nonneg_left (delay_even x h he)
      (show (0:ℝ) ≤ (9/10:ℝ)^level x by positivity)
    have hv := Q_even x he
    simp only [reserve, waiting, ite_eq_right h.ne', hl, hr] at hv ⊢
    linarith only [hv,hw]
  · have hm : reserve (left x) + reserve (right x) ≤
        ridge (level x + 1) + ridge (level x - 1) := by
      apply le_trans (add_le_add (reserve_bounds (left x)).2 (reserve_bounds (right x)).2)
      rcases level_odd x he with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,_⟩
      · rw [h1,show level (right x) = level x - 1 by omega]
      · rw [h1,show level (left x) = level x - 1 by omega,add_comm]
      · omega
    have hf : (9/10:ℝ)^level x ≤ (9/10:ℝ)^(level x-1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hf' := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (level x))
    have hw : reserve x = ridge (level x) - (9/10:ℝ)^level x * (2 * level x) := by
      simp [reserve,waiting,h.ne',delay_odd x h he,sub_eq_add_neg]
    rw [hw]
    linarith only [Q_odd x h he,hm,hf',ridge_rec (level x) h]

def stake : ℝ := 50000 * (4:ℝ)^203
/-- The compact bonus turns the one-step drift into a strict drift at every live visit
to level zero. Its coefficient is paid only once, at the initial state. -/
def wallet (x : State) : ℝ :=
  stake * (1 - bonus x) + 100 * capital x
theorem stake_pos : 0 < stake := by unfold stake; positivity

theorem wallet_nonneg (x : State) : 0 ≤ wallet x := by
  have hcap : 0 ≤ capital x :=
    add_nonneg (show 0 ≤ Q x from mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (reserve_bounds x).1
  exact add_nonneg (mul_nonneg stake_pos.le (sub_nonneg.mpr (bonus_le x)))
    (mul_nonneg (by norm_num) hcap)

theorem wallet_origin : wallet (0,0) = 0 := by
  rw [wallet,bonus_origin,cap_zero _ rfl]
  simp [energy]

private theorem wallet_step (x : State) (hx : x ≠ (0,0)) :
    (wallet (left x) + wallet (right x))/2 +
      (if level x = 0 then 10 + energy x else 0) ≤ wallet x := by
  have hb := mul_le_mul_of_nonneg_left (bonus_step x hx) stake_pos.le
  have h0 := mul_nonneg stake_pos.le (bonus_nonneg x)
  unfold wallet
  by_cases h : level x = 0
  · rw [ite_eq_left h,cap_zero x h]
    have hc : 10000 ≤ energy x ∨ 50000 ≤ stake * bonus x := by
      by_cases hs : x.2.natAbs ≤ 100000000
      · right
        apply le_trans _ (mul_le_mul_of_nonneg_left (bonus_compact x h hs) stake_pos.le)
        norm_num [stake]
      · left
        have ht : (100000000:ℝ) ≤ x.2.natAbs := by exact_mod_cast (le_of_not_ge hs)
        simp only [energy,h,pow_zero,div_one]
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num at ht ⊢
        exact ht
    have hv : 0 ≤ energy x := Real.sqrt_nonneg _
    by_cases he : Even x.2
    · obtain ⟨hl,hr⟩ := level_even x he
      have hu := Q_zero_even x h he
      rw [cap_zero _ (hl.trans h),cap_zero _ (hr.trans h)]
      simp only [Q,hl,hr,h,pow_zero,one_mul] at hu
      rcases hc with hc|hc <;> linarith only [hc,hb,h0,hu,hv]
    · have hl : level (left x) = 1 ∧ level (right x) = 1 := by
        rcases level_odd x he with ⟨_,a⟩|⟨_,a⟩|⟨_,a⟩ <;> omega
      have ha := (reserve_bounds (left x)).2
      have hh := (reserve_bounds (right x)).2
      rw [hl.1] at ha
      rw [hl.2] at hh
      have ht : ridge 1 = 420 := by norm_num [ridge]
      rw [ht] at ha hh
      unfold capital
      rcases hc with hc|hc <;>
        linarith only [hc,hb,h0,Q_zero_odd x h he,ha,hh,hv]
  · rw [ite_eq_right h]
    linarith only [hb,h0,cap_poslevel x (by omega)]

private theorem children_origin : left (0,0) = (0,0) ∧ right (0,0) = (0,0) := by
  simp [left,right,AffinePairAbsorptionKernel.step]

/-- An unconditional instance of the return bounds, including geometric contraction
of the unmodified return reward. -/
theorem wallet_returns : ReturnBound wallet (stake + 100) := by
  have d (x : State) : (wallet (left x) + wallet (right x))/2 +
      (if level x = 0 then returnU x else 0) ≤ wallet x := by
    by_cases hx : x = (0,0)
    · subst x
      simp [children_origin.1,children_origin.2,wallet_origin,returnU]
    have h := wallet_step x hx
    by_cases he : level x = 0
    · rw [ite_eq_left he] at h ⊢
      rw [returnU,ite_eq_right hx]
      linarith only [h]
    simpa only [ite_eq_right he] using h
  refine ⟨(show (1:ℝ) ≤ 100 by norm_num).trans (le_add_of_nonneg_left stake_pos.le),wallet_nonneg,wallet_origin,?_,d⟩
  intro x hx
  constructor
  · have h := d x
    rw [ite_eq_left hx] at h
    linarith only [h,wallet_nonneg (left x),wallet_nonneg (right x)]
  by_cases hz : x = (0,0)
  · subst x
    simp [wallet_origin,returnU]
  rw [wallet,cap_zero x hx,returnU,ite_eq_right hz]
  have ht : 0 ≤ energy x := Real.sqrt_nonneg _
  linarith only [mul_nonneg stake_pos.le (bonus_nonneg x),mul_nonneg stake_pos.le ht]

/-- Remaining expected physical time before touching either level 0 or H.
This upper potential charges only the unspent portion of the current even run. -/
def unspent (H : ℕ) (x : State) : ℝ :=
  if 0 < level x ∧ level x < H then
    clockCost H (level x) + delay x - waitCap (level x) else 0

theorem unspent_bounds (H : ℕ) (x : State) :
    0 ≤ unspent H x ∧ unspent H x ≤ clockCost H (level x) := by
  unfold unspent
  split
  · next h =>
      refine ⟨?_, by linarith only [delay_le x h.1]⟩
      rw [clockCost_rec H _ h.1 h.2]
      linarith only [delay_nonneg x,clockCost_nonneg H (level x-1),
        clockCost_nonneg H (level x+1)]
  exact ⟨le_rfl,clockCost_nonneg _ _⟩

private theorem unspent_step (H : ℕ) (x : State) (h : 0 < level x) (g : level x < H) :
    (unspent H (left x) + unspent H (right x))/2 + 1 ≤ unspent H x := by
  have hx : 0 < level x ∧ level x < H := ⟨h,g⟩
  by_cases he : Even x.2
  · obtain ⟨a,b⟩ := level_even x he
    simp only [unspent,a,b,ite_eq_left hx]
    linarith only [delay_even x h he]
  have hsum : unspent H (left x) + unspent H (right x) ≤
      clockCost H (level x-1) + clockCost H (level x+1) := by
    apply le_trans (add_le_add (unspent_bounds H (left x)).2 (unspent_bounds H (right x)).2)
    rcases level_odd x he with ⟨a,b⟩|⟨a,b⟩|⟨a,_⟩
    · rw [a,show level (right x) = level x - 1 by omega,add_comm]
    · rw [a,show level (left x) = level x - 1 by omega]
    · omega
  have hu : unspent H x = clockCost H (level x) - waitCap (level x) := by
    simp only [unspent,ite_eq_left hx,delay_odd x h he,add_zero]
  rw [hu,clockCost_rec H _ h g]
  linarith only [hsum]

def clippedTime (H : ℕ) : ℕ → State → ℝ
  | 0, _ => 0
  | t+1,x => if 0 < level x ∧ level x < H then
    (clippedTime H t (left x) + clippedTime H t (right x))/2 + 1 else 0

theorem clipped_bound (H t : ℕ) (x : State) :
    clippedTime H t x ≤ 9 / 2 * level x * H := by
  suffices clippedTime H t x ≤ unspent H x from
    this.trans ((unspent_bounds H x).2.trans (clockCost_le H (level x)))
  induction t generalizing x with
  | zero => exact (unspent_bounds _ _).1
  | succ t ih =>
    rw [clippedTime]
    split
    · next h =>
        exact le_trans (by gcongr <;> apply ih) (unspent_step H x h.1 h.2)
    exact (unspent_bounds _ _).1

def budget (H : ℕ) (x : State) : ℝ :=
  (wallet x + level x) * H + unspent H x

theorem budget_bounds (H : ℕ) (x : State) :
    (level x:ℝ) * H ≤ budget H x ∧ budget H x ≤ (wallet x + 6 * level x) * H := by
  rw [budget]
  have ha := mul_nonneg (wallet_nonneg x) (Nat.cast_nonneg (α:=ℝ) H)
  have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (level x)) (Nat.cast_nonneg (α:=ℝ) H)
  have hu := unspent_bounds H x
  constructor
  · linarith only [ha,hu.1]
  linarith only [hu.2,clockCost_le H (level x),hb]

private theorem budget_step (H : ℕ) (hH : 1 ≤ H) (x : State) (hx : x ≠ (0,0))
    (h : level x < H) :
    (budget H (left x) + budget H (right x))/2 + 1 ≤ budget H x := by
  have hw := wallet_step x hx
  have hn : (1:ℝ) ≤ H := by exact_mod_cast hH
  by_cases hz : level x = 0
  · rw [ite_eq_left hz] at hw
    have hc : (wallet (left x)+ wallet (right x))/2 + 10 ≤ wallet x := by
      linarith only [hw, show 0 ≤ energy x from Real.sqrt_nonneg _]
    have hl : level (left x) ≤ 1 ∧ level (right x) ≤ 1 := by
      by_cases he : Even x.2
      · obtain ⟨a,b⟩ := level_even x he
        omega
      rcases level_odd x he with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩ <;> omega
    have h1 (y : State) (hy : level y ≤ 1) : budget H y ≤ (wallet y + 6) * H :=
      (budget_bounds H y).2.trans (mul_le_mul_of_nonneg_right (by
        have : (level y:ℝ) ≤ 1 := by exact_mod_cast hy
        linarith) (by positivity))
    have hh : wallet x * H ≤ budget H x := by
      simp only [budget,hz,Nat.cast_zero,add_zero]
      exact le_add_of_nonneg_right (unspent_bounds H x).1
    linarith only [h1 _ hl.1,h1 _ hl.2,hh,mul_le_mul_of_nonneg_right hc
      (Nat.cast_nonneg (α:=ℝ) H),hn]
  have hp : 0 < level x := by omega
  have hs : (level (left x):ℝ) + level (right x) = 2 * level x := by
    have hs' : level (left x) + level (right x) = 2 * level x := by
      by_cases he : Even x.2
      · obtain ⟨a,b⟩ := level_even x he
        omega
      rcases level_odd x he with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩ <;> omega
    exact_mod_cast hs'
  rw [ite_eq_right hz,add_zero] at hw
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) H),
    congrArg (fun z : ℝ => z * H) hs,unspent_step H x hp h]

theorem surv_probability (t : ℕ) (x : State) : 0 ≤ surv t x ∧ surv t x ≤ 1 := by
  induction t generalizing x with
  | zero => rw [surv]; split <;> norm_num
  | succ t ih =>
    rw [surv]
    constructor <;> linarith only [(ih (left x)).1,(ih (right x)).1,
      (ih (left x)).2,(ih (right x)).2]

private theorem surv_origin (t : ℕ) : surv t (0,0) = 0 := by
  induction t with
  | zero => simp [surv]
  | succ t ih => simp [surv,children_origin.1,children_origin.2,ih]

/-- The barrier pays H² on reaching the top and one per live physical clock below it. -/
theorem paid_survival (H t : ℕ) (hH : 1 ≤ H) (ht : t ≤ H^2) (x : State) :
    (t:ℝ) * surv t x ≤ budget H x := by
  induction t generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact le_trans (by positivity) (budget_bounds H x).1
  | succ t ih =>
    by_cases hx : x = (0,0)
    · subst x
      rw [surv_origin,mul_zero]
      exact le_trans (by positivity) (budget_bounds H _).1
    by_cases h : level x < H
    · have hu := budget_step H hH x hx h
      have hp := (surv_probability (t+1) x).2
      rw [surv] at hp ⊢
      rw [Nat.cast_succ]
      linarith only [ih (by omega) (left x),ih (by omega) (right x),hu,hp]
    apply le_trans _ (budget_bounds H x).1
    have hm : ((t+1:ℕ):ℝ) ≤ (level x:ℝ) * H := by
      exact_mod_cast ht.trans (by rw [pow_two]; gcongr; omega : H^2 ≤ level x * H)
    exact (mul_le_of_le_one_right (by positivity) (surv_probability _ _).2).trans hm

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

private theorem uniform_surv_bounds (x : State) (t : ℕ) :
    0 ≤ surv t x ∧ surv t x ≤ 1 := by
  induction t generalizing x with
  | zero => rw [surv]; split <;> simp
  | succ t ih =>
    rw [surv]
    obtain ⟨a,b⟩ := ih (left x)
    obtain ⟨c,d⟩ := ih (right x)
    constructor <;> linarith

private theorem level_moment (x : State) :
    (level (left x) : ℝ)^2 + (level (right x) : ℝ)^2 ≤ 2*((level x : ℝ)^2+1) := by
  suffices (level (left x))^2 + (level (right x))^2 ≤ 2*((level x)^2+1) by
    exact_mod_cast this
  by_cases he : Even x.2
  · obtain ⟨hl,hr⟩ := level_even x he
    rw [hl,hr]
    omega
  rcases level_odd x he with ⟨hl,hr⟩|⟨hr,hl⟩|⟨hx,hl,hr⟩
  · rw [hl,←hr]; nlinarith
  · rw [hr,←hl]; nlinarith
  · rw [hl,hr,hx]; norm_num

private def radial (x : State) (m : ℕ) : ℝ :=
  Real.sqrt ((level x : ℝ)^2 + m)

private theorem radial_sq (x : State) (m : ℕ) :
    radial x m ^ 2 = (level x : ℝ)^2 + m :=
  Real.sq_sqrt (by positivity)

private theorem radial_mean (x : State) (m : ℕ) :
    (radial (left x) m + radial (right x) m) / 2 ≤ radial x (m+1) := by
  apply le_of_sq_le_sq _ (show 0 ≤ radial x (m+1) from Real.sqrt_nonneg _)
  have h := radial_sq x (m+1)
  rw [Nat.cast_add, Nat.cast_one] at h
  nlinarith only [h, level_moment x, radial_sq (left x) m, radial_sq (right x) m,
    sq_nonneg (radial (left x) m - radial (right x) m)]

/-- Run m preliminary steps. Their contribution to the level is at most
the square root of the elapsed time, while excess energy decays geometrically. -/
private theorem burn_bound (A : ℝ) (ha : 1 ≤ A)
    (hu : ∀ x : State, ∀ t : ℕ, 1 ≤ t →
      surv t x * Real.sqrt t ≤ A * (1 + level x + energy x))
    (t : ℕ) (ht : 1 ≤ t) (m : ℕ) (x : State) :
    surv (t+m) x * Real.sqrt t ≤
      A * (1 + radial x m + 34 + (97/100 : ℝ)^m * (energy x - 34)) := by
  induction m generalizing x with
  | zero =>
    have h : radial x 0 = (level x : ℝ) := by
      simp only [radial,Nat.cast_zero,add_zero,Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [h,pow_zero,one_mul,Nat.add_zero]
    linarith [hu x t ht]
  | succ m ih =>
    have drift := mul_le_mul_of_nonneg_left (energy_drift x)
      (by positivity : 0 ≤ (97/100:ℝ)^m)
    have hm := radial_mean x m
    let f (y : State) := 1 + radial y m + 34 + (97/100:ℝ)^m * (energy y - 34)
    have combine : (f (left x) + f (right x))/2 ≤
        1 + radial x (m+1) + 34 + (97/100:ℝ)^(m+1) * (energy x - 34) := by
      dsimp only [f]
      rw [pow_succ]
      linarith [show 0 ≤ (97/100:ℝ)^m by positivity]
    rw [← Nat.add_assoc, surv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left combine (by linarith : 0 ≤ A))
    dsimp only [f]
    linarith [ih (left x), ih (right x)]

private theorem burn_small (x : State) (b : ℕ) (hb : energy x ≤ (2:ℝ)^b) :
    (97/100:ℝ)^(32*b) * (energy x - 34) ≤ 1 := by
  have h : (97/100:ℝ)^32 * 2 ≤ 1 := by norm_num
  calc
    _ ≤ (97/100:ℝ)^(32*b) * 2^b :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((97/100:ℝ)^32 * 2)^b := by rw [pow_mul,mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) h

private theorem radial_bound (x : State) (b : ℕ) :
    radial x (32*b) ≤ level x + 6 * Real.sqrt b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [radial_sq,Nat.cast_mul]
  norm_num
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b),
    show 0 ≤ (level x:ℝ) * Real.sqrt b by positivity, Nat.cast_nonneg b (α := ℝ)]

/-- A uniform tail estimate with square-root dependence on the bit length
of the initial energy. The constant is independent of the state. -/
theorem uniform_sqrt_of_crude (A : ℝ) (ha : 1 ≤ A)
    (hu : ∀ x : State, ∀ t : ℕ, 1 ≤ t →
      surv t x * Real.sqrt t ≤ A * (1 + level x + energy x)) :
    ∀ (x : State) (t b : ℕ), 1 ≤ t → energy x ≤ (2:ℝ)^b →
      surv t x * Real.sqrt t ≤ 72 * A * (1 + level x + Real.sqrt b) := by
  intro x t b ht hb
  have a0 : 0 ≤ A := by linarith
  by_cases short : t ≤ 64*b
  · have htime : (t : ℝ) ≤ 64 * (b:ℝ) := by exact_mod_cast short
    have hs : Real.sqrt t ≤ 8 * Real.sqrt b := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [htime,Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    calc
      _ ≤ 1 * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (uniform_surv_bounds x t).2 (Real.sqrt_nonneg _)
      _ ≤ 72 * 1 * (1 + level x + Real.sqrt b) := by
        linarith [show (0:ℝ) ≤ level x by positivity, Real.sqrt_nonneg b]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
        (by positivity)
  let s := t - 32*b
  have hs : 1 ≤ s := by dsimp [s]; omega
  have split : s + 32*b = t := by dsimp [s]; omega
  have htime : (t : ℝ) ≤ 2 * (s:ℝ) := by exact_mod_cast (show t ≤ 2*s by omega)
  have hroot : Real.sqrt t ≤ 2 * Real.sqrt s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [htime,Real.sq_sqrt (Nat.cast_nonneg s : (0:ℝ) ≤ s),
      show (0:ℝ) ≤ s by positivity]
  have h := burn_bound A ha hu s hs (32*b) x
  rw [split] at h
  calc
    _ ≤ surv t x * (2 * Real.sqrt s) :=
      mul_le_mul_of_nonneg_left hroot (uniform_surv_bounds x t).1
    _ = 2 * (surv t x * Real.sqrt s) := by ring
    _ ≤ 2 * (A * (1 + radial x (32*b) + 34 + (97/100 : ℝ)^(32*b) * (energy x - 34))) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 2 * (A * (36 * (1 + level x + Real.sqrt b))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ a0
      linarith [radial_bound x b,burn_small x b hb,Real.sqrt_nonneg b,
        show (0:ℝ) ≤ level x by positivity]
    _ = _ := by ring

theorem uniform_of_crude (A : ℝ) (ha : 1 ≤ A)
    (hu : ∀ x : State, ∀ t : ℕ, 1 ≤ t →
      surv t x * Real.sqrt t ≤ A * (1 + level x + energy x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : State) (t b : ℕ), 1 ≤ t → energy x ≤ (2:ℝ)^b →
      surv t x * Real.sqrt t ≤ C * (1 + level x + b) := by
  refine ⟨72*A,by linarith,?_⟩
  intro x t b ht hb
  refine (uniform_sqrt_of_crude A ha hu x t b ht hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have h : Real.sqrt b ≤ (b:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (show b ≤ b^2 by nlinarith)⟩
  linarith


end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

theorem root_bound (x : State) (t : ℕ) (ht : 1 ≤ t) :
    surv t x * Real.sqrt t ≤ 2 * (wallet x + 6 * level x) := by
  let H := t.sqrt + 1
  have hp := (paid_survival H t (by unfold H; omega) (Nat.lt_succ_sqrt' t).le x).trans
    (budget_bounds H x).2
  have hh : (H:ℝ) ≤ 2 * Real.sqrt t := by
    have hs : (t.sqrt:ℝ) ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) t.sqrt)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' t)
    have hu := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ t by exact_mod_cast ht)
    simp only [H,Nat.cast_add,Nat.cast_one]
    linarith only [hs,hu]
  have hc := add_nonneg (wallet_nonneg x)
    (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (Nat.cast_nonneg (α:=ℝ) (level x)))
  have hpos := Real.sqrt_pos.mpr (show (0:ℝ) < t by exact_mod_cast ht)
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),mul_comm (surv t x)]
  exact hp.trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring))

def scale : ℝ := 2 * (stake + 800000)
theorem scale_one : 1 ≤ scale := by
  unfold scale
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    ((show (1:ℝ) ≤ 800000 by norm_num).trans (le_add_of_nonneg_left stake_pos.le))

theorem basic_bound (x : State) (t : ℕ) (ht : 1 ≤ t) :
    surv t x * Real.sqrt t ≤ scale * (1 + level x + energy x) := by
  have he : 0 ≤ energy x := Real.sqrt_nonneg _
  have hl : (0:ℝ) ≤ level x := Nat.cast_nonneg _
  have hq : Q x ≤ energy x :=
    mul_le_of_le_one_left he (pow_le_one₀ (by norm_num) (by norm_num))
  have hr : reserve x ≤ 7800 := by
    apply le_trans (reserve_bounds x).2
    unfold ridge
    exact sub_le_self _ (by positivity)
  apply (root_bound x t ht).trans
  unfold scale wallet capital
  linarith only [he,hl,hq,hr,mul_nonneg stake_pos.le (bonus_nonneg x),
    mul_nonneg stake_pos.le he,mul_nonneg stake_pos.le hl]

/-- Uniform version. An initial normalized offset of size at most 4^b costs
only √b in the numerator. All clocks here count actual parity bits. -/
theorem uniform_tail (x : State) (t b : ℕ) (ht : 1 ≤ t) (hb : energy x ≤ (2:ℝ)^b) :
    surv t x * Real.sqrt t ≤ 72 * scale * (1 + level x + Real.sqrt b) :=
  uniform_sqrt_of_crude scale scale_one basic_bound x t b ht hb

/-- Two-sided estimate from every nonabsorbed state, with no lower cutoff other
than a positive clock. See surv_eq_fraction for the exact cylinder count. -/
theorem sharp (x : State) (hx : x ≠ (0,0)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℕ, 1 ≤ t →
      c₁ / Real.sqrt t ≤ surv t x ∧ surv t x ≤ c₂ / Real.sqrt t := by
  refine ⟨1/2,scale * (1 + level x + energy x),by norm_num,?_,?_⟩
  · have he : 0 ≤ energy x := Real.sqrt_nonneg _
    have hl : (0:ℝ) ≤ level x := Nat.cast_nonneg _
    exact (show (1:ℝ)/2 ≤ 1 by norm_num).trans
      (one_le_mul_of_one_le_of_one_le scale_one (by linarith only [he,hl]))
  intro t ht
  have hp := Real.sqrt_pos.mpr (show (0:ℝ) < t by exact_mod_cast ht)
  exact ⟨by rw [div_div]; exact surv_lower x hx t ht,
    (le_div_iff₀ hp).mpr (basic_bound x t ht)⟩

end
end CollatzConjecture.PairClockTail
