import Collatz.Community.Ledger.CommonLimit

/-!
# Deterministic cost of recovering from a low-gain inverse prefix

The exceptional event concerns one legal prefix at any permitted height.
This file proves the implication for each buyer outside that event. The
estimate for the cardinality of the exceptional set is a separate question.
-/

namespace CollatzConjecture.LongPrefix

open CrossLog RiseShadow ReferenceShared SparseCylinderFitsCount Function

/-- The endpoint is rounded down before comparing the integral excess. -/
def cap (M : ℕ) : ℕ := 1523*M / 1000

theorem cap_floor (M : ℕ) : cap M = ⌊1.523*(M:ℝ)⌋₊ := by
  apply Eq.symm
  rw [Nat.floor_eq_iff (by positivity)]
  have small : 1000*cap M ≤ 1523*M := by unfold cap; omega
  have large : 1523*M < 1000*(cap M + 1) := by unfold cap; omega
  have a : 1000*(cap M:ℝ) ≤ 1523*M := by exact_mod_cast small
  have b : 1523*(M:ℝ) < 1000*((cap M:ℝ)+1) := by exact_mod_cast large
  constructor <;> linarith only [a,b]

/-- The full inverse gain is defined even before the q-th inverse odd. -/
noncomputable def gain (q : ℕ) (w : List Bool) : ℝ :=
  ((3:ℝ)^w.count true * 2^q) / (2^w.length * 3^q)

theorem gain_eq {w : List Bool} {q e : ℕ} (cnt : w.count true = q+e) :
    gain q w = (2:ℝ)^(beta * (e:ℝ) - w.count false) := by
  have len : w.length = q+e+w.count false := by
    rw [← List.count_true_add_count_false w,cnt]
  rw [gain,cnt,len,pow_add 3 q,pow_add 2 (q+e),pow_add 2 q,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    Real.rpow_mul_natCast (by norm_num), WideRecords.beta_power, div_pow]
  field_simp

/-- A failed price gives the required strict upper bound on the gain. -/
theorem missed {w : List Bool} {q m mq y : ℕ}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (fail : 4*m+2 < 5308443*y) : gain q w < (5308443:ℝ)/4 := by
  have a := (RisePrice.scaled rise path).1
  have b : 4*(m+1) < 5308443*(y+1) := by omega
  have s : 3^w.count true * 2^q * 4 < 5308443 * (2^w.length * 3^q) := by
    apply Nat.lt_of_mul_lt_mul_right (a := y+1)
    calc
      _ = 4 * (3^w.count true * 2^q * (y+1)) := by ring
      _ ≤ 4 * ((2^w.length * 3^q) * (m+1)) := Nat.mul_le_mul_left _ a
      _ = 2^w.length * 3^q * (4*(m+1)) := by ring
      _ < 2^w.length * 3^q * (5308443*(y+1)) :=
        Nat.mul_lt_mul_of_pos_left b (by positivity)
      _ = _ := by ring
  rw [gain, div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast s

/-- The additive error from the whole inverse word costs at most 3^(2M)
after normalization. This includes arbitrary terminal doubles. -/
theorem paid_gain {w : List Bool} {M u m mq q e y : ℕ}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (price : 5308443*y ≤ 4*m+2) (cnt : w.count true = q+e) (short : e ≤ 2*M) :
    (2:ℝ)^20 < gain q w := by
  have tall : 5 * 3^(2*M) < m+1 := by
    rw [height, pow_mul, pow_add, pow_mul, mul_comm _ (2^82)]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) _) (by positivity))
      (Nat.le_mul_of_pos_right _ hu)
  have small : 2^20*y + 3^(2*M) < m+1 := by omega
  have err : (3^w.count true * 2^q) * 2^w.count false ≤
      (2^w.length * 3^q) * 3^(2*M) := by
    have le : q+w.count false ≤ w.length := by
      rw [← List.count_true_add_count_false w,cnt]; omega
    calc
      _ = 2^(q+w.count false) * 3^q * 3^e := by rw [cnt,pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
        (Nat.pow_le_pow_right (by decide) short)
  have exactGain : 2^20 * (2^w.length * 3^q) < 3^w.count true * 2^q := by
    by_contra! bad
    have s := (RisePrice.scaled rise path).2
    rw [Nat.mul_add _ y _] at s
    have a := Nat.mul_le_mul_right y bad
    have b := Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < 2^w.length * 3^q)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ (2^20)] at b
    omega
  rw [gain, lt_div_iff₀ (by positivity)]
  exact_mod_cast exactGain

/-- A lift admitting some qualifying prefix, prior to any choice of a
minimal payment or a particular meeting height. -/
def Exceptional (M u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧
  ∃ (m mq q z e : ℕ) (w : List Bool),
    m+1 = 2^(4*M+82)*u ∧ q ≤ 4*M+82 ∧ 2^q*(mq+1) = 3^q*(m+1) ∧
    Run mq w z ∧ w.count true = q+e ∧ M < e ∧ e ≤ cap M ∧
    (∀ j ≤ w.length, gain q (w.take j) ≤ 2^21) ∧
    (2:ℝ)^(-(0.00000002*(M:ℝ))) ≤ gain q w

private theorem orbit {x z : ℕ} {w : List Bool} (path : Run x w z) :
    shortcutStep^[w.length] z = x ∧ shortcutOddCount w.length z = w.count true := by
  induction path with
  | nil => simp [shortcutOddCount]
  | @double t z _ ih =>
    have even : Even (2*z) := by rw [Nat.even_iff]; omega
    have step : shortcutStep (2*z) = z := by rw [shortcutStep,ite_eq_left even]; omega
    rw [List.length_append,List.length_singleton,iterate_succ_apply,shortcutOddCount,step]
    simpa [even] using ih
  | @inverseOdd t z y _ edge ih =>
    have odd : ¬ Even y := by rw [Nat.even_iff]; omega
    have step : shortcutStep y = z := by rw [shortcutStep,ite_eq_right odd]; omega
    rw [List.length_append,List.length_singleton,iterate_succ_apply,shortcutOddCount,step]
    simpa [odd] using ih

/-- Minimality rules out every cheaper meeting, including at other heights.
When the putative excess is negative, the elementary price bound suffices. -/
theorem before {N k r q mq z : ℕ} {w : List Bool}
    (fit : Fits N k) (first : First N k r)
    (height : q ≤ 4*N+102) (rise : 2^q*(mq+1) = 3^q*(972*k+68))
    (path : Run mq w z) (less : w.count true < q+r) :
    gain q w < (5308443:ℝ)/4 := by
  have rise' : 2^q*(mq+1) = 3^q*(972*k+67+1) := rise
  apply missed rise' path
  by_contra! cash
  have positive : 0 < mq := by
    have gr : 2^q * 1 < 2^q * (mq+1) := by
      rw [rise]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) q)
        (by omega) (by positivity)
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left gr)
  have count : q < w.count true := by
    by_contra! bad
    obtain ⟨h,hu,_⟩ := RiseCount.data fit
    exact bad.not_gt (ReferencePrice.fits h hu rise' path cash (by omega)).1
  obtain ⟨hit,cnt⟩ := orbit path
  have visited : Visit N k (w.count true - q) :=
    ⟨q,w.length,z,mq,height,⟨rise,path.positive positive,by omega,hit⟩,by omega⟩
  have := first.2 _ visited
  omega

private theorem exponent_lt {a b : ℝ} (h : (2:ℝ)^a < 2^b) : a < b := by
  by_contra! h'
  exact h.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) h')

/-- Uniformity over the entire excess interval and over all possible
heights follows from the single exception test on the lift. -/
theorem depressed {N k r q mq z e : ℕ} {w : List Bool}
    (fit : Fits N k) (first : First N k r) (long : cap (N+5) < r)
    (outside : ¬ Exceptional (N+5) (RiseCount.number N k))
    (height : q ≤ 4*N+102) (rise : 2^q*(mq+1) = 3^q*(972*k+68))
    (path : Run mq w z) (cnt : w.count true = q+e) (lo : N+5 < e) (hi : e ≤ cap (N+5)) :
    gain q w < (2:ℝ)^(-(0.00000002*((N+5:ℕ):ℝ))) ∧
    beta * (e:ℝ) + 0.00000002*((N+5:ℕ):ℝ) < w.count false := by
  have bounded (j : ℕ) (_ : j ≤ w.length) : gain q (w.take j) ≤ 2^21 := by
    have h : Run mq (w.take j ++ w.drop j) z := by simpa using path
    obtain ⟨a,p⟩ := RiseStopMass.restrict_run h
    have hcnt := congrArg (List.count true) (List.take_append_drop j w)
    rw [List.count_append] at hcnt
    exact (before fit first height rise p (by omega)).le.trans (by norm_num)
  have low : gain q w < (2:ℝ)^(-(0.00000002*((N+5:ℕ):ℝ))) := by
    by_contra! high
    obtain ⟨h,hu,hlt⟩ := RiseCount.data fit
    exact outside ⟨hu,hlt,972*k+67,mq,q,z,e,w,h,by omega,rise,path,cnt,lo,hi,bounded,high⟩
  refine ⟨low,?_⟩
  rw [gain_eq cnt] at low
  linarith only [exponent_lt low]

theorem cap_lt {M r : ℕ} : cap M < r ↔ 1523*M < 1000*r := by
  unfold cap
  omega

private theorem beta_bounds : 0.584962 ≤ beta ∧ beta ≤ 0.584963 := by
  have a : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds
  rw [beta]
  constructor <;> linarith only [a.1,a.2]

/-- Recovering from any prescribed deficit costs this many extra odds.
The cut can include arbitrary doubles before or after its last odd. -/
theorem recover {q E r : ℕ} {p t : List Bool} {a : ℝ}
    (cnt : p.count true = q+E) (last : (p++t).count true = q+r)
    (low : gain q p < (2:ℝ)^(-a)) (high : (2:ℝ)^20 < gain q (p++t)) :
    (E:ℝ) + (a+20)/beta < r := by
  have h : (2:ℝ)^((20:ℕ):ℝ) < gain q (p++t) := by
    rw [Real.rpow_natCast]
    exact high
  rw [gain_eq cnt] at low
  rw [Nat.cast_ofNat, gain_eq last, List.count_append, Nat.cast_add] at h
  have b : 0 < beta := by linarith only [beta_bounds.1]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ b]
  linarith only [exponent_lt low,exponent_lt h,Nat.cast_nonneg (α := ℝ) (t.count false)]

theorem endpoint (M : ℕ) :
    1.523000034*(M:ℝ) < (cap M:ℝ) + (0.00000002*(M:ℝ)+20)/beta := by
  have b : 0 < beta := by linarith only [beta_bounds.1]
  have h : 1.523*(M:ℝ) < (cap M:ℝ)+1 := by
    rw [cap_floor]
    exact Nat.lt_floor_add_one _
  have lift : 0.000000034*(M:ℝ)+1 < (0.00000002*(M:ℝ)+20)/beta := by
    rw [lt_div_iff₀ b]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left beta_bounds.2 (by positivity))
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  linarith only [h,lift]

private theorem upper {M : ℕ} (large : 100 ≤ M) :
    (cap M:ℝ) + (0.00000002*(M:ℝ)+20)/beta < 2*M := by
  have b : 0 < beta := by linarith only [beta_bounds.1]
  have h : (cap M:ℝ) ≤ 1.523*M := by
    rw [cap_floor]
    exact Nat.floor_le (by positivity)
  have big : 100 ≤ (M:ℝ) := by exact_mod_cast large
  have top : (0.00000002*(M:ℝ)+20)/beta < 0.477*M := by
    rw [div_lt_iff₀ b]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left beta_bounds.1 (by positivity))
    linarith only [big]
  linarith only [h,top]

/-- A single low-gain cut suffices for the quantitative bound on a paid path.
The other prefixes need no gain restriction in this statement. -/
theorem paid_extra {M u m mq q y r : ℕ} {p t : List Bool}
    (large : 100 ≤ M) (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq (p++t) y)
    (price : 5308443*y ≤ 4*m+2) (cnt : (p++t).count true = q+r)
    (cut : p.count true = q+cap M) (low : gain q p < (2:ℝ)^(-(0.00000002*(M:ℝ)))) :
    (cap M:ℝ) + (0.00000002*(M:ℝ)+20)/beta < r ∧ 1.523000034*(M:ℝ) < r := by
  suffices cost : (cap M:ℝ) + (0.00000002*(M:ℝ)+20)/beta < r from
    ⟨cost,(endpoint _).trans cost⟩
  rcases le_or_gt r (2*M) with short | high
  · exact recover cut cnt low (paid_gain height hu rise path price cnt short)
  · exact (upper large).trans (by exact_mod_cast high)

/-- The lower bound concerns the original least payment over all heights
and clocks. No upper bound on that excess is assumed. -/
theorem extra {N k r : ℕ} (fit : Fits N k) (first : First N k r)
    (large : 100 ≤ N+5) (long : cap (N+5) < r)
    (outside : ¬ Exceptional (N+5) (RiseCount.number N k)) :
    (cap (N+5):ℝ) + (0.00000002*((N+5:ℕ):ℝ)+20)/beta < r ∧
    1.523000034*((N+5:ℕ):ℝ) < r := by
  obtain ⟨q,j,y,mq,qbound,⟨rise,_,cash,hit⟩,odds⟩ := first.1
  obtain ⟨h,hu,_⟩ := RiseCount.data fit
  obtain ⟨w,path,count⟩ := RiseCount.reversePath j y
  rw [hit] at path
  have cnt : w.count true = q+r := count.trans odds
  obtain ⟨p,t,z,eq,cl,pre,_⟩ := RiseCount.split_run (q := q+cap (N+5)) path (by omega)
  have big : N+5 < cap (N+5) := by unfold cap; omega
  have low := (depressed fit first long outside qbound rise pre cl big le_rfl).1
  rw [eq] at path cnt
  exact paid_extra large h hu rise path (by omega) cnt cl low

end CollatzConjecture.LongPrefix

/-!
# Dyadic shell counts on a simple finite shortcut orbit

Shift by h places among the listed states below 2^h. Every position
except for the last h either shifts below 2^(h−1) or has a parity
pattern with many odd departures. Subtracting the smaller sublevel
count gives a bound independent of the length of the orbit.
-/

namespace CollatzConjecture.PositiveOrbitShell

open Function Finset

/-- Record odd departures by the number of steps remaining after each. -/
def pattern : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | h+1, x =>
    if Even x then pattern h (shortcutStep x)
    else insert h (pattern h (shortcutStep x))

theorem pattern_subset (h x : ℕ) : pattern h x ⊆ range h := by
  induction h generalizing x with
  | zero => simp [pattern]
  | succ h ih =>
    rw [pattern, range_add_one]
    split
    · exact (ih (shortcutStep x)).trans (subset_insert _ _)
    · exact insert_subset_insert h (ih (shortcutStep x))

private theorem fresh (h x : ℕ) : h ∉ pattern h x :=
  fun he => (Nat.lt_irrefl h) (mem_range.mp (pattern_subset h x he))

theorem pattern_card (h x : ℕ) : (pattern h x).card = shortcutOddCount h x := by
  induction h generalizing x with
  | zero => simp [pattern, shortcutOddCount]
  | succ h ih =>
    rw [pattern, shortcutOddCount]
    split
    · exact ih _
    · rw [card_insert_of_notMem (fresh h _), ih]

private theorem step_even {x : ℕ} (hx : Even x) : 2 * shortcutStep x = x := by
  rw [shortcutStep, ite_eq_left hx]
  rw [Nat.even_iff] at hx
  omega

private theorem step_odd {x : ℕ} (hx : ¬ Even x) : 2 * shortcutStep x = 3*x+1 := by
  rw [shortcutStep, ite_eq_right hx]
  rw [Nat.even_iff] at hx
  omega

/-- One input residue modulo 2^h per parity record. -/
theorem pattern_mod {h x y : ℕ} (eq : pattern h x = pattern h y) :
    x ≡ y [MOD 2^h] := by
  induction h generalizing x y with
  | zero => simp [Nat.ModEq]; omega
  | succ h ih =>
    rw [pattern, pattern] at eq
    have hx := fresh h (shortcutStep x)
    have hy := fresh h (shortcutStep y)
    by_cases ex : Even x <;> by_cases ey : Even y
    · rw [ite_eq_left ex, ite_eq_left ey] at eq
      have he := (ih eq).mul_left' 2
      rwa [step_even ex,step_even ey,← pow_succ'] at he
    · rw [ite_eq_left ex, ite_eq_right ey] at eq
      exact (hx (eq.symm ▸ mem_insert_self h _)).elim
    · rw [ite_eq_right ex, ite_eq_left ey] at eq
      exact (hy (eq ▸ mem_insert_self h _)).elim
    · rw [ite_eq_right ex, ite_eq_right ey] at eq
      have same := congrArg (fun s : Finset ℕ => s.erase h) eq
      simp only [erase_insert hx, erase_insert hy] at same
      have he := (ih same).mul_left' 2
      rw [step_odd ex, step_odd ey, ← pow_succ'] at he
      exact Nat.ModEq.cancel_left_of_coprime
        ((show Nat.Coprime 2 3 by decide).pow_left (h+1)) (Nat.ModEq.add_right_cancel' 1 he)

/-- The full affine error is covered by one unit before multiplying
by three to the number of odd departures. -/
theorem iterate_bound (h x : ℕ) :
    2^h * shortcutStep^[h] x ≤ 3^shortcutOddCount h x * (x+2^h) := by
  induction h generalizing x with
  | zero => simp [shortcutOddCount]
  | succ h ih =>
    rw [iterate_succ_apply, pow_succ', mul_assoc, shortcutOddCount]
    apply (Nat.mul_le_mul_left 2 (ih (shortcutStep x))).trans
    rw [mul_left_comm, mul_add 2]
    split
    · rename_i hx
      rw [step_even hx,Nat.add_zero]
    · rename_i hx
      rw [step_odd hx,pow_succ,mul_assoc]
      have := Nat.two_pow_pos h
      exact Nat.mul_le_mul_left _ (by omega)

theorem small_iterate {h x : ℕ} (hx : x < 2^h) :
    shortcutStep^[h] x < 2 * 3^shortcutOddCount h x := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^h)
  calc
    _ ≤ _ := iterate_bound h x
    _ < 3^shortcutOddCount h x * (2^h+2^h) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ring

/-- Indices below the upper boundary of the h-th shell. -/
def below (s : ℕ → ℕ) (N h : ℕ) : Finset ℕ :=
  (range N).filter fun i => s i < 2^h

def visits (s : ℕ → ℕ) (N h : ℕ) : Finset ℕ :=
  (range N).filter fun i => 2^(h-1) ≤ s i ∧ s i < 2^h

def tail (h : ℕ) : ℕ :=
  ∑ i ∈ range (h+1) with 2^(h-2) < 3^i, Nat.choose h i

private theorem follow {s : ℕ → ℕ} {N i h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a)) (endpt : i+h < N) :
    s (i+h) = shortcutStep^[h] (s i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc, step _ (by omega), ih (by omega), iterate_succ_apply']

/-- A finite simple orbit can end before h steps. In that case all of
the points are accounted for by the terminal allowance. -/
theorem below_le {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    (below s N h).card ≤ (below s N (h-1)).card + h + tail h := by
  let part := (below s N h).filter fun i => i+h < N
  let test := fun i => 3^shortcutOddCount h (s i) ≤ 2^(h-2)
  have valid {i : ℕ} (p : i ∈ part) : i < N ∧ s i < 2^h ∧ i+h < N := by
    simp only [part,below,mem_filter,mem_range] at p
    exact ⟨p.1.1,p.1.2,p.2⟩
  have final : ((below s N h).filter (fun i => ¬ i+h < N)).card ≤ h := by
    calc
      _ ≤ (range h).card := by
        apply card_le_card_of_injOn (fun i => N-1-i)
        · intro i hi
          simp only [mem_coe,mem_filter,below,mem_range] at hi
          exact mem_range.mpr (show N-1-i < h by omega)
        · intro i hi j hj he
          simp only [mem_coe,mem_filter,below,mem_range] at hi hj
          change N-1-i = N-1-j at he
          omega
      _ = h := card_range h
  have low : (part.filter test).card ≤ (below s N (h-1)).card := by
    apply card_le_card_of_injOn (fun i => i+h)
    · intro i hi
      obtain ⟨p,few⟩ := mem_filter.mp hi
      obtain ⟨_,small,last⟩ := valid p
      refine mem_filter.mpr ⟨mem_range.mpr last,?_⟩
      change s (i+h) < 2^(h-1)
      rw [follow step last]
      calc
        _ < _ := small_iterate small
        _ ≤ 2 * 2^(h-2) := Nat.mul_le_mul_left _ few
        _ = _ := by rw [← pow_succ', show h-2+1 = h-1 by omega]
    · intro _ _ _ _ he
      exact Nat.add_right_cancel he
  let big := (range (h+1)).filter fun i => 2^(h-2) < 3^i
  have high : (part.filter (fun i => ¬ test i)).card ≤ tail h := by
    calc
      _ ≤ (big.biUnion (fun i => powersetCard i (range h))).card := by
        apply card_le_card_of_injOn (fun i => pattern h (s i))
        · intro i hi
          have many : 2^(h-2) < 3^shortcutOddCount h (s i) :=
            Nat.lt_of_not_ge (mem_filter.mp hi).2
          have sub := pattern_subset h (s i)
          have cap : (pattern h (s i)).card ≤ h := by simpa using card_le_card sub
          refine mem_biUnion.mpr ⟨(pattern h (s i)).card, mem_filter.mpr
            ⟨mem_range.mpr (by omega), by rwa [pattern_card]⟩, mem_powersetCard.mpr ⟨sub,rfl⟩⟩
        · intro i hi j hj he
          obtain ⟨li,xi,_⟩ := valid (mem_filter.mp hi).1
          obtain ⟨lj,xj,_⟩ := valid (mem_filter.mp hj).1
          exact simple li lj ((pattern_mod he).eq_of_lt_of_lt xi xj)
      _ ≤ ∑ i ∈ big, (powersetCard i (range h)).card := card_biUnion_le
      _ = _ := by simp only [tail,big,card_powersetCard,card_range]
  have p := card_filter_add_card_filter_not (s := below s N h) (fun i => i+h < N)
  have q := card_filter_add_card_filter_not (s := part) test
  unfold part at *
  omega

/-- Exact shell count by subtracting nested sublevels. -/
theorem visits_eq (s : ℕ → ℕ) (N h : ℕ) :
    (visits s N h).card = (below s N h).card - (below s N (h-1)).card := by
  have sub : below s N (h-1) ⊆ below s N h := by
    intro i hi
    obtain ⟨il,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨il,lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have eq : visits s N h = below s N h \ below s N (h-1) := by
    ext i
    simp only [visits,below,mem_filter,mem_sdiff,mem_range]
    omega
  rw [eq,card_sdiff_of_subset sub]

theorem shell_difference {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    (below s N h).card - (below s N (h-1)).card ≤
      h + ∑ i ∈ range (h+1) with 2^(h-2) < 3^i, Nat.choose h i := by
  have b := below_le step simple hh
  unfold tail at b
  omega

/-- The shell bound is independent of the number of states listed. -/
theorem visits_le {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    (visits s N h).card ≤ h + tail h := by
  rw [visits_eq]
  exact shell_difference step simple hh

theorem orbit_visits_le {x N h : ℕ}
    (simple : Set.InjOn (fun i => shortcutStep^[i] x) (Set.Iio N)) (hh : 2 ≤ h) :
    (visits (fun i => shortcutStep^[i] x) N h).card ≤ h + tail h :=
  visits_le (fun a _ => iterate_succ_apply' shortcutStep a x) simple hh

/-! ## A geometric estimate from the binomial formula -/

noncomputable def base : ℝ := (Real.sqrt 3 + 1) / Real.sqrt 2

theorem base_sq : base ^ 2 = 2 + Real.sqrt 3 := by
  rw [base,div_pow,Real.sq_sqrt (by norm_num)]
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem base_bounds : 1.5 ≤ base ∧ base ≤ 1.93186 := by
  have r : 1 ≤ Real.sqrt 3 := by
    simp
  have u : Real.sqrt 3 ≤ 1.73206 := Real.sqrt_le_iff.mpr (by norm_num)
  constructor
  · apply le_of_sq_le_sq _ (by unfold base; positivity)
    rw [base_sq]
    linarith only [r]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [base_sq]
    linarith only [u]

theorem base_twenty : base ^ 20 ≤ 2^19 :=
  (pow_le_pow_left₀ (by unfold base; positivity) base_bounds.2 20).trans (by norm_num)

private theorem weight {h i : ℕ} (hh : 2 ≤ h) (high : 2^(h-2) < 3^i) :
    Real.sqrt 2 ^ h ≤ 2 * Real.sqrt 3 ^ i := by
  have a : (2:ℝ)^(h-2) < 3^i := by exact_mod_cast high
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, pow_right_comm _ h 2, pow_right_comm _ i 2,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  exact (show (2:ℝ)^h = 2^2 * 2^(h-2) by rw [← pow_add,Nat.add_sub_of_le hh]).trans_le
    (mul_le_mul_of_nonneg_left a.le (by positivity))

/-- Weight each eligible parity code with (√3)^i. -/
theorem tail_le {h : ℕ} (hh : 2 ≤ h) : (tail h:ℝ) ≤ 2 * base^h := by
  let big := (range (h+1)).filter fun i => 2^(h-2) < 3^i
  rw [base,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ i ∈ big, (h.choose i:ℝ) * Real.sqrt 2^h := by
      rw [← sum_mul,tail,Nat.cast_sum]
    _ ≤ ∑ i ∈ big, 2 * (Real.sqrt 3^i * (h.choose i:ℝ)) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (weight hh (mem_filter.mp hi).2)
        (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ ∑ i ∈ range (h+1), 2 * (Real.sqrt 3^i * (h.choose i:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by simp [add_pow, mul_sum]

private theorem height_le {h : ℕ} (hh : 2 ≤ h) : (h:ℝ) ≤ base ^ h := by
  induction h, hh using Nat.le_induction with
  | base =>
    rw [base_sq]
    exact_mod_cast le_add_of_nonneg_right (Real.sqrt_nonneg (3:ℝ))
  | succ h hh ih =>
    have two : (2:ℝ) ≤ h := by exact_mod_cast hh
    rw [pow_succ,Nat.cast_succ]
    apply le_trans _ (mul_le_mul ih base_bounds.1 (by norm_num) (by unfold base; positivity))
    linarith only [two]

theorem geometric {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    ((visits s N h).card:ℝ) ≤ 3 * base^h := by
  have a : ((visits s N h).card:ℝ) ≤ (h:ℝ) + (tail h:ℝ) := by
    exact_mod_cast visits_le step simple hh
  linarith only [a, height_le hh, tail_le hh]

theorem exponential {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    ((visits s N h).card:ℝ) ≤ 3 * (2:ℝ)^(0.95 * (h:ℝ)) := by
  apply (geometric step simple hh).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_pow_le_pow_left₀ (show (20:ℕ) ≠ 0 by decide) (by positivity)
  rw [pow_right_comm, ← Real.rpow_mul_natCast (by norm_num),
    show 0.95 * (h:ℝ) * ((20:ℕ):ℝ) = (19:ℕ) * (h:ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (by norm_num), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by unfold base; positivity) base_twenty h

/-! ## A reciprocal estimate with no dependence on the orbit length -/

theorem shell_sum {s : ℕ → ℕ} {N h : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hh : 2 ≤ h) :
    ∑ i ∈ visits s N h, 1/(2*(s i:ℝ)) ≤ 3 * (base/2)^h := by
  calc
    _ ≤ ∑ _i ∈ visits s N h, (1:ℝ)/2^h := by
      refine sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
      have low : 2^(h-1) ≤ s i := (mem_filter.mp hi).2.1
      have le := Nat.mul_le_mul_left 2 low
      rw [← pow_succ',show h-1+1=h by omega] at le
      exact_mod_cast le
    _ = ((visits s N h).card:ℝ) / 2^h := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ 3 * base^h / 2^h := div_le_div_of_nonneg_right (geometric step simple hh) (by positivity)
    _ = _ := by rw [div_pow,mul_div_assoc]

theorem reciprocal {s : ℕ → ℕ} {N k : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N)) (hk : 2 ≤ k)
    (start : ∀ i < N, 2^(k-1) ≤ s i) :
    ∑ i ∈ range N, 1/(2*(s i:ℝ)) ≤ 90 * (base/2)^k := by
  have nonneg : 0 ≤ base/2 := by unfold base; positivity
  have aux (j : ℕ) (hj : k-1 ≤ j) :
      ∑ i ∈ below s N j, 1/(2*(s i:ℝ)) ≤
        90 * (base/2)^k - 90 * (base/2)^(j+1) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have empty : below s N (k-1) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,small⟩ := mem_filter.mp hi
        exact small.not_ge (start i (mem_range.mp hi))
      rw [empty,sum_empty,show k-1+1=k by omega,sub_self]
    | succ j hj ih =>
      have sub : below s N j ⊆ below s N (j+1) := by
        intro i hi
        obtain ⟨hi,lt⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have eq : below s N (j+1) \ below s N j = visits s N (j+1) := by
        ext i
        simp only [visits,below,mem_filter,mem_sdiff,mem_range,Nat.add_sub_cancel]
        omega
      rw [← sum_sdiff sub,eq,pow_succ _ (j+1)]
      apply (add_le_add (shell_sum step simple (by omega : 2 ≤ j+1)) ih).trans
      have ratio : base/2 ≤ 29/30 := by linarith only [base_bounds.2]
      linarith only [mul_le_mul_of_nonneg_left ratio (pow_nonneg nonneg (j+1))]
  let t := (range N).sup s + k
  have all : below s N t = range N := by
    apply filter_true_of_mem
    intro i hi
    have le : s i ≤ (range N).sup s := le_sup hi
    exact (le.trans (Nat.le_add_right _ k)).trans_lt Nat.lt_two_pow_self
  rw [← all]
  exact (aux t (by unfold t; omega)).trans (sub_le_self _ (by positivity))

/-- The twentieth-power bound has enough slack for a further decay factor. -/
theorem base_refined : (base / 2) * (1 + 1/120000) ≤ (2:ℝ)^(-0.05:ℝ) := by
  have sq : base^2 ≤ 3.732051 := by
    rw [base_sq]
    have h : Real.sqrt 3 ≤ 1.732051 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [h]
  apply le_of_pow_le_pow_left₀ (show (20:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,div_pow, ← Real.rpow_mul_natCast (by norm_num),
    show (-0.05:ℝ)*((20:ℕ):ℝ) = -(1:ℝ) by norm_num,
    Real.rpow_neg (by norm_num),Real.rpow_one]
  have b : base^20 ≤ (3.732051:ℝ)^10 := by
    rw [show (20:ℕ) = 2 * 10 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) sq _
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b
    (by positivity : (0:ℝ) ≤ 2^20)) (by positivity : (0:ℝ) ≤ (1+1/120000)^20)).trans
    (by norm_num)

/-- For M=N+5 the first-payment application starts above 2^(4M+61).
Bernoulli's inequality turns the strict exponential saving into a linear factor. -/
theorem at_height_linear {s : ℕ → ℕ} {N M : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N))
    (start : ∀ i < N, 2^(4*M+61) ≤ s i) :
    (∑ i ∈ range N, 1/(2*(s i:ℝ))) * (1 + (M:ℝ)/30000) ≤
      (45/4:ℝ) * 2^(-((M:ℝ)/5)) := by
  have b : 1 + (M:ℝ)/30000 ≤ (1 + 1/120000:ℝ)^(4*M+62) := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/120000) (4*M+62))
    push_cast
    linarith only
  calc
    _ ≤ 90 * (base/2)^(4*M+62) * (1 + 1/120000:ℝ)^(4*M+62) :=
      mul_le_mul (reciprocal step simple (by omega) start) b (by positivity)
        (by unfold base; positivity)
    _ ≤ 90 * ((2:ℝ)^(-0.05:ℝ))^(4*M+62) :=
      by rw [mul_assoc,← mul_pow]
         exact mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (by unfold base; positivity) base_refined _) (by norm_num)
    _ ≤ 90 * (2:ℝ)^(-((M:ℝ)/5)-(3:ℝ)) := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)) (by norm_num)
    _ = _ := by rw [Real.rpow_sub (by norm_num)]; norm_num; ring

theorem at_height {s : ℕ → ℕ} {N M : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N))
    (start : ∀ i < N, 2^(4*M+61) ≤ s i) :
    ∑ i ∈ range N, 1/(2*(s i:ℝ)) ≤ (45/4:ℝ) * 2^(-((M:ℝ)/5)) := by
  apply le_trans _ (at_height_linear step simple start)
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem at_height_large {s : ℕ → ℕ} {N M : ℕ}
    (step : ∀ a, a+1 < N → s (a+1) = shortcutStep (s a))
    (simple : Set.InjOn s (Set.Iio N))
    (start : ∀ i < N, 2^(4*M+61) ≤ s i) (big : 10^9 ≤ M) :
    ∑ i ∈ range N, 1/(2*(s i:ℝ)) ≤ (45/4:ℝ) * 2^(-((M:ℝ)/5)) / Real.sqrt M := by
  have h : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have p : (0:ℝ) < M := by linarith only [h]
  have r : Real.sqrt M ≤ 1 + (M:ℝ)/30000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left h p.le,p]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left r (by positivity)).trans (at_height_linear step simple start)

end CollatzConjecture.PositiveOrbitShell

/-!
# Terminal gain on a simple inverse path

Every inverse odd step reduces the product of gain and endpoint
by a relative factor determined by the input to the step.  A shell
estimate on the proper prefixes controls the full loss independently
of the length of the path.
-/

namespace CollatzConjecture.PaymentProduct

open Finset Function RiseShadow
open LongPrefix (gain)

/-- Relative loss at a departure in forward order. -/
noncomputable def loss (z : ℕ) : ℝ :=
  if Even z then 0 else 1 / (2 * (shortcutStep z : ℝ))

theorem loss_nonneg (z : ℕ) : 0 ≤ loss z := by
  unfold loss
  split <;> positivity

theorem loss_le_one (z : ℕ) : loss z ≤ 1 := by
  unfold loss
  split
  · exact zero_le_one
  · by_cases ht : shortcutStep z = 0
    · simp [ht]
    have ht' : (1:ℝ) ≤ shortcutStep z := by exact_mod_cast (show 1 ≤ shortcutStep z by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith

private theorem gain_double (q : ℕ) (w : List Bool) :
    gain q (w ++ [false]) = gain q w / 2 := by
  simp [gain, pow_succ]
  ring

private theorem gain_inverse (q : ℕ) (w : List Bool) :
    gain q (w ++ [true]) = gain q w * (3/2) := by
  simp [gain, pow_succ]
  field_simp

/-- The exact multiplicative correction, including a possibly empty rise. -/
theorem product {mq y : ℕ} {w : List Bool} (q : ℕ) (path : Run mq w y) :
    gain q w * y = gain q [] * mq *
      ∏ i ∈ range w.length, (1 - loss (shortcutStep^[i] y)) := by
  induction path with
  | nil => simp
  | @double w x _ ih =>
    have even : Even (2*x) := by rw [Nat.even_iff]; omega
    have step : shortcutStep (2*x) = x := by rw [shortcutStep,ite_eq_left even]; omega
    rw [gain_double, List.length_append, List.length_singleton, prod_range_succ']
    simp only [iterate_succ_apply, step, iterate_zero_apply, show loss (2*x) = 0 by simp [loss, even],
      sub_zero, mul_one, ← ih, Nat.cast_mul, Nat.cast_ofNat]
    ring
  | @inverseOdd w x y _ edge ih =>
    have odd : ¬ Even y := by rw [Nat.even_iff]; omega
    have step : shortcutStep y = x := by rw [shortcutStep,ite_eq_right odd]; omega
    have hx : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
    have eq : 2*(x:ℝ) = 3*(y:ℝ)+1 := by exact_mod_cast (show 2*x = 3*y+1 by omega)
    rw [gain_inverse, List.length_append, List.length_singleton, prod_range_succ']
    simp only [iterate_succ_apply, step, iterate_zero_apply, ← mul_assoc, ← ih]
    rw [loss, ite_eq_right odd, step]
    field_simp
    nlinarith only [congrArg (fun t : ℝ => gain q w * t) eq]

private theorem factors (s : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∑ i ∈ s, loss (f i) ≤ ∏ i ∈ s, (1 - loss (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (loss_le_one (f a))))
    have pos : 0 ≤ ∑ i ∈ s, loss (f i) := sum_nonneg fun i _ => loss_nonneg _
    nlinarith only [mul_nonneg (loss_nonneg (f a)) pos]

private theorem initial {m mq q : ℕ} (rise : 2^q*(mq+1) = 3^q*(m+1)) :
    gain q [] * mq = (m:ℝ)+1 - gain q [] ∧ gain q [] ≤ 1 := by
  have eq : (2:ℝ)^q*((mq:ℝ)+1) = 3^q*((m:ℝ)+1) := by exact_mod_cast rise
  simp only [gain, List.count_nil, List.length_nil, pow_zero, one_mul]
  constructor
  · field_simp
    linarith only [eq]
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- The initial rounding error is absorbed by one unit of the shell bound. -/
private theorem tall {M u m : ℕ} (big : 10^9 ≤ M) (height : m+1=2^(4*M+82)*u)
    (hu : 0 < u) :
    1 < ((m:ℝ)+1) * ((2:ℝ)^(-((M:ℝ)/5)) / Real.sqrt M) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hx : (2:ℝ)^(4*M+82) ≤ (m:ℝ)+1 := by
    exact_mod_cast (show 2^(4*M+82) ≤ m+1 by rw [height]; exact Nat.le_mul_of_pos_right _ hu)
  have hs : Real.sqrt M ≤ (M:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [hm]⟩
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (M:ℝ) := hs
    _ < (2:ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M))
    _ ≤ (2:ℝ)^(4*M+82) * (2:ℝ)^(-((M:ℝ)/5)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hm])
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

private theorem losses {M u m y n : ℕ}
    (big : 10^9 ≤ M) (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (simple : Set.InjOn (fun i : ℕ => shortcutStep^[i+1] y) (Set.Iio n))
    (fail : ∀ i < n, 4*m+2 < 5308443 * shortcutStep^[i+1] y) :
    ∑ i ∈ range n, loss (shortcutStep^[i] y) ≤
      (45/4:ℝ) * 2^(-((M:ℝ)/5)) / Real.sqrt M := by
  let s := fun i : ℕ => shortcutStep^[i+1] y
  have step : ∀ a, a+1 < n → s (a+1) = shortcutStep (s a) :=
    fun a _ => iterate_succ_apply' shortcutStep (a+1) y
  have start : ∀ i < n, 2^(4*M+61) ≤ s i := by
    have high : 2^(4*M+82) ≤ m+1 := by
      rw [height]
      exact Nat.le_mul_of_pos_right _ hu
    rw [show 4*M+82 = (4*M+61)+21 by omega, pow_add] at high
    intro i hi
    have : 4*m+2 < 5308443 * s i := fail i hi
    omega
  apply le_trans _ (PositiveOrbitShell.at_height_large step simple start big)
  apply sum_le_sum
  intro i _
  simp only [s, iterate_succ_apply', loss]
  split
  · positivity
  · exact le_rfl

/-- Uniform over the full inverse word, with no bound on its excess or clock. -/
theorem lower {M u m mq q y : ℕ} {w : List Bool}
    (big : 10^9 ≤ M) (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1)=3^q*(m+1)) (path : Run mq w y)
    (simple : Set.InjOn (fun i : ℕ => shortcutStep^[i+1] y) (Set.Iio w.length))
    (fail : ∀ i < w.length, 4*m+2 < 5308443 * shortcutStep^[i+1] y) :
    ((m:ℝ)+1) * (1-16*2^(-((M:ℝ)/5))/Real.sqrt M) < gain q w * y := by
  have sum := losses big height hu simple fail
  have pos : 0 ≤ ∑ i ∈ range w.length, loss (shortcutStep^[i] y) :=
    sum_nonneg fun i _ => loss_nonneg _
  have g : 0 ≤ gain q [] := by unfold gain; positivity
  have start := initial rise
  rw [product q path]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (factors (range w.length) (fun i => shortcutStep^[i] y)) (mul_nonneg g (by positivity)))
  rw [start.1]
  have lt := tall big height hu
  rw [mul_div_assoc 16]
  rw [mul_div_assoc (45/4:ℝ)] at sum
  have bound := mul_le_mul_of_nonneg_left sum (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
  linarith only [lt, bound, start.2, mul_nonneg g pos]

/-- In particular the first paid endpoint crosses the stated gain threshold. -/
theorem paid_gain {M u m mq q y : ℕ} {w : List Bool}
    (big : 10^9 ≤ M) (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1)=3^q*(m+1)) (path : Run mq w y)
    (simple : Set.InjOn (fun i : ℕ => shortcutStep^[i+1] y) (Set.Iio w.length))
    (fail : ∀ i < w.length, 4*m+2 < 5308443 * shortcutStep^[i+1] y)
    (price : 5308443*y ≤ 4*m+2) :
    (5308443:ℝ)/4 * (1-16*2^(-((M:ℝ)/5))/Real.sqrt M) < gain q w := by
  have low := lower big height hu rise path simple fail
  have cash : (5308443:ℝ)*y ≤ 4*(m:ℝ)+2 := by exact_mod_cast price
  have g : 0 < gain q w := by unfold gain; positivity
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
  linarith only [low, mul_le_mul_of_nonneg_left cash g.le, g]

end CollatzConjecture.PaymentProduct

/-!
# Shortest payments attaining the least excess

For a Fits buyer every affordable meeting has positive excess. Among the
meetings of least excess choose a shortest clock. Deleting a loop or paying
at a proper inverse prefix would shorten this clock without increasing the
odd count. This gives both hypotheses needed for the reciprocal sum along
the forward shortcut orbit.
-/

namespace CollatzConjecture.FirstSimple

open Function SparseCylinderFitsCount RiseShadow ReferenceActual ReferenceShared

/-- A clock attaining the specified excess anywhere on the permitted rise. -/
def Attains (N k r n : ℕ) : Prop :=
  ∃ q y mq, q ≤ 4*N+102 ∧ Meeting k q n y mq ∧ shortcutOddCount n y = q+r

variable {N k r q n y mq : ℕ}

/-- Shortest among all heights and all starting points at the least excess. -/
theorem shortest (first : First N k r) :
    ∃ n, IsLeast {j | Attains N k r j} n := by
  classical
  obtain ⟨q,j,y,mq,hq,hit,cnt⟩ := first.1
  have ex : ∃ t, Attains N k r t := ⟨j,q,y,mq,hq,hit,cnt⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

/-- This applies even when an initially proposed shortening would leave
fewer than q odd steps. An affordable meeting cannot have that count. -/
theorem no_shorter {j : ℕ} (fit : Fits N k) (first : First N k r)
    (best : IsLeast {t | Attains N k r t} n)
    (hq : q ≤ 4*N+102) (hit : Meeting k q j y mq)
    (cnt : shortcutOddCount j y ≤ q+r) : n ≤ j := by
  have more : q < shortcutOddCount j y := by
    by_contra! low
    obtain ⟨rise,_,cash,eq⟩ := hit
    obtain ⟨height,hu,_⟩ := RiseCount.data fit
    have rise' : 2^q*(mq+1) = 3^q*(972*k+67+1) := rise
    obtain ⟨v,path,odds⟩ := RiseCount.reversePath j y
    rw [eq] at path
    have := (ReferencePrice.fits height hu rise' path (by omega) (by omega)).1
    omega
  have visit : Visit N k (shortcutOddCount j y-q) := ⟨q,j,y,mq,hq,hit,by omega⟩
  have lower := first.2 _ visit
  exact best.2 (show Attains N k r j from ⟨q,y,mq,hq,hit,by omega⟩)

private theorem positive (hy : 0 < y) (i : ℕ) : 0 < shortcutStep^[i] y := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [iterate_succ_apply',shortcutStep]
    split
    · rename_i he
      rw [Nat.even_iff] at he
      omega
    · omega

/-- Every proper inverse prefix, including the empty one, strictly fails
the price. The index i=0 is the input to the final inverse letter. -/
theorem missed (fit : Fits N k) (first : First N k r)
    (best : IsLeast {t | Attains N k r t} n)
    (hq : q ≤ 4*N+102) (hit : Meeting k q n y mq)
    (cnt : shortcutOddCount n y = q+r) :
    ∀ i < n, 4*(972*k+67)+2 < 5308443 * shortcutStep^[i+1] y := by
  intro i hi
  by_contra! cash
  obtain ⟨rise,hy,_,meet⟩ := hit
  have prev : Meeting k q (n-(i+1)) (shortcutStep^[i+1] y) mq := by
    refine ⟨rise,positive hy _,by omega,?_⟩
    rwa [← iterate_add_apply,Nat.sub_add_cancel hi]
  have add := shortcutOddCount_add (i+1) (n-(i+1)) y
  rw [Nat.add_sub_of_le hi] at add
  have := no_shorter fit first best hq prev (by omega)
  omega

/-- A repeated vertex allows deletion of the intervening segment.
The argument covers both endpoints of the full trajectory. -/
theorem simple (fit : Fits N k) (first : First N k r)
    (best : IsLeast {t | Attains N k r t} n)
    (hq : q ≤ 4*N+102) (hit : Meeting k q n y mq)
    (cnt : shortcutOddCount n y = q+r) :
    Set.InjOn (fun i : ℕ => shortcutStep^[i] y) (Set.Iic n) := by
  have apart (i j : ℕ) (lt : i < j) (le : j ≤ n)
      (eq : shortcutStep^[i] y = shortcutStep^[j] y) : False := by
    obtain ⟨rise,hy,cash,meet⟩ := hit
    have short : Meeting k q (i+(n-j)) y mq := by
      refine ⟨rise,hy,cash,?_⟩
      rwa [Nat.add_comm,iterate_add_apply,eq,← iterate_add_apply,Nat.sub_add_cancel le]
    have mono := shortcutOddCount_add i (j-i) y
    rw [Nat.add_sub_of_le lt.le] at mono
    have before := shortcutOddCount_add j (n-j) y
    rw [Nat.add_sub_of_le le] at before
    have after := shortcutOddCount_add i (n-j) y
    rw [eq] at after
    have := no_shorter fit first best hq short (by omega)
    omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | h | gt
  · exact (apart i j lt hj eq).elim
  · exact h
  · exact (apart j i gt hi eq.symm).elim

/-- Convert the shortcut clock to an inverse word of the same length. -/
theorem reverse (n y : ℕ) : ∃ w : List Bool, Run (shortcutStep^[n] y) w y ∧
    w.length = n ∧ w.count true = shortcutOddCount n y := by
  induction n generalizing y with
  | zero => exact ⟨[], .nil, rfl, by simp [shortcutOddCount]⟩
  | succ n ih =>
    obtain ⟨w,hw,len,hc⟩ := ih (shortcutStep y)
    rw [iterate_succ_apply,shortcutOddCount]
    by_cases he : Even y
    · have e : 2 * shortcutStep y = y := by
        rw [shortcutStep,ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      exact ⟨w ++ [false],by simpa only [e] using Run.double hw,by simp [len],by simp [he,hc]⟩
    · have e : 2 * shortcutStep y + 2 = 3*(y+1) := by
        rw [shortcutStep,ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      exact ⟨w ++ [true],.inverseOdd hw e,by simp [len],by simp [he,hc]⟩

/-- Choose a minimizing payment with a simple, strictly unpaid list of
proper inverse prefixes, in forward orbit order. -/
theorem extract (fit : Fits N k) (first : First N k r) :
    ∃ (q mq y : ℕ) (w : List Bool), q ≤ 4*N+102 ∧
      2^q*(mq+1) = 3^q*(972*k+68) ∧ 0 < y ∧ 5308443*y ≤ 4*(972*k+67)+2 ∧
      Run mq w y ∧ w.count true = q+r ∧
      Set.InjOn (fun i : ℕ => shortcutStep^[i+1] y) (Set.Iio w.length) ∧
      (∀ i < w.length, 4*(972*k+67)+2 < 5308443 * shortcutStep^[i+1] y) := by
  obtain ⟨n,best⟩ := shortest first
  obtain ⟨q,y,mq,hq,hit,cnt⟩ := (show Attains N k r n from best.1)
  have inj := simple fit first best hq hit cnt
  have fail := missed fit first best hq hit cnt
  obtain ⟨rise,hy,cash,meet⟩ := hit
  obtain ⟨w,path,len,odds⟩ := reverse n y
  rw [meet] at path
  refine ⟨q,mq,y,w,hq,rise,hy,by omega,path,odds.trans cnt,?_,by rwa [len]⟩
  rw [len]
  intro i hi j hj eq
  exact Nat.add_right_cancel (inj (x₁ := i+1) (x₂ := j+1) hi hj eq)

/-- A nonempty payment with all proper prefixes unpaid ends in an inverse
odd step. Its final gain is strictly less than 3/2 times the price ratio. -/
theorem terminal {m : ℕ} {w : List Bool} (hm : 0 < m)
    (rise : 2^q*(mq+1) = 3^q*(m+1))
    (path : Run mq w y)
    (fail : ∀ i < w.length, 4*m+2 < 5308443 * shortcutStep^[i+1] y)
    (price : 5308443*y ≤ 4*m+2) :
    (∃ p x, w = p ++ [true] ∧ Run mq p x ∧ 2*x = 3*y+1 ∧ 4*m+2 < 5308443*x) ∧
    Odd y ∧ LongPrefix.gain q w < (3/2:ℝ)*(5308443/4) := by
  cases path with
  | nil =>
    have le : 2^q*(m+1) ≤ 2^q*(y+1) := by
      rw [rise]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) q)
    have := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos q)
    omega
  | @double p x path =>
    have he : Even (2*x) := by rw [Nat.even_iff]; omega
    have step : shortcutStep (2*x) = x := by rw [shortcutStep,ite_eq_left he]; omega
    have wrong := fail 0 (by simp)
    change 4*m+2 < 5308443 * shortcutStep (2*x) at wrong
    rw [step] at wrong
    omega
  | @inverseOdd p x y path edge =>
    have he : ¬ Even y := by rw [Nat.even_iff]; omega
    have step : shortcutStep y = x := by rw [shortcutStep,ite_eq_right he]; omega
    have prev := fail 0 (by simp)
    change 4*m+2 < 5308443 * shortcutStep y at prev
    rw [step] at prev
    refine ⟨⟨p,x,rfl,path,by omega,prev⟩,by rw [Nat.odd_iff]; omega,?_⟩
    have scale : LongPrefix.gain q (p ++ [true]) = (3/2:ℝ) * LongPrefix.gain q p := by
      simp [LongPrefix.gain,pow_succ]
      field_simp
    rw [scale]
    exact mul_lt_mul_of_pos_left (LongPrefix.missed rise path prev) (by norm_num)

/-- On odd endpoints the integer price has at least 27 units of slack.
The rounded bound is exact for every such y. -/
theorem price_odd (hy : Odd y) :
    (5308443*y ≤ 4*(972*k+67)+2 ↔ y ≤ 2*((144*k+196619)/393218)-1) ∧
    (5308443*y ≤ 4*(972*k+67)+2 → 5308443*y+27 ≤ 4*(972*k+67)+2) := by
  rw [Nat.odd_iff] at hy
  omega

/-- The final inverse odd step starts in the exact residue class and
between the rounded price threshold and the image of the last payable odd. -/
theorem terminal_window {x : ℕ} (edge : 2*x = 3*y+1)
    (fail : 4*(972*k+67)+2 < 5308443*x)
    (price : 5308443*y ≤ 4*(972*k+67)+2) :
    (4*(972*k+67)+2)/5308443+1 ≤ x ∧
    x ≤ (3*(2*((144*k+196619)/393218)-1)+1)/2 ∧ x % 3 = 2 := by
  have hy : Odd y := by rw [Nat.odd_iff]; omega
  have := (price_odd (k := k) hy).1.mp price
  omega

/-- A witness at the least excess satisfies both terminal gain bounds.
There is no cap on the excess, the height may be zero, and the clock is
bounded only by the minimality choice in `extract`. -/
theorem gain (fit : Fits N k) (first : First N k r) (big : 10^9 ≤ N+5) :
    ∃ (q mq y : ℕ) (w : List Bool), q ≤ 4*N+102 ∧
      2^q*(mq+1) = 3^q*(972*k+68) ∧ 0 < y ∧ 5308443*y ≤ 4*(972*k+67)+2 ∧
      Run mq w y ∧ w.count true = q+r ∧ Odd y ∧ 5308443*y+27 ≤ 4*(972*k+67)+2 ∧
      (5308443:ℝ)/4 * (1-16*2^(-(((N+5:ℕ):ℝ)/5))/Real.sqrt (N+5:ℕ)) <
        LongPrefix.gain q w ∧ LongPrefix.gain q w < (3/2:ℝ)*(5308443/4) := by
  obtain ⟨q,mq,y,w,hq,rise,hy,price,path,cnt,inj,fail⟩ := extract fit first
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  have rise' : 2^q*(mq+1) = 3^q*(972*k+67+1) := rise
  obtain ⟨_,odd,high⟩ := terminal (by omega) rise' path fail price
  have low := PaymentProduct.paid_gain big height hu rise' path inj fail price
  exact ⟨q,mq,y,w,hq,rise,hy,price,path,cnt,odd,(price_odd odd).2 price,low,high⟩

/-- Scalar form of the terminal restriction on the number of doubles. -/
theorem doubles (fit : Fits N k) (first : First N k r) (big : 10^9 ≤ N+5) :
    ∃ b : ℕ, (5308443:ℝ)/4 * (1-16*2^(-(((N+5:ℕ):ℝ)/5))/Real.sqrt (N+5:ℕ)) <
      (2:ℝ)^(CrossLog.beta * (r:ℝ) - b) ∧
      (2:ℝ)^(CrossLog.beta * (r:ℝ) - b) < (3/2:ℝ)*(5308443/4) := by
  obtain ⟨q,mq,y,w,_,_,_,_,_,cnt,_,_,low,high⟩ := gain fit first big
  rw [LongPrefix.gain_eq cnt] at low high
  exact ⟨w.count false,low,high⟩

end CollatzConjecture.FirstSimple
