import Mathlib
import Collatz.Ledger.SignedShortcutClock

/-!
# Counting targets by the reciprocal mass on their incoming paths

At a fixed number of steps remaining, a state determines its target.
Visits at different remaining times are counted separately, including
repetitions in a cycle. The terminal visit is excluded.
-/

namespace CollatzConjecture.HarmonicMeet
open Finset

variable {S W : Finset ℕ} {K L : ℕ} {η : ℝ}
  {f len start : ℕ → ℕ} {state path : ℕ → ℕ → ℕ}

/-- Distinct targets give distinct states at a common remaining time j. -/
theorem slice {j : ℕ} {x : ℕ → ℕ} {cost : ℕ → ℝ}
    (nonneg : ∀ a ∈ W, 0 ≤ cost a) (hit : ∀ i ∈ S, f^[j] (x i) = i) :
    (∑ i ∈ S, if x i ∈ W then cost (x i) else 0) ≤ ∑ a ∈ W, cost a := by
  have inj : Set.InjOn x (S : Set ℕ) := by
    intro i hi l hl eq
    exact (hit i hi).symm.trans ((congrArg (f^[j]) eq).trans (hit l hl))
  rw [← sum_image (f:=fun a => if a ∈ W then cost a else 0) inj,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun a ha => (mem_filter.mp ha).2
  · exact fun a ha _ => nonneg a ha

/-- Arbitrary finite support and nonnegative costs. At each remaining
time only the target equation is required. -/
theorem weighted {cost : ℕ → ℝ} (nonneg : ∀ a ∈ W, 0 ≤ cost a)
    (bound : ∀ i ∈ S, len i ≤ K)
    (hit : ∀ i ∈ S, ∀ j ∈ Icc 1 (len i), f^[j] (state i j) = i)
    (mass : ∀ i ∈ S, η ≤ ∑ j ∈ Icc 1 (len i),
      if state i j ∈ W then cost (state i j) else 0) :
    (S.card:ℝ)*η ≤ (K:ℝ) * ∑ a ∈ W, cost a := by
  let w (i j : ℕ) := if state i j ∈ W then cost (state i j) else 0
  have extend (i : ℕ) (hi : i ∈ S) :
      η ≤ ∑ j ∈ Icc 1 K, if j ≤ len i then w i j else 0 := by
    rw [← sum_filter]
    have eq : (Icc 1 K).filter (fun j => j ≤ len i) = Icc 1 (len i) := by
      ext j
      simp only [mem_filter,mem_Icc]
      have := bound i hi
      omega
    rw [eq]
    exact mass i hi
  calc
    (S.card:ℝ)*η = ∑ _ ∈ S, η := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ j ∈ Icc 1 K, if j ≤ len i then w i j else 0 :=
      sum_le_sum extend
    _ = ∑ j ∈ Icc 1 K, ∑ i ∈ S, if j ≤ len i then w i j else 0 := sum_comm
    _ ≤ ∑ _ ∈ Icc 1 K, ∑ a ∈ W, cost a := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      apply slice (f:=f) (j:=j) (x:=fun i => state i j) nonneg
      intro i hi
      obtain ⟨hiS,le⟩ := mem_filter.mp hi
      exact hit i hiS j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,le⟩)
    _ = (K:ℝ)*∑ a ∈ W, cost a := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

noncomputable def weight (L x : ℕ) : ℝ :=
  if x ∈ Icc 1 L then 1/(x:ℝ) else 0

/-- Reciprocal mass, indexed by the number j of steps still to go. -/
theorem meet (bound : ∀ i ∈ S, len i ≤ K)
    (hit : ∀ i ∈ S, ∀ j ∈ Icc 1 (len i), f^[j] (state i j) = i)
    (mass : ∀ i ∈ S, η ≤ ∑ j ∈ Icc 1 (len i), weight L (state i j)) :
    (S.card:ℝ)*η ≤ (K:ℝ) * ∑ x ∈ Icc 1 L, 1/(x:ℝ) :=
  weighted (cost:=fun x => 1/(x:ℝ)) (fun _ _ => by positivity) bound hit mass

theorem reverse_clocks (len : ℕ) (w : ℕ → ℝ) :
    (∑ t ∈ range len, w t) = ∑ j ∈ Icc 1 len, w (len-j) := by
  apply sum_bij' (fun t _ => len-t) (fun j _ => len-j)
  · intro t ht
    rw [mem_range] at ht
    rw [mem_Icc]
    omega
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · intro t ht
    rw [mem_range] at ht
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro t ht
    rw [mem_range] at ht
    rw [show len-(len-t)=t by omega]

/-- Forward orbit indexed from time zero, excluding its final visit. -/
theorem orbit (bound : ∀ i ∈ S, len i ≤ K)
    (finish : ∀ i ∈ S, f^[len i] (start i) = i)
    (mass : ∀ i ∈ S, η ≤ ∑ t ∈ range (len i), weight L (f^[t] (start i))) :
    (S.card:ℝ)*η ≤ (K:ℝ) * ∑ x ∈ Icc 1 L, 1/(x:ℝ) := by
  apply meet (f:=f) (state:=fun i j => f^[len i-j] (start i)) bound
  · intro i hi j hj
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le (mem_Icc.mp hj).2]
    exact finish i hi
  · intro i hi
    rw [← reverse_clocks (len i) (fun t => weight L (f^[t] (start i)))]
    exact mass i hi

/-- Equivalent path form for orbits supplied by their successive states. -/
theorem forward (bound : ∀ i ∈ S, len i ≤ K)
    (edge : ∀ i ∈ S, ∀ t < len i, path i (t+1) = f (path i t))
    (finish : ∀ i ∈ S, path i (len i) = i)
    (mass : ∀ i ∈ S, η ≤ ∑ t ∈ range (len i), weight L (path i t)) :
    (S.card:ℝ)*η ≤ (K:ℝ) * ∑ x ∈ Icc 1 L, 1/(x:ℝ) := by
  have eq (i : ℕ) (hi : i ∈ S) (t : ℕ) (ht : t ≤ len i) :
      f^[t] (path i 0) = path i t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),edge i hi _ ht]
  apply orbit (f:=f) (start:=fun i => path i 0) bound
  · intro i hi
    rw [eq i hi _ le_rfl,finish i hi]
  · intro i hi
    apply (mass i hi).trans_eq
    apply sum_congr rfl
    intro t ht
    rw [eq i hi t (mem_range.mp ht).le]

theorem reciprocal_le_log (L : ℕ) :
    (∑ x ∈ Icc 1 L, 1/(x:ℝ)) ≤ 1 + Real.log L := by
  have h := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem orbit_log (bound : ∀ i ∈ S, len i ≤ K)
    (finish : ∀ i ∈ S, f^[len i] (start i) = i)
    (mass : ∀ i ∈ S, η ≤ ∑ t ∈ range (len i), weight L (f^[t] (start i))) :
    (S.card:ℝ)*η ≤ (K:ℝ) * (1 + Real.log L) :=
  (orbit bound finish mass).trans (mul_le_mul_of_nonneg_left (reciprocal_le_log L)
    (Nat.cast_nonneg K))

end CollatzConjecture.HarmonicMeet

/-!
# Uniform shortcut clock estimates

All targets are handled at once, with no upper bound on their values.
Orbits may revisit states. Odd counts include the initial departure
when it is odd and exclude the arrival at the target.
-/

namespace CollatzConjecture.OrbitLog
open Finset HarmonicMeet

def step (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (3*x+1)/2

def odds (y j : ℕ) : ℕ := ∑ t ∈ range j, (step^[t] y)%2

noncomputable section

def lam : ℝ := Real.logb 2 3

def correction (x : ℕ) : ℝ :=
  if x%2 = 0 then 0 else Real.logb 2 (1+1/(3*(x:ℝ)))

def err (a y j : ℕ) : ℝ :=
  Real.logb 2 ((a:ℝ)/y) - ((odds y j:ℝ)*lam - j)

variable {x y a j J L : ℕ} {δ : ℝ}

theorem step_pos (h : 0 < x) : 0 < step x := by
  unfold step
  split <;> omega

theorem iterate_pos (h : 0 < y) (j : ℕ) : 0 < step^[j] y := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact step_pos ih

theorem growth (y j : ℕ) : 2^j * step^[j] y ≤ 4^(odds y j)*y := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    have one (x : ℕ) : 2*step x ≤ 4^(x%2)*x := by
      unfold step
      split
      · rename_i hx
        rw [hx,pow_zero]
        omega
      · rw [show x%2=1 by omega,pow_one]
        omega
    have add : odds y (j+1) = odds y j + step^[j] y % 2 := sum_range_succ _ _
    rw [add,pow_add,pow_succ,Function.iterate_succ_apply']
    calc
      _ = 2^j * (2*step (step^[j] y)) := mul_assoc _ _ _
      _ ≤ 2^j * (4^(step^[j] y % 2)*step^[j] y) :=
        Nat.mul_le_mul_left _ (one _)
      _ = 4^(step^[j] y % 2)*(2^j*step^[j] y) := by ring
      _ ≤ 4^(step^[j] y % 2)*(4^(odds y j)*y) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem length_le (positive : 0 < y) (up : y ≤ step^[j] y) : j ≤ 2*odds y j := by
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp
  rw [pow_mul,show (2:ℕ)^2=4 by norm_num]
  exact (mul_le_mul_iff_left₀ positive).mp
    ((Nat.mul_le_mul_left (2^j) up).trans (growth y j))

private theorem log_two : Real.logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem increment (hx : 0 < x) :
    Real.logb 2 (step x:ℝ) - Real.logb 2 (x:ℝ) =
      ((x%2:ℕ):ℝ)*lam - 1 + correction x := by
  have px : 0 < (x:ℝ) := by positivity
  by_cases even : x%2=0
  · have eq : (step x:ℝ) = (x:ℝ)/2 := by
      rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (by unfold step; rw [ite_eq_left even]; omega : step x * 2 = x)
    rw [eq,Real.logb_div px.ne' (by norm_num),log_two,correction,even]
    simp
  · have eq : (step x:ℝ) = (3*(x:ℝ)+1)/2 := by
      rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (by unfold step; rw [ite_eq_right even]; omega : step x * 2 = 3*x+1)
    have factor : 3*(x:ℝ)+1 = 3*x*(1+1/(3*(x:ℝ))) := by field_simp
    rw [eq,factor,Real.logb_div (by positivity) (by norm_num),log_two,
      Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by norm_num) px.ne',
      correction,ite_eq_right even,show x%2=1 by omega,Nat.cast_one,lam]
    ring

/-- Exact telescoping identity, measured in bits. -/
theorem telescope (positive : 0 < y) (finish : step^[j] y = a) :
    err a y j = ∑ t ∈ range j, correction (step^[t] y) := by
  subst a
  unfold err
  rw [Real.logb_div (by exact_mod_cast (iterate_pos positive j).ne')
    (by exact_mod_cast positive.ne')]
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    have add : odds y (j+1) = odds y j + step^[j] y % 2 := sum_range_succ _ _
    rw [sum_range_succ,Function.iterate_succ_apply',add,Nat.cast_add,Nat.cast_succ]
    linarith only [ih,increment (iterate_pos positive j)]

theorem correction_nonneg (x : ℕ) : 0 ≤ correction x := by
  unfold correction
  split
  · exact le_rfl
  · apply Real.logb_nonneg (by norm_num)
    exact le_add_of_nonneg_right (by positivity)

theorem err_nonneg (positive : 0 < y) (finish : step^[j] y = a) : 0 ≤ err a y j := by
  rw [telescope positive finish]
  exact sum_nonneg fun _ _ => correction_nonneg _

theorem correction_lt (hx : 0 < x) : correction x < 1/(2*(x:ℝ)) := by
  have px : 0 < (x:ℝ) := by positivity
  unfold correction
  split
  · positivity
  · rw [Real.logb,div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have lo : (2:ℝ)/3 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have upper := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(3*(x:ℝ)))
    calc
      _ ≤ 1 / (3*(x:ℝ)) := by linarith only [upper]
      _ = 1 / (2*(x:ℝ))*(2/3) := by ring
      _ < _ := mul_lt_mul_of_pos_left lo (by positivity)

theorem truncated (hx : 0 < x) (hl : 0 < L) :
    correction x ≤ (weight L x + ((x%2:ℕ):ℝ)/L)/2 := by
  by_cases small : x ≤ L
  · have mem : x ∈ Icc 1 L := mem_Icc.mpr ⟨hx,small⟩
    rw [weight,ite_eq_left mem]
    apply (correction_lt hx).le.trans
    have h : (0:ℝ) ≤ ((x%2:ℕ):ℝ)/L := by positivity
    rw [show 1/(2*(x:ℝ)) = 1/x/2 by ring]
    linarith only [h]
  · have miss : x ∉ Icc 1 L := by simp [small]
    rw [weight,ite_eq_right miss,zero_add]
    by_cases even : x%2=0
    · simp [correction,even]
    · rw [show x%2=1 by omega,Nat.cast_one]
      apply (correction_lt hx).le.trans
      rw [show 1/(2*(x:ℝ)) = 1/x/2 by ring]
      gcongr
      omega

/-- The uncounted states above L contribute at most odds/(2L). -/
theorem err_le (positive : 0 < y) (finish : step^[j] y = a) (hl : 0 < L) :
    err a y j ≤ ((∑ t ∈ range j, weight L (step^[t] y)) + (odds y j:ℝ)/L)/2 := by
  rw [telescope positive finish,odds,Nat.cast_sum,Finset.sum_div,← sum_add_distrib,
    Finset.sum_div]
  exact sum_le_sum fun t _ => truncated (iterate_pos positive t) hl

/-- An excessive correction forces reciprocal mass on the retained states. -/
theorem mass_lb (positive : 0 < y) (finish : step^[j] y = a)
    (small : odds y j ≤ J) (large : δ/4 ≤ err a y j)
    (hl : 0 < L) (cut : 8*(J:ℝ) ≤ (L:ℝ)*δ) :
    3*δ/8 ≤ ∑ t ∈ range j, weight L (step^[t] y) := by
  have p : (odds y j:ℝ) ≤ J := by exact_mod_cast small
  have tail : (odds y j:ℝ)/L ≤ δ/8 := by
    rw [div_le_iff₀ (by positivity : 0 < (L:ℝ))]
    linarith only [p,cut]
  linarith only [large,tail,err_le positive finish hl]

def Bad (J : ℕ) (δ : ℝ) (a : ℕ) : Prop :=
  ∃ y j : ℕ, 0 < y ∧ y ≤ a ∧ step^[j] y = a ∧ odds y j ≤ J ∧ δ/4 ≤ err a y j

/-- A finite set of distinct targets can be counted using one witness
per target. The witnesses need not be disjoint or simple. -/
theorem finite_mass {S : Finset ℕ} (hl : 0 < L) (cut : 8*(J:ℝ) ≤ (L:ℝ)*δ)
    (bad : ∀ a ∈ S, Bad J δ a) :
    (S.card:ℝ)*(3*δ/8) ≤ 2*J*(1+Real.log L) := by
  unfold Bad at bad
  choose! start len witness using bad
  have bound (a : ℕ) (ha : a ∈ S) : len a ≤ 2*J := by
    obtain ⟨pos,up,finish,small,_⟩ := witness a ha
    exact (length_le (j:=len a) pos (finish.symm ▸ up)).trans (Nat.mul_le_mul_left 2 small)
  have hit (a : ℕ) (ha : a ∈ S) : step^[len a] (start a) = a := (witness a ha).2.2.1
  have mass (a : ℕ) (ha : a ∈ S) :
      3*δ/8 ≤ ∑ t ∈ range (len a), weight L (step^[t] (start a)) := by
    obtain ⟨pos,_,finish,small,large⟩ := witness a ha
    exact mass_lb pos finish small large hl cut
  simpa using orbit_log bound hit mass

theorem finite_bound {S : Finset ℕ} (hd : 0 < δ)
    (hl : 0 < L) (cut : 8*(J:ℝ) ≤ (L:ℝ)*δ)
    (bad : ∀ a ∈ S, Bad J δ a) :
    (S.card:ℝ) ≤ 8*(J:ℝ)*(1+Real.log L)/δ := by
  rw [le_div_iff₀ hd]
  have nn : 0 ≤ (S.card:ℝ)*δ := by positivity
  linarith only [nn,finite_mass hl cut bad]

/-- The exceptional set is finite over the entire positive line. -/
theorem finite_bad (hd : 0 < δ) (hl : 0 < L) (cut : 8*(J:ℝ) ≤ (L:ℝ)*δ) :
    {a | Bad J δ a}.Finite := by
  by_contra infinite
  obtain ⟨n,hn⟩ := exists_nat_gt (8*(J:ℝ)*(1+Real.log L)/δ)
  obtain ⟨s,sub,card⟩ := Set.Infinite.exists_subset_card_eq infinite n
  have upper := finite_bound (S:=s) hd hl cut (fun _ ha => sub ha)
  rw [card] at upper
  exact hn.not_ge upper

/-- A single finite set works simultaneously for all payers and clocks.
Only positivity of the tolerance and a positive bound on odds are needed. -/
theorem uniform (hj : 1 ≤ J) (hd : 0 < δ) :
    ∃ S : Finset ℕ, (S.card:ℝ) ≤
      8*(J:ℝ)*(1+Real.log (⌈8*(J:ℝ)/δ⌉₊:ℕ))/δ ∧
      ∀ a ∉ S, ∀ y j, 0 < y → y ≤ a → step^[j] y = a → odds y j ≤ J →
        0 ≤ err a y j ∧ err a y j < δ/4 := by
  let L := ⌈8*(J:ℝ)/δ⌉₊
  have jp : 0 < J := hj
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have cut : 8*(J:ℝ) ≤ (L:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have finite := finite_bad hd hl cut
  refine ⟨finite.toFinset,finite_bound hd hl cut (fun a ha => finite.mem_toFinset.mp ha),?_⟩
  intro a ha y j pos up finish small
  refine ⟨err_nonneg pos finish,?_⟩
  by_contra! large
  exact ha (finite.mem_toFinset.mpr ⟨y,j,pos,up,finish,small,large⟩)

end
end CollatzConjecture.OrbitLog

/-!
# Recovering two signed clocks from a single terminal height

For a fixed target outside the exceptional finite set, all admissible
paths satisfy the same error estimate. Extending a lower meeting along
the forced odd rise keeps both signed clocks unchanged.
-/

namespace CollatzConjecture.ClockRecovery
open Function OrbitLog

variable {H q w y j m a p P J D : ℕ} {δ : ℝ}

theorem step_eq : step = shortcutStep := by
  funext n
  simp only [step, shortcutStep, Nat.even_iff]

theorem count_eq (y j : ℕ) : odds y j = shortcutOddCount j y := by
  induction j with
  | zero => simp [odds,shortcutOddCount]
  | succ j ih =>
    have h : odds y (j+1) = odds y j + step^[j] y % 2 := Finset.sum_range_succ _ _
    rw [h, ih, step_eq, shortcutOddCount_add]
    congr 1
    simp only [shortcutOddCount, zero_add, Nat.even_iff]
    split <;> omega

/-- If a shifted state has k factors of two, its next k departures are odd. -/
theorem ascent {v u : ℕ} (k : ℕ) (start : u+1=2^k*v) :
    shortcutStep^[k] u + 1 = 3^k*v ∧ shortcutOddCount k u = k := by
  induction k generalizing v u with
  | zero => simpa [shortcutOddCount] using start
  | succ k ih =>
    rw [pow_succ, mul_assoc] at start
    have eq : u+1=2*(2^k*v) := by rw [start]; ring
    have odd : ¬Even u := by rw [Nat.even_iff]; omega
    have h : shortcutStep u + 1 = 2^k*(3*v) := by
      rw [shortcutStep, ite_eq_right odd, show 2^k*(3*v) = 3*(2^k*v) by ring]
      omega
    obtain ⟨term,ct⟩ := ih h
    rw [iterate_succ_apply, term, shortcutOddCount, ite_eq_right odd, ct, pow_succ, mul_assoc]
    exact ⟨rfl,rfl⟩

/-- Append precisely H-q odd steps, including the empty suffix at H. -/
theorem extend (le : q ≤ H) (rise : 2^q*(m+1) = 3^q*(2^H*w))
    (hit : shortcutStep^[j] y = m) :
    shortcutStep^[j+(H-q)] y = 3^H*w-1 ∧
    shortcutOddCount (j+(H-q)) y = shortcutOddCount j y + (H-q) := by
  have h : m+1 = 2^(H-q)*(3^q*w) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^q by positivity)
    rw [rise]
    conv_lhs => rw [show H = q+(H-q) from (Nat.add_sub_of_le le).symm,pow_add]
    ring
  obtain ⟨term,ct⟩ := ascent (H-q) h
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le] at term
  rw [shortcutOddCount_add, hit, ct, add_comm j (H-q), iterate_add_apply, hit]
  exact ⟨by omega,rfl⟩

/-- Separation for differences of odd counts. -/
def Gap (J : ℕ) (δ : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ J → ∀ z : ℤ, δ ≤ |(d:ℝ)*lam - z|

private theorem smaller {i k : ℤ} (gap : Gap J δ) (lt : p < P) (bound : P ≤ J) :
    δ ≤ |((P:ℝ)*lam - k) - ((p:ℝ)*lam - i)| := by
  have h := gap (P-p) (by omega) (by omega) (k-i)
  rw [Nat.cast_sub lt.le, Int.cast_sub] at h
  convert h using 2
  ring

/-- The clock may be signed. No bound on its absolute value is needed. -/
theorem identify {i k : ℤ} (gap : Gap J δ) (small : δ ≤ 1/2)
    (left : p ≤ J) (right : P ≤ J)
    (close : |((p:ℝ)*lam - i) - ((P:ℝ)*lam - k)| < δ) :
    p = P ∧ i = k := by
  rcases lt_trichotomy p P with lt|eq|gt
  · rw [abs_sub_comm] at close
    exact False.elim ((smaller gap lt right).not_gt close)
  · subst P
    refine ⟨rfl, ?_⟩
    have ab := abs_lt.mp close
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
      linarith
    · have h : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
      linarith
  · exact False.elim ((smaller gap gt left).not_gt close)

def Accurate (δ : ℝ) (J a : ℕ) : Prop :=
  ∀ y j : ℕ, 0 < y → y ≤ a → shortcutStep^[j] y = a → shortcutOddCount j y ≤ J →
    0 ≤ Real.logb 2 ((a:ℝ)/y) - ((shortcutOddCount j y:ℝ)*lam - j) ∧
    Real.logb 2 ((a:ℝ)/y) - ((shortcutOddCount j y:ℝ)*lam - j) < δ/4

/-- Recover an actual pair of clocks from the error interval. -/
theorem recover {k : ℤ} (gap : Gap J δ) (small : δ ≤ 1/2)
    (accurate : Accurate δ J a) (pos : 0 < y) (price : y ≤ a)
    (hit : shortcutStep^[j] y = a) (bound : shortcutOddCount j y ≤ J)
    (range : P ≤ J)
    (close : |Real.logb 2 ((a:ℝ)/y) - ((P:ℝ)*lam - k)| ≤ δ/4) :
    shortcutOddCount j y = P ∧ (j:ℤ) = k := by
  have e := accurate y j pos price hit bound
  refine identify gap small bound range ?_
  rw [Int.cast_natCast]
  have ab := abs_le.mp close
  apply abs_lt.mpr
  constructor <;> linarith

/-- The count stated with the project's shortcut map, with an explicit
ceiling for the cutoff. -/
theorem count {S : Finset ℕ} (hj : 1 ≤ J) (hd : 0 < δ)
    (h : ∀ a ∈ S, ∃ y j : ℕ, 0 < y ∧ y ≤ a ∧ shortcutStep^[j] y = a ∧
      shortcutOddCount j y ≤ J ∧ δ/4 ≤
      Real.logb 2 ((a:ℝ)/y) - ((shortcutOddCount j y:ℝ)*lam - j)) :
    (S.card:ℝ) ≤ 8*(J:ℝ)*(1+Real.log (⌈8*(J:ℝ)/δ⌉₊:ℕ))/δ := by
  have jp : 0 < J := hj
  refine finite_bound hd (Nat.ceil_pos.mpr (by positivity))
    ((div_le_iff₀ hd).mp (Nat.le_ceil _)) ?_
  intro a ha
  simpa only [Bad,err,count_eq,step_eq] using h a ha

theorem exceptional (hj : 1 ≤ J) (hd : 0 < δ) :
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ 8*(J:ℝ)*(1+Real.log (⌈8*(J:ℝ)/δ⌉₊:ℕ))/δ ∧
      ∀ a ∉ S, Accurate δ J a := by
  obtain ⟨S,b,all⟩ := OrbitLog.uniform hj hd
  refine ⟨S,b,?_⟩
  simpa only [Accurate,err,count_eq,step_eq] using all

/-- Heights are extended to H before observing the logarithmic ratio. -/
noncomputable def observed (H w y : ℕ) : ℝ :=
  Real.logb 2 (((3^H*w-1:ℕ):ℝ)/y) - ((H:ℝ)*lam-H)

/-- A normalized proposed pair r,t pins down both signed clocks of
every actual meeting through D. The bound on r includes negative excesses. -/
theorem height_recovery {r t : ℤ} (gap : Gap (H+D) δ) (small : δ ≤ 1/2)
    (accurate : Accurate δ (H+D) (3^H*w-1))
    (pos : 0 < y) (price : 5308443*y+2 ≤ 4*(2^H*w)) (le : q ≤ H)
    (rise : 2^q*(m+1) = 3^q*(2^H*w)) (hit : shortcutStep^[j] y = m)
    (bound : shortcutOddCount j y ≤ q+D)
    (range : -(H:ℤ) ≤ r ∧ r ≤ D)
    (close : |observed H w y - ((r:ℝ)*lam - t)| ≤ δ/4) :
    (shortcutOddCount j y:ℤ) - q = r ∧ (j:ℤ) - q = t := by
  have big : 2^H*w ≤ 3^H*w :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) H)
  have fee : y ≤ 3^H*w-1 := by omega
  obtain ⟨h,c⟩ := extend le rise hit
  let P := ((H:ℤ)+r).toNat
  have pc : (P:ℤ) = (H:ℤ)+r := Int.toNat_of_nonneg (by omega)
  have cast : (P:ℝ) = (H:ℝ)+r := by exact_mod_cast pc
  have near : |Real.logb 2 (((3^H*w-1:ℕ):ℝ)/y) -
      ((P:ℝ)*lam - (((H:ℤ)+t:ℤ):ℝ))| ≤ δ/4 := by
    rw [cast,Int.cast_add,Int.cast_natCast]
    unfold observed at close
    convert close using 2
    ring
  have pb : shortcutOddCount (j+(H-q)) y ≤ H+D := by omega
  have pr : P ≤ H+D := by omega
  obtain ⟨oddsEq,timeEq⟩ := recover gap small accurate pos fee h pb pr near
  clear * - c oddsEq timeEq pc le
  omega

/-- Distinct positive lifts have distinct common targets, so no extra
factor for the number of permitted heights is needed. -/
theorem lift_bound (h : 1 ≤ H+D) (hd : 0 < δ) :
    ∃ S : Finset ℕ, (S.card:ℝ) ≤
      8*((H+D:ℕ):ℝ)*(1+Real.log (⌈8*((H+D:ℕ):ℝ)/δ⌉₊:ℕ))/δ ∧
      ∀ w, 0 < w → w ∉ S → Accurate δ (H+D) (3^H*w-1) := by
  classical
  obtain ⟨T,b,good⟩ := exceptional h hd
  let f : ℕ → ℕ := fun a => (a+1)/3^H
  refine ⟨T.image f, (Nat.cast_le.mpr Finset.card_image_le).trans b, ?_⟩
  intro w pos outside
  apply good
  intro inside
  apply outside
  refine Finset.mem_image.mpr ⟨_,inside,?_⟩
  have hp : 0 < 3^H*w := by positivity
  unfold f
  rw [Nat.sub_add_cancel hp,Nat.mul_div_cancel_left _ (by positivity)]

/-- The positive real ratio incorporates the minus one in the target. -/
theorem observed_eq (pos : 0 < y) (up : y ≤ 3^H*w-1) :
    observed H w y = Real.logb 2 (((2:ℝ)^H*w-(2/3:ℝ)^H)/y) := by
  have ha : 0 < 3^H*w-1 := lt_of_lt_of_le pos up
  have h : ((2:ℝ)^H*w-(2/3:ℝ)^H)/y =
      (2/3:ℝ)^H * (((3^H*w-1:ℕ):ℝ)/y) := by
    rw [Nat.cast_sub (show 1 ≤ 3^H*w by omega),Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,div_pow]
    field_simp
  rw [observed,h,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    Real.logb_div (x:=2) (y:=3) (by norm_num) (by norm_num),lam]
  have two : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [two]
  ring

/-- One canonical iterate decides whether a payer has a meeting at
any of the allowed heights. An orbit check is still required. -/
theorem any_iff {r t : ℤ} (gap : Gap (H+D) δ) (small : δ ≤ 1/2)
    (accurate : Accurate δ (H+D) (3^H*w-1))
    (pos : 0 < y) (price : 5308443*y+2 ≤ 4*(2^H*w))
    (range : -(H:ℤ) ≤ r ∧ r ≤ D)
    (close : |observed H w y - ((r:ℝ)*lam - t)| ≤ δ/4) :
    (∃ q m j : ℕ, q ≤ H ∧ 2^q*(m+1) = 3^q*(2^H*w) ∧
      shortcutStep^[j] y = m ∧ shortcutOddCount j y ≤ q+D) ↔
    0 ≤ (H:ℤ)+t ∧ shortcutStep^[((H:ℤ)+t).toNat] y = 3^H*w-1 ∧
      (shortcutOddCount ((H:ℤ)+t).toNat y:ℤ) = (H:ℤ)+r := by
  constructor
  · rintro ⟨q,m,j,le,rise,hit,ct⟩
    obtain ⟨excess,clock⟩ := height_recovery gap small accurate pos price le rise hit ct range close
    obtain ⟨finish,num⟩ := extend le rise hit
    have eq : ((H:ℤ)+t).toNat = j+(H-q) := by omega
    rw [eq,finish,num]
    omega
  · rintro ⟨_,finish,num⟩
    refine ⟨H,3^H*w-1,((H:ℤ)+t).toNat,le_rfl,?_,finish,by omega⟩
    have big : 2^H*w ≤ 3^H*w :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) H)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3^H*w)]
    ring

end CollatzConjecture.ClockRecovery
