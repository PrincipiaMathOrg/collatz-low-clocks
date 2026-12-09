import Collatz.Community.Routes.RoundedCycleSearch

/-!
# Certified search for binary normalized Collatz profiles

A complete per-schedule arithmetic search with sound interval skipping,
global raw fixed-point bounds, exact binary bounds, and actual positive
odd cycle reconstruction. The mechanical quantitative corollary is
explicitly for lower floor-difference schedules. There is no assertion
of uniform cycle exclusion or of either global Collatz obligation.
-/

/-!
# Certified finite extremal fixed-point searches on the natural numbers

For a monotone map preserving `[0,B]`, its iterates from the upper and lower
endpoints stabilize by iteration `B`. The resulting algorithms return the
greatest fixed point in that interval and the least fixed point globally.
-/

namespace CollatzConjecture.RoundedSearchExtrema

/-- The finite descending search, requiring exactly `B` evaluations. -/
def greatestFixed (f : ℕ → ℕ) (B : ℕ) : ℕ := f^[B] B

/-- The finite ascending search, requiring exactly `B` evaluations. -/
def leastFixed (f : ℕ → ℕ) (B : ℕ) : ℕ := f^[B] 0

theorem upper_step {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) (n : ℕ) : f^[n + 1] B ≤ f^[n] B := by
  simpa only [Function.iterate_succ_apply] using (hf.iterate n) hB

theorem lower_step {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    f^[n] 0 ≤ f^[n + 1] 0 := by
  simpa only [Function.iterate_succ_apply] using
    (hf.iterate n) (Nat.zero_le (f 0))

theorem upper_iterate_le {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) (n : ℕ) : f^[n] B ≤ B := by
  induction n with
  | zero => simp
  | succ n ih => exact (upper_step hf hB n).trans ih

theorem lower_iterate_le {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) (n : ℕ) : f^[n] 0 ≤ B :=
  ((hf.iterate n) (Nat.zero_le B)).trans (upper_iterate_le hf hB n)

private theorem fixed_at_later {f : ℕ → ℕ} {a n N : ℕ}
    (hx : f (f^[n] a) = f^[n] a) (hn : n ≤ N) :
    f (f^[N] a) = f^[N] a := by
  have he : f^[N] a = f^[n] a := by
    calc
      f^[N] a = f^[N - n] (f^[n] a) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
      _ = f^[n] a := Function.iterate_fixed hx _
  rw [he]
  exact hx

private theorem fixed_at_later_of_plateau {f : ℕ → ℕ} {a n N : ℕ}
    (he : f^[n + 1] a = f^[n] a) (hn : n ≤ N) :
    f (f^[N] a) = f^[N] a := by
  apply fixed_at_later (n := n) _ hn
  simpa only [Function.iterate_succ_apply'] using he

/-- A descending natural-number trajectory has at most `B` strict decreases. -/
theorem greatestFixed_fixed {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : f (greatestFixed f B) = greatestFixed f B := by
  change f (f^[B] B) = f^[B] B
  by_contra hnot
  have hstrict (n : ℕ) (hn : n ≤ B) : f^[n + 1] B < f^[n] B := by
    have hle := upper_step hf hB n
    have hne : f^[n + 1] B ≠ f^[n] B := fun he =>
      hnot (fixed_at_later_of_plateau he hn)
    omega
  have hdrop : ∀ n : ℕ, n ≤ B + 1 → f^[n] B + n ≤ B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hs := hstrict n (by omega)
      omega
  have hbad := hdrop (B + 1) le_rfl
  omega

/-- An ascending trajectory in `[0,B]` has at most `B` strict increases. -/
theorem leastFixed_fixed {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : f (leastFixed f B) = leastFixed f B := by
  change f (f^[B] 0) = f^[B] 0
  by_contra hnot
  have hstrict (n : ℕ) (hn : n ≤ B) : f^[n] 0 < f^[n + 1] 0 := by
    have hle := lower_step hf n
    have hne : f^[n + 1] 0 ≠ f^[n] 0 := fun he =>
      hnot (fixed_at_later_of_plateau he hn)
    omega
  have hrise : ∀ n : ℕ, n ≤ B + 1 → n ≤ f^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hs := hstrict n (by omega)
      omega
  have hbad := hrise (B + 1) le_rfl
  have hbound := lower_iterate_le hf hB (B + 1)
  omega

theorem greatestFixed_le {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : greatestFixed f B ≤ B := upper_iterate_le hf hB B

theorem leastFixed_le {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : leastFixed f B ≤ B := lower_iterate_le hf hB B

/-- Every fixed point below the search bound lies below the descending output. -/
theorem fixed_le_greatestFixed {f : ℕ → ℕ} (hf : Monotone f) {B x : ℕ}
    (hx : f x = x) (hxB : x ≤ B) : x ≤ greatestFixed f B := by
  calc
    x = f^[B] x := (Function.iterate_fixed hx B).symm
    _ ≤ f^[B] B := (hf.iterate B) hxB

/-- Every natural fixed point lies above the ascending output. -/
theorem leastFixed_le_fixed {f : ℕ → ℕ} (hf : Monotone f) {B x : ℕ}
    (hx : f x = x) : leastFixed f B ≤ x := by
  calc
    f^[B] 0 ≤ f^[B] x := (hf.iterate B) (Nat.zero_le x)
    _ = x := Function.iterate_fixed hx B

theorem greatestFixed_isGreatest {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : IsGreatest {x : ℕ | x ≤ B ∧ f x = x} (greatestFixed f B) := by
  exact ⟨⟨greatestFixed_le hf hB, greatestFixed_fixed hf hB⟩,
    fun _ hx => fixed_le_greatestFixed hf hx.2 hx.1⟩

theorem leastFixed_isLeast {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : IsLeast {x : ℕ | f x = x} (leastFixed f B) := by
  exact ⟨leastFixed_fixed hf hB, fun _ hx => leastFixed_le_fixed hf hx⟩

theorem leastFixed_le_greatestFixed {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ}
    (hB : f B ≤ B) : leastFixed f B ≤ greatestFixed f B :=
  leastFixed_le_fixed hf (greatestFixed_fixed hf hB)

/-- A strict factor-two gap excludes every pair of fixed points whose second
member is at least twice the first and remains within the search bound. -/
theorem no_fixed_pair_of_extrema_gap {f : ℕ → ℕ} (hf : Monotone f) {B x y : ℕ}
    (hgap : greatestFixed f B < 2 * leastFixed f B)
    (hx : f x = x) (hy : f y = y) (hyB : y ≤ B) (hdouble : 2 * x ≤ y) : False := by
  have hlo := leastFixed_le_fixed (B := B) hf hx
  have hhi := fixed_le_greatestFixed hf hy hyB
  omega

theorem no_fixed_doubling_of_extrema_gap {f : ℕ → ℕ} (hf : Monotone f) {B x : ℕ}
    (hgap : greatestFixed f B < 2 * leastFixed f B)
    (hx : f x = x) (hdouble : f (2 * x) = 2 * x) (hxB : 2 * x ≤ B) : False :=
  no_fixed_pair_of_extrema_gap hf hgap hx hdouble hxB le_rfl


end CollatzConjecture.RoundedSearchExtrema

namespace CollatzConjecture.RoundedSearch

open BinaryRounded

/-- The floor in the actual rounded step has a uniform affine upper bound.
No binary-clock restriction is required for this estimate. -/
theorem roundedStep_upper (b A : ℕ) :
    2 ^ b * roundedStep b A ≤ 3 * A + 2 ^ b := by
  calc
    _ = (3 * A / 2 ^ b) * 2 ^ b + 2 ^ b := by unfold roundedStep; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self (3 * A) (2 ^ b)) _

/-- A single common denominator bounds the composition on every natural
input, including zero and arbitrary natural division clocks. -/
theorem run_upper (bs : List ℕ) (A : ℕ) :
    2 ^ bs.sum * run bs A ≤ 3 ^ bs.length * A + correction bs := by
  induction bs generalizing A with
  | nil => simp [run, correction]
  | cons b bs ih =>
    have ht := ih (roundedStep b A)
    have hs := roundedStep_upper b A
    calc
      _ = 2 ^ b * (2 ^ bs.sum * run bs (roundedStep b A)) := by
        simp only [List.sum_cons, run, pow_add]
        ring
      _ ≤ 2 ^ b * (3 ^ bs.length * roundedStep b A + correction bs) :=
        Nat.mul_le_mul_left _ ht
      _ = 3 ^ bs.length * (2 ^ b * roundedStep b A) + 2 ^ b * correction bs := by ring
      _ ≤ 3 ^ bs.length * (3 * A + 2 ^ b) + 2 ^ b * correction bs :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
      _ = _ := by simp only [List.length_cons, correction, pow_succ]; ring

theorem roundedStep_mono (b : ℕ) : Monotone (roundedStep b) := by
  intro A B hAB
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 3 hAB)) 1

theorem run_mono (bs : List ℕ) : Monotone (run bs) := by
  induction bs with
  | nil => intro A B hAB; exact hAB
  | cons b bs ih =>
    intro A B hAB
    exact ih (roundedStep_mono b hAB)

theorem bound_pos (bs : List ℕ) : 0 < bound bs := by unfold bound; exact Nat.succ_pos _

/-- Every raw fixed point of a contracting rounded word lies strictly below
the computable bound. This does not assert that a raw point is a legal
binary normalized cycle profile. -/
theorem fixedPoint_lt_bound {bs : List ℕ} {A : ℕ}
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (hfix : run bs A = A) :
    A < bound bs := by
  have hd : 0 < 2 ^ bs.sum - 3 ^ bs.length := Nat.sub_pos_of_lt hcontract
  have hu := run_upper bs A
  rw [hfix] at hu
  have hsplit : (2 ^ bs.sum - 3 ^ bs.length) + 3 ^ bs.length = 2 ^ bs.sum :=
    Nat.sub_add_cancel hcontract.le
  have hproduct : A * (2 ^ bs.sum - 3 ^ bs.length) ≤ correction bs := by
    have he := congrArg (fun n : ℕ => n * A) hsplit
    nlinarith
  have hquot := (Nat.le_div_iff_mul_le hd).mpr hproduct
  unfold bound
  omega

/-- The chosen strict bound is already on the decreasing side of the full
rounded composition. It therefore gives a certified upper search endpoint. -/
theorem run_bound_lt {bs : List ℕ}
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) : run bs (bound bs) < bound bs := by
  have hd : 0 < 2 ^ bs.sum - 3 ^ bs.length := Nat.sub_pos_of_lt hcontract
  have hc : correction bs < bound bs * (2 ^ bs.sum - 3 ^ bs.length) := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    unfold bound
    omega
  have hu := run_upper bs (bound bs)
  have hstrict : 2 ^ bs.sum * run bs (bound bs) < 2 ^ bs.sum * bound bs := by
    calc
      _ ≤ 3 ^ bs.length * bound bs + correction bs := hu
      _ < 3 ^ bs.length * bound bs + bound bs * (2 ^ bs.sum - 3 ^ bs.length) :=
        Nat.add_lt_add_left hc _
      _ = ((2 ^ bs.sum - 3 ^ bs.length) + 3 ^ bs.length) * bound bs := by ring
      _ = _ := by rw [Nat.sub_add_cancel hcontract.le]
  exact (Nat.mul_lt_mul_left (by positivity : 0 < (2 : ℕ) ^ bs.sum)).mp hstrict

theorem run_pos {bs : List ℕ} {A : ℕ} (hA : 0 < A) : 0 < run bs A := by
  induction bs generalizing A with
  | nil => exact hA
  | cons b bs ih =>
    apply ih
    unfold roundedStep
    exact Nat.succ_pos _


end CollatzConjecture.RoundedSearch

namespace CollatzConjecture.RoundedSearch

open BinaryRounded

theorem state_cons_succ (b : ℕ) (bs : List ℕ) (A i : ℕ) :
    state (b :: bs) A (i + 1) = state bs (roundedStep b A) i := by
  simp [state, run]

theorem offset_cons_succ (b : ℕ) (bs : List ℕ) (A i : ℕ) :
    offset (b :: bs) A (i + 1) = offset bs (roundedStep b A) i := by
  simp only [offset, state_cons_succ, List.getD_cons_succ]

theorem offset_zero (b : ℕ) (bs : List ℕ) (A : ℕ) :
    offset (b :: bs) A 0 = edgeOffset b A (roundedStep b A) := by
  simp [offset, state, run]

/-- Doubling an edge is valid only when its doubled offset still fits the
clock. A clock-one edge must therefore have original offset one. -/
theorem roundedStep_double_of_offset {b A : ℕ} (hb : b = 1 ∨ b = 2)
    (hbinary : edgeOffset b A (roundedStep b A) = 1 ∨
      edgeOffset b A (roundedStep b A) = 2)
    (hsafe : b = 1 → edgeOffset b A (roundedStep b A) = 1) :
    roundedStep b (2 * A) = 2 * roundedStep b A := by
  let B := roundedStep b A
  have hbounds : 3 * A < 2 ^ b * B ∧ 2 ^ b * B ≤ 3 * A + 2 ^ b :=
    (roundedStep_iff_bounds hb).mp rfl
  have hclear : 2 ^ b * B = 3 * A + edgeOffset b A B := by
    unfold edgeOffset
    omega
  have hcap : 2 * edgeOffset b A B ≤ 2 ^ b := by
    rcases hb with hbone | hbtwo
    · have hh := hsafe hbone
      change edgeOffset b A B = 1 at hh
      rw [hh, hbone, pow_one]
    · change edgeOffset b A B = 1 ∨ edgeOffset b A B = 2 at hbinary
      have hp : (2 : ℕ) ^ b = 4 := by norm_num [hbtwo]
      rw [hp]
      rcases hbinary with hc | hc <;> omega
  have hdouble : 2 * B = roundedStep b (2 * A) := by
    apply (roundedStep_iff_bounds hb).mpr
    constructor <;> nlinarith
  exact hdouble.symm

/-- Tracewise scaling retains every actual rounded step. It needs neither a
closed trace nor binary offsets after scaling. -/
theorem run_double_of_offsets (bs : List ℕ) (A : ℕ)
    (hclock : clockLegal bs)
    (hbinary : ∀ i < bs.length, offset bs A i = 1 ∨ offset bs A i = 2)
    (hsafe : ∀ i < bs.length, bs.getD i 0 = 1 → offset bs A i = 1) :
    run bs (2 * A) = 2 * run bs A := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = 1 ∨ b = 2 := hclock b (by simp)
    have hheadBinary : edgeOffset b A (roundedStep b A) = 1 ∨
        edgeOffset b A (roundedStep b A) = 2 := by
      simpa only [offset_zero] using hbinary 0 (by simp)
    have hheadSafe : b = 1 → edgeOffset b A (roundedStep b A) = 1 := by
      intro hbone
      simpa only [offset_zero] using hsafe 0 (by simp) (by simpa only [List.getD_cons_zero] using hbone)
    have htailClock : clockLegal bs := fun c hc => hclock c (List.mem_cons_of_mem b hc)
    have htailBinary : ∀ i < bs.length,
        offset bs (roundedStep b A) i = 1 ∨ offset bs (roundedStep b A) i = 2 := by
      intro i hi
      simpa only [offset_cons_succ] using hbinary (i + 1) (by simp only [List.length_cons]; omega)
    have htailSafe : ∀ i < bs.length, bs.getD i 0 = 1 →
        offset bs (roundedStep b A) i = 1 := by
      intro i hi heq
      have hh := hsafe (i + 1) (by simp only [List.length_cons]; omega)
        (by simpa only [List.getD_cons_succ] using heq)
      simpa only [offset_cons_succ] using hh
    simp only [run]
    rw [roundedStep_double_of_offset hb hheadBinary hheadSafe]
    exact ih _ htailClock htailBinary htailSafe

theorem scalingSafe_iff {bs : List ℕ} {A : ℕ} :
    scalingSafe bs A = true ↔
      ∀ i < bs.length, bs.getD i 0 ≠ 1 ∨ offset bs A i = 1 := by
  simp only [scalingSafe, List.all_eq_true, decide_eq_true_eq, List.mem_range]

/-- A checked binary fixed point doubles to another raw rounded fixed point
when every clock-one edge has offset one. -/
theorem run_double_of_binaryCheck {bs : List ℕ} {A : ℕ}
    (hclock : clockLegal bs) (hcheck : binaryCheck bs A = true)
    (hsafe : scalingSafe bs A = true) : run bs (2 * A) = 2 * A := by
  have hclose : run bs A = A := by
    have hc := hcheck
    simp only [binaryCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  have hbinary : ∀ i < bs.length, offset bs A i = 1 ∨ offset bs A i = 2 := by
    have hc := hcheck
    simp only [binaryCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hc
    exact fun i hi => (hc.2 i hi).1
  have hscale := scalingSafe_iff.mp hsafe
  have hsafe' : ∀ i < bs.length, bs.getD i 0 = 1 → offset bs A i = 1 := by
    intro i hi heq
    exact (hscale i hi).resolve_left (by simpa only [not_not] using heq)
  simpa only [hclose] using run_double_of_offsets bs A hclock hbinary hsafe'


end CollatzConjecture.RoundedSearch

namespace CollatzConjecture.RoundedSearch

open BinaryRounded

/-- The common-denominator correction with every normalized offset set to one. -/
def onesCorrection : List ℕ → ℕ
  | [] => 0
  | b :: bs => 3 ^ bs.length + 2 ^ b * onesCorrection bs

/-- The raw rounding cap and the all-one correction have an exact algebraic
relation. The formula applies to arbitrary natural clocks. -/
theorem correction_relation (bs : List ℕ) :
    correction bs + 3 ^ bs.length = 3 * onesCorrection bs + 2 ^ bs.sum := by
  induction bs with
  | nil => simp [correction, onesCorrection]
  | cons b bs ih =>
    have he := congrArg (fun n : ℕ => 2 ^ b * n) ih
    simp only [correction, onesCorrection, List.length_cons, List.sum_cons, pow_succ, pow_add]
    nlinarith only [he]

theorem roundedStep_clear_offset (b A : ℕ) :
    2 ^ b * roundedStep b A = 3 * A + edgeOffset b A (roundedStep b A) := by
  have hd : 0 < (2 : ℕ) ^ b := by positivity
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (3 * A / 2 ^ b))
  have hgt : 3 * A < 2 ^ b * roundedStep b A := by
    simpa only [roundedStep, mul_comm] using hh
  unfold edgeOffset
  omega

/-- Binary offsets give two-sided affine bounds along the entire actual
rounded trace. No state-scaling, cyclicity or legal-exponent hypothesis is
used here. -/
theorem run_binary_bounds (bs : List ℕ) (A : ℕ)
    (hbinary : ∀ i < bs.length, offset bs A i = 1 ∨ offset bs A i = 2) :
    3 ^ bs.length * A + onesCorrection bs ≤ 2 ^ bs.sum * run bs A ∧
      2 ^ bs.sum * run bs A ≤ 3 ^ bs.length * A + 2 * onesCorrection bs := by
  induction bs generalizing A with
  | nil => simp [run, onesCorrection]
  | cons b bs ih =>
    have hhead : edgeOffset b A (roundedStep b A) = 1 ∨
        edgeOffset b A (roundedStep b A) = 2 := by
      simpa only [offset_zero] using hbinary 0 (by simp)
    have htail : ∀ i < bs.length,
        offset bs (roundedStep b A) i = 1 ∨ offset bs (roundedStep b A) i = 2 := by
      intro i hi
      simpa only [offset_cons_succ] using hbinary (i + 1) (by simp only [List.length_cons]; omega)
    obtain ⟨hl, hu⟩ := ih (roundedStep b A) htail
    have he := roundedStep_clear_offset b A
    have hstep : 3 * A + 1 ≤ 2 ^ b * roundedStep b A ∧
        2 ^ b * roundedStep b A ≤ 3 * A + 2 := by omega
    constructor
    · calc
        _ = 3 ^ bs.length * (3 * A + 1) + 2 ^ b * onesCorrection bs := by
          simp only [List.length_cons, onesCorrection, pow_succ]
          ring
        _ ≤ 3 ^ bs.length * (2 ^ b * roundedStep b A) + 2 ^ b * onesCorrection bs :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep.1) _
        _ = 2 ^ b * (3 ^ bs.length * roundedStep b A + onesCorrection bs) := by ring
        _ ≤ 2 ^ b * (2 ^ bs.sum * run bs (roundedStep b A)) := Nat.mul_le_mul_left _ hl
        _ = _ := by simp only [List.sum_cons, run, pow_add]; ring
    · calc
        _ = 2 ^ b * (2 ^ bs.sum * run bs (roundedStep b A)) := by
          simp only [List.sum_cons, run, pow_add]
          ring
        _ ≤ 2 ^ b * (3 ^ bs.length * roundedStep b A + 2 * onesCorrection bs) :=
          Nat.mul_le_mul_left _ hu
        _ = 3 ^ bs.length * (2 ^ b * roundedStep b A) + 2 * (2 ^ b * onesCorrection bs) := by ring
        _ ≤ 3 ^ bs.length * (3 * A + 2) + 2 * (2 ^ b * onesCorrection bs) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep.2) _
        _ = _ := by simp only [List.length_cons, onesCorrection, pow_succ]; ring

/-- Every raw closed trace with binary offsets lies in this sharper
integer product interval, independently of the scaling/legal tests. -/
theorem fixedPoint_binary_product_bounds {bs : List ℕ} {A : ℕ}
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (hfix : run bs A = A)
    (hbinary : ∀ i < bs.length, offset bs A i = 1 ∨ offset bs A i = 2) :
    onesCorrection bs ≤ (2 ^ bs.sum - 3 ^ bs.length) * A ∧
      (2 ^ bs.sum - 3 ^ bs.length) * A ≤ 2 * onesCorrection bs := by
  obtain ⟨hl, hu⟩ := run_binary_bounds bs A hbinary
  rw [hfix] at hl hu
  have hsplit := congrArg (fun n : ℕ => n * A) (Nat.sub_add_cancel hcontract.le)
  constructor <;> nlinarith

theorem fixedPoint_le_binary_bound {bs : List ℕ} {A : ℕ}
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (hfix : run bs A = A)
    (hbinary : ∀ i < bs.length, offset bs A i = 1 ∨ offset bs A i = 2) :
    A ≤ 2 * onesCorrection bs / (2 ^ bs.sum - 3 ^ bs.length) := by
  have hd : 0 < 2 ^ bs.sum - 3 ^ bs.length := Nat.sub_pos_of_lt hcontract
  apply (Nat.le_div_iff_mul_le hd).mpr
  simpa only [mul_comm] using (fixedPoint_binary_product_bounds hcontract hfix hbinary).2


end CollatzConjecture.RoundedSearch

namespace CollatzConjecture.RoundedSearch

theorem check_positive {bs : List ℕ} {A : ℕ} (h : binaryCheck bs A = true) : 0 < A := by
  simp only [binaryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem check_fixed {bs : List ℕ} {A : ℕ} (h : binaryCheck bs A = true) : run bs A = A := by
  simp only [binaryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- The entire interval omitted by a forward jump contains no fixed point. -/
theorem skip_interval (bs : List ℕ) {A x : ℕ}
    (hAx : A ≤ x) (hx : x < run bs A) : run bs x ≠ x := by
  intro hf
  have h := run_mono bs hAx
  omega

theorem scan_mem_iff (bs : List ℕ) (stop fuel A x : ℕ)
    (hbudget : stop ≤ A + fuel) :
    x ∈ scan bs stop fuel A ↔ A ≤ x ∧ x < stop ∧ binaryCheck bs x = true := by
  induction fuel generalizing A with
  | zero =>
    simp only [scan, List.not_mem_nil, false_iff]
    intro h
    omega
  | succ fuel ih =>
    by_cases hA : A < stop
    · let next := max (A + 1) (run bs A)
      have hnext : A + 1 ≤ next := le_max_left _ _
      have hbudget' : stop ≤ next + fuel := by omega
      have htail := ih next hbudget'
      have hskip : ∀ x, A < x → binaryCheck bs x = true → next ≤ x := by
        intro x hAx hx
        have hmon := run_mono bs (Nat.le_of_lt hAx)
        rw [check_fixed hx] at hmon
        dsimp [next]
        exact max_le (by omega) hmon
      by_cases hc : binaryCheck bs A = true
      · simp only [scan, ite_eq_left hA, hc, ite_true]
        change x ∈ A :: scan bs stop fuel next ↔ _
        rw [List.mem_cons, htail]
        constructor
        · rintro (rfl | ⟨h, hx, hc⟩)
          · exact ⟨le_rfl, hA, hc⟩
          · exact ⟨by omega, hx, hc⟩
        · rintro ⟨hAx, hx, hcx⟩
          by_cases hxeq : x = A
          · exact Or.inl hxeq
          · exact Or.inr ⟨hskip x (by omega) hcx, hx, hcx⟩
      · simp only [scan, ite_eq_left hA, hc]
        change x ∈ scan bs stop fuel next ↔ _
        rw [htail]
        constructor
        · rintro ⟨h, hx, hc⟩
          exact ⟨by omega, hx, hc⟩
        · rintro ⟨hAx, hx, hcx⟩
          have hne : x ≠ A := by rintro rfl; exact hc hcx
          exact ⟨hskip x (by omega) hcx, hx, hcx⟩
    · simp only [scan, ite_eq_right hA, List.not_mem_nil, false_iff]
      intro h
      omega

theorem mem_candidates_iff (bs : List ℕ) (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (A : ℕ) :
    A ∈ candidates bs ↔ binaryCheck bs A = true := by
  simp only [candidates, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨fixedPoint_lt_bound hcontract (check_fixed h), h⟩

theorem mem_prunedCandidates_iff (bs : List ℕ)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (A : ℕ) :
    A ∈ prunedCandidates bs ↔ binaryCheck bs A = true := by
  simp only [prunedCandidates, List.mem_toFinset]
  rw [scan_mem_iff bs (bound bs) (bound bs) 0 A (by omega)]
  constructor
  · exact fun h => h.2.2
  · intro h
    exact ⟨Nat.zero_le _, fixedPoint_lt_bound hcontract (check_fixed h), h⟩

theorem candidates_eq_pruned (bs : List ℕ) (hcontract : 3 ^ bs.length < 2 ^ bs.sum) :
    candidates bs = prunedCandidates bs := by
  ext A
  rw [mem_candidates_iff bs hcontract, mem_prunedCandidates_iff bs hcontract]

theorem extrema_verified (bs : List ℕ) (hcontract : 3 ^ bs.length < 2 ^ bs.sum) :
    run bs (greatestFixed bs) = greatestFixed bs ∧
      run bs (leastFixed bs) = leastFixed bs ∧
      ∀ A, run bs A = A → leastFixed bs ≤ A ∧ A ≤ greatestFixed bs := by
  have hm := run_mono bs
  have hB := (run_bound_lt hcontract).le
  refine ⟨RoundedSearchExtrema.greatestFixed_fixed hm hB,
    RoundedSearchExtrema.leastFixed_fixed hm hB, ?_⟩
  intro A hf
  exact ⟨RoundedSearchExtrema.leastFixed_le_fixed hm hf,
    RoundedSearchExtrema.fixed_le_greatestFixed hm hf (fixedPoint_lt_bound hcontract hf).le⟩

end CollatzConjecture.RoundedSearch

namespace CollatzConjecture.RoundedSearch

open BinaryRounded Function

theorem profile_run_append (bs cs : List ℕ) (A : ℕ) :
    run (bs ++ cs) A = run cs (run bs A) := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem profile_state_succ {bs : List ℕ} (A i : ℕ) (hi : i < bs.length) :
    state bs A (i + 1) = roundedStep (bs.getD i 0) (state bs A i) := by
  simp only [state, List.take_succ_eq_append_getElem hi, profile_run_append,
    List.getD_eq_getElem bs 0 hi, run]

theorem profile_run_pos (bs : List ℕ) {A : ℕ} (hA : 0 < A) : 0 < run bs A := by
  induction bs generalizing A with
  | nil => exact hA
  | cons b bs ih => exact ih (Nat.zero_lt_succ _)

theorem profile_state_pos (bs : List ℕ) {A : ℕ} (hA : 0 < A) (i : ℕ) :
    0 < state bs A i := profile_run_pos (bs.take i) hA

def phaseNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def phaseClock (bs : List ℕ) (i : Fin bs.length) : ℕ := bs.getD i.val 0

def phaseLabel (bs : List ℕ) (A : ℕ) (i : Fin bs.length) : ℕ := height bs A i.val

def phaseValue (bs : List ℕ) (A : ℕ) (i : Fin bs.length) : ℕ := state bs A i.val

theorem phaseNext_iterate_val {n : ℕ} (i : Fin n) (k : ℕ) :
    ((phaseNext)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', show (phaseNext ((phaseNext)^[k] i)).val =
      (((phaseNext)^[k] i).val + 1) % n from rfl, ih, Nat.mod_add_mod]
    congr 1

theorem phaseNext_loop {n : ℕ} (i : Fin n) : (phaseNext)^[n] i = i := by
  apply Fin.ext
  rw [phaseNext_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem phaseClock_binary {bs : List ℕ} (hb : clockLegal bs) (i : Fin bs.length) :
    phaseClock bs i = 1 ∨ phaseClock bs i = 2 := by
  apply hb
  simp only [phaseClock, List.getD_eq_getElem bs 0 i.isLt]
  exact List.getElem_mem i.isLt

theorem binaryCheck_iff (bs : List ℕ) (A : ℕ) :
    binaryCheck bs A = true ↔
      0 < A ∧ run bs A = A ∧ ∀ i, i < bs.length →
        (offset bs A i = 1 ∨ offset bs A i = 2) ∧
          height bs A i < bs.getD i 0 + height bs A ((i + 1) % bs.length) := by
  simp [binaryCheck, List.all_eq_true, and_assoc]

theorem profile_state_next {bs : List ℕ} {A : ℕ} (hloop : run bs A = A)
    (i : Fin bs.length) :
    phaseValue bs A (phaseNext i) = state bs A (i.val + 1) := by
  by_cases hi : i.val + 1 < bs.length
  · simp [phaseValue, phaseNext, Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = bs.length := by omega
    simp [phaseValue, phaseNext, he, state, hloop, run]

theorem phaseLabel_binary {bs : List ℕ} {A : ℕ} (hc : binaryCheck bs A = true)
    (i : Fin bs.length) : phaseLabel bs A i = 0 ∨ phaseLabel bs A i = 1 := by
  have hh := ((binaryCheck_iff bs A).mp hc).2.2 i.val i.isLt
  rcases hh.1 with h | h
  · left; simp [phaseLabel, height, h]
  · right; simp [phaseLabel, height, h]

theorem phaseLabel_legal {bs : List ℕ} {A : ℕ} (hc : binaryCheck bs A = true)
    (i : Fin bs.length) :
    phaseLabel bs A i < phaseClock bs i + phaseLabel bs A (phaseNext i) :=
  (((binaryCheck_iff bs A).mp hc).2.2 i.val i.isLt).2

/-- The executable check supplies the exact published rounded profile.
Its binary labels are computed from offsets, rather than chosen. -/
theorem profile_of_binaryCheck {bs : List ℕ} {A : ℕ} (hb : clockLegal bs)
    (hc : binaryCheck bs A = true) :
    RoundedProfile phaseNext (phaseClock bs) (phaseLabel bs A) (phaseValue bs A) := by
  have hloop := ((binaryCheck_iff bs A).mp hc).2.1
  intro i
  have hoff : offset bs A i.val = 2 ^ phaseLabel bs A i := by
    rcases (((binaryCheck_iff bs A).mp hc).2.2 i.val i.isLt).1 with h | h <;>
      simp [phaseLabel, height, h]
  have hedge : 2 ^ phaseClock bs i * phaseValue bs A (phaseNext i) =
      3 * phaseValue bs A i + 2 ^ phaseLabel bs A i := by
    apply (normalized_iff_offset (phaseLabel_binary hc i)).mpr
    rw [profile_state_next hloop]
    exact hoff
  exact ⟨roundedStep_of_normalized (phaseClock_binary hb i) (phaseLabel_binary hc i) hedge,
    (normalized_iff_offset (phaseLabel_binary hc i)).mp hedge⟩

theorem integerProfile_of_binaryCheck {bs : List ℕ} {A : ℕ} (hb : clockLegal bs)
    (hc : binaryCheck bs A = true) :
    IntegerProfile phaseNext (phaseClock bs) (phaseLabel bs A) (phaseValue bs A) := by
  have hA := ((binaryCheck_iff bs A).mp hc).1
  exact (rounded_profile_iff_integer_profile _ _ _ _ (phaseClock_binary hb)
    (phaseLabel_binary hc) (phaseLabel_legal hc) (fun i => profile_state_pos bs hA i.val)).mp
    (profile_of_binaryCheck hb hc)

/-- A cyclic profile on the actual prefix states closes the full rounded run. -/
theorem profile_run_closed {bs : List ℕ} {A : ℕ} (hlen : 0 < bs.length)
    {h : Fin bs.length → ℕ}
    (hr : RoundedProfile phaseNext (phaseClock bs) h (phaseValue bs A)) : run bs A = A := by
  let last : Fin bs.length := ⟨bs.length - 1, by omega⟩
  have he : last.val + 1 = bs.length := by dsimp [last]; omega
  have hn : (phaseNext last).val = 0 := by simp [phaseNext, he]
  have hs := profile_state_succ A last.val last.isLt
  have hh := (hr last).1
  change state bs A (phaseNext last).val =
    roundedStep (bs.getD last.val 0) (state bs A last.val) at hh
  rw [hn, show state bs A 0 = A by simp [state, run]] at hh
  simpa only [he, state, List.take_length] using hs.trans hh.symm

/-- Completeness includes every binary choice of normalization labels and
every positive derived exponent on the same actual clock schedule. -/
theorem binaryCheck_iff_exists_integerProfile {bs : List ℕ} {A : ℕ}
    (hb : clockLegal bs) (hlen : 0 < bs.length) :
    binaryCheck bs A = true ↔
      ∃ h : Fin bs.length → ℕ,
        (∀ i, h i = 0 ∨ h i = 1) ∧
        (∀ i, h i < phaseClock bs i + h (phaseNext i)) ∧
        IntegerProfile phaseNext (phaseClock bs) h (phaseValue bs A) := by
  constructor
  · intro hc
    exact ⟨phaseLabel bs A, phaseLabel_binary hc, phaseLabel_legal hc,
      integerProfile_of_binaryCheck hb hc⟩
  · rintro ⟨h, hh, hlegal, hi⟩
    have hval : ∀ i, 0 < phaseValue bs A i := by
      obtain ⟨x, hxpos, _, hscale, _⟩ := hi
      intro i
      rw [hscale i]
      exact Nat.mul_pos (by positivity) (hxpos i)
    have hr := (rounded_profile_iff_integer_profile _ _ _ _ (phaseClock_binary hb)
      hh hlegal hval).mpr hi
    have hloop := profile_run_closed hlen hr
    have hoff : ∀ i : Fin bs.length, offset bs A i.val = 2 ^ h i := by
      intro i
      have hs := (hr i).2
      change edgeOffset (phaseClock bs i) (phaseValue bs A i)
        (phaseValue bs A (phaseNext i)) = 2 ^ h i at hs
      rw [profile_state_next hloop] at hs
      exact hs
    have hlabel : ∀ i : Fin bs.length, phaseLabel bs A i = h i := by
      intro i
      rcases hh i with he | he <;> simp [phaseLabel, height, hoff i, he]
    apply (binaryCheck_iff bs A).mpr
    refine ⟨?_, hloop, ?_⟩
    · simpa [phaseValue, state, run] using hval ⟨0, hlen⟩
    · intro i hi
      let j : Fin bs.length := ⟨i, hi⟩
      constructor
      · rcases hh j with he | he
        · left; simpa only [he, pow_zero] using hoff j
        · right; simpa only [he, pow_one] using hoff j
      · have hl := hlegal j
        rw [← hlabel j, ← hlabel (phaseNext j)] at hl
        exact hl

/-- Every rounded profile on this clock schedule is the generated prefix
trace of its initial state; arbitrary supplied state arrays are covered. -/
theorem profile_values_eq_prefix {bs : List ℕ} (hlen : 0 < bs.length)
    {V : Fin bs.length → ℕ}
    (hr : ∀ i, V (phaseNext i) = roundedStep (phaseClock bs i) (V i)) :
    ∀ i, V i = phaseValue bs (V ⟨0, hlen⟩) i := by
  have hprefix : ∀ k (hk : k < bs.length),
      V ⟨k, hk⟩ = state bs (V ⟨0, hlen⟩) k := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk0 : k < bs.length := by omega
      let j : Fin bs.length := ⟨k, hk0⟩
      have hn : phaseNext j = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      have hs := hr j
      rw [hn] at hs
      calc
        V ⟨k + 1, hk⟩ = roundedStep (bs.getD k 0) (V j) := hs
        _ = roundedStep (bs.getD k 0) (state bs (V ⟨0, hlen⟩) k) := by
          rw [show V j = state bs (V ⟨0, hlen⟩) k from ih hk0]
        _ = state bs (V ⟨0, hlen⟩) (k + 1) :=
          (profile_state_succ _ _ hk0).symm
  intro i
  exact hprefix i.val i.isLt

/-- All actual integral binary profiles on arbitrary state arrays are
accepted at their initial normalized state. -/
theorem binaryCheck_of_integerProfile {bs : List ℕ} (hb : clockLegal bs)
    (hlen : 0 < bs.length) (h V : Fin bs.length → ℕ)
    (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < phaseClock bs i + h (phaseNext i))
    (hi : IntegerProfile phaseNext (phaseClock bs) h V) :
    binaryCheck bs (V ⟨0, hlen⟩) = true := by
  have hval : ∀ i, 0 < V i := by
    obtain ⟨x, hxpos, _, hscale, _⟩ := hi
    intro i
    rw [hscale i]
    exact Nat.mul_pos (by positivity) (hxpos i)
  have hr := (rounded_profile_iff_integer_profile _ _ _ _ (phaseClock_binary hb)
    hh hlegal hval).mpr hi
  have hV : V = phaseValue bs (V ⟨0, hlen⟩) :=
    funext (profile_values_eq_prefix hlen (fun i => (hr i).1))
  apply (binaryCheck_iff_exists_integerProfile hb hlen).mpr
  exact ⟨h, hh, hlegal, by simpa only [← hV] using hi⟩

/-- Rejection is an exclusion of all actual integral binary profiles,
including all legal choices of the normalization labels. -/
theorem no_integerProfile_of_rejected {bs : List ℕ} {A : ℕ}
    (hb : clockLegal bs) (hlen : 0 < bs.length) (hc : binaryCheck bs A = false) :
    ¬ ∃ h : Fin bs.length → ℕ,
      (∀ i, h i = 0 ∨ h i = 1) ∧
      (∀ i, h i < phaseClock bs i + h (phaseNext i)) ∧
      IntegerProfile phaseNext (phaseClock bs) h (phaseValue bs A) := by
  intro hi
  have ht := (binaryCheck_iff_exists_integerProfile hb hlen).mpr hi
  rw [hc] at ht
  contradiction

/-- A successful generated trace realizes an actual positive odd ordinary
Collatz periodic point.  The original normalized state is that point or its
double, and the word and complete ordinary clock are retained. -/
theorem ordinary_cycle_of_binaryCheck {bs : List ℕ} {A : ℕ}
    (hb : clockLegal bs) (hlen : 0 < bs.length) (hc : binaryCheck bs A = true) :
    ∃ x : ℕ, ∃ w : List ℕ,
      0 < x ∧ x % 2 = 1 ∧ (A = x ∨ A = 2 * x) ∧
      w.length = bs.length ∧ (∀ a ∈ w, 0 < a) ∧
      AffineWord w x x ∧ 0 < w.length + w.sum ∧
      collatzStep^[w.length + w.sum] x = x := by
  let zero : Fin bs.length := ⟨0, hlen⟩
  have hA := ((binaryCheck_iff bs A).mp hc).1
  obtain ⟨x, hxpos, hxodd, hscale, w, hwlen, hwpos, hw, hclock, hperiod⟩ :=
    ordinary_cycle_of_rounded_profile phaseNext (phaseClock bs) (phaseLabel bs A)
      (phaseValue bs A) (phaseClock_binary hb) (phaseLabel_binary hc) (phaseLabel_legal hc)
      (fun i => profile_state_pos bs hA i.val) (profile_of_binaryCheck hb hc)
      bs.length hlen zero (phaseNext_loop zero)
  refine ⟨x zero, w, hxpos zero, hxodd zero, ?_, hwlen, hwpos, hw, hclock, hperiod⟩
  have hs : A = 2 ^ phaseLabel bs A zero * x zero := by
    simpa [zero, phaseValue, state, run] using hscale zero
  rcases phaseLabel_binary hc zero with hh | hh
  · left; simpa [hh] using hs
  · right; simpa [hh] using hs

/-- A checked state above two therefore supplies a genuine odd periodic
point above one, rather than a presentation of the known trivial cycle. -/
theorem nontrivial_cycle_of_binaryCheck {bs : List ℕ} {A : ℕ}
    (hb : clockLegal bs) (hlen : 0 < bs.length) (hc : binaryCheck bs A = true)
    (hA : 2 < A) :
    ∃ x : ℕ, ∃ w : List ℕ,
      1 < x ∧ x % 2 = 1 ∧ w.length = bs.length ∧ (∀ a ∈ w, 0 < a) ∧
      AffineWord w x x ∧ 0 < w.length + w.sum ∧
      collatzStep^[w.length + w.sum] x = x := by
  obtain ⟨x, w, hxpos, hxodd, hscale, hwlen, hwpos, hw, hclock, hperiod⟩ :=
    ordinary_cycle_of_binaryCheck hb hlen hc
  refine ⟨x, w, ?_, hxodd, hwlen, hwpos, hw, hclock, hperiod⟩
  rcases hscale with he | he <;> omega

end CollatzConjecture.RoundedSearch

/-!
# A quantitative search bound for the lower mechanical clock

This file concerns the explicit floor-difference schedule only. It imposes
no balance assumption on arbitrary Collatz words or cycle profiles.
-/

namespace CollatzConjecture.RoundedSearchMechanical

open RoundedSearch Finset
open scoped BigOperators

/-- The lower mechanical schedule of shape `(k,s)`. -/
def clocks (k s : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin k => ((i.val + 1) * s) / k - (i.val * s) / k)

@[simp] theorem clocks_length (k s : ℕ) : (clocks k s).length = k := by
  simp [clocks]

theorem clocks_getElem {k s i : ℕ} (hi : i < (clocks k s).length) :
    (clocks k s)[i] = ((i + 1) * s) / k - (i * s) / k := by
  simp [clocks]

/-- All prefixes telescope exactly to their defining floor. -/
theorem clocks_prefix_sum {k s : ℕ} (_hk : 0 < k) (i : ℕ) (hi : i ≤ k) :
    ((clocks k s).take i).sum = (i * s) / k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hil : i < (clocks k s).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hil, List.sum_append, List.sum_singleton,
      ih (by omega), clocks_getElem hil]
    have hm : i * s / k ≤ (i + 1) * s / k :=
      Nat.div_le_div_right (Nat.mul_le_mul_right s (Nat.le_succ i))
    omega

@[simp] theorem clocks_sum {k s : ℕ} (hk : 0 < k) : (clocks k s).sum = s := by
  have h := clocks_prefix_sum (s := s) hk k le_rfl
  have htake : (clocks k s).take k = clocks k s :=
    List.take_of_length_le (by simp)
  rw [htake] at h
  exact h.trans (Nat.mul_div_cancel_left s hk)

/-- The lower mechanical schedule really consists only of clocks one and two. -/
theorem clocks_legal {k s : ℕ} (hk : 0 < k) (hks : k < s) (hsk : s < 2 * k) :
    clockLegal (clocks k s) := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [clocks_getElem hi]
  have hlo0 : i * s + k ≤ (i + 1) * s := by nlinarith
  have hhi0 : (i + 1) * s ≤ i * s + k * 2 := by nlinarith
  have hlo := Nat.div_le_div_right (c := k) hlo0
  have hhi := Nat.div_le_div_right (c := k) hhi0
  rw [Nat.add_div_right _ hk] at hlo
  rw [Nat.add_mul_div_left _ 2 hk] at hhi
  omega

/-- Each mechanical prefix has normalized integer weight at most `2^s`.
Raising to the positive integer power `k` avoids logarithmic estimates. -/
theorem prefix_weight_le {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) (i : ℕ) (hi : i ≤ k) :
    3 ^ (k - i) * 2 ^ (i * s / k) ≤ (2 : ℕ) ^ s := by
  have hq : ((3 : ℕ) ^ k) ^ (k - i) ≤ ((2 : ℕ) ^ s) ^ (k - i) :=
    Nat.pow_le_pow_left hcontract.le _
  have hfloor : k * (i * s / k) ≤ i * s := by
    simpa only [Nat.mul_comm k] using Nat.div_mul_le_self (i * s) k
  have hp : (2 : ℕ) ^ (k * (i * s / k)) ≤ 2 ^ (i * s) :=
    Nat.pow_le_pow_right (by decide) hfloor
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  calc
    (3 ^ (k - i) * 2 ^ (i * s / k)) ^ k =
        ((3 : ℕ) ^ k) ^ (k - i) * 2 ^ (k * (i * s / k)) := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm (k - i) k, Nat.mul_comm (i * s / k) k]
    _ ≤ ((2 : ℕ) ^ s) ^ (k - i) * 2 ^ (i * s) := Nat.mul_le_mul hq hp
    _ = ((2 : ℕ) ^ s) ^ k := by
      simp only [← pow_mul]
      rw [← pow_add]
      congr 1
      nlinarith [Nat.sub_add_cancel hi]

private theorem correction_append_singleton (bs : List ℕ) (b : ℕ) :
    correction (bs ++ [b]) = 3 * correction bs + 2 ^ (bs.sum + b) := by
  induction bs with
  | nil => simp [correction]
  | cons a bs ih =>
    change 3 ^ (bs ++ [b]).length * 2 ^ a + 2 ^ a * correction (bs ++ [b]) =
      3 * (3 ^ bs.length * 2 ^ a + 2 ^ a * correction bs) +
        2 ^ ((a + bs.sum) + b)
    rw [ih, List.length_append, List.length_singleton, pow_succ, pow_add, pow_add]
    ring

/-- A factor-`k` cap on the actual affine correction, rather than the
exponential product-of-clocks bound for a general schedule. -/
theorem correction_le {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    correction (clocks k s) ≤ k * (2 : ℕ) ^ s := by
  have main : ∀ i : ℕ, i ≤ k →
      3 ^ (k - i) * correction ((clocks k s).take i) ≤ i * (2 : ℕ) ^ s := by
    intro i
    induction i with
    | zero => simp [correction]
    | succ i ih =>
      intro hi
      have hil : i < (clocks k s).length := by simp; omega
      have hp := ih (by omega)
      have ht := prefix_weight_le hk hcontract (i + 1) hi
      have he : k - i = k - (i + 1) + 1 := by omega
      have hcor : correction ((clocks k s).take (i + 1)) =
          3 * correction ((clocks k s).take i) + 2 ^ ((i + 1) * s / k) := by
        rw [List.take_succ_eq_append_getElem hil, correction_append_singleton]
        have hsum := clocks_prefix_sum (s := s) hk (i + 1) hi
        rw [List.take_succ_eq_append_getElem hil, List.sum_append,
          List.sum_singleton] at hsum
        rw [hsum]
      rw [he, pow_succ] at hp
      rw [hcor]
      nlinarith only [hp, ht]
  have h := main k le_rfl
  have htake : (clocks k s).take k = clocks k s :=
    List.take_of_length_le (by simp)
  simpa only [Nat.sub_self, pow_zero, one_mul, htake] using h

/-- A direct natural-number bound on the certified search interval. -/
theorem bound_le {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    bound (clocks k s) ≤ k * 2 ^ s / (2 ^ s - 3 ^ k) + 1 := by
  unfold bound
  rw [clocks_sum hk, clocks_length]
  exact Nat.add_le_add_right (Nat.div_le_div_right (correction_le hk hcontract)) 1

/-- The same cap stated without an integer quotient. -/
theorem bound_le_real {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    (bound (clocks k s) : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ s / ((2 : ℝ) ^ s - (3 : ℝ) ^ k) + 1 := by
  have hnat : ((bound (clocks k s) : ℕ) : ℝ) ≤
      ((k * 2 ^ s / (2 ^ s - 3 ^ k) : ℕ) : ℝ) + 1 := by
    exact_mod_cast bound_le hk hcontract
  have hdiv : ((k * 2 ^ s / (2 ^ s - 3 ^ k) : ℕ) : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ s / ((2 : ℝ) ^ s - (3 : ℝ) ^ k) := by
    have h := (Nat.cast_div_le (m := k * 2 ^ s) (n := 2 ^ s - 3 ^ k) :
      ((k * 2 ^ s / (2 ^ s - 3 ^ k) : ℕ) : ℝ) ≤
        ((k * 2 ^ s : ℕ) : ℝ) / ((2 ^ s - 3 ^ k : ℕ) : ℝ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub hcontract.le] using h
  exact hnat.trans (add_le_add hdiv le_rfl)

theorem candidates_card_le {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    (candidates (clocks k s)).card ≤ k * 2 ^ s / (2 ^ s - 3 ^ k) + 1 := by
  have hc : (candidates (clocks k s)).card ≤ bound (clocks k s) := by
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  exact hc.trans (bound_le hk hcontract)

theorem candidates_card_le_real {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    ((candidates (clocks k s)).card : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ s / ((2 : ℝ) ^ s - (3 : ℝ) ^ k) + 1 := by
  have hc : ((candidates (clocks k s)).card : ℝ) ≤ (bound (clocks k s) : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_range (bound (clocks k s))))
  exact hc.trans (bound_le_real hk hcontract)


end CollatzConjecture.RoundedSearchMechanical

namespace CollatzConjecture.RoundedSearch

theorem pruned_card_le_bound (bs : List ℕ) (hcontract : 3 ^ bs.length < 2 ^ bs.sum) :
    (prunedCandidates bs).card ≤ bound bs := by
  rw [← candidates_eq_pruned bs hcontract]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem binary_candidate_product_bounds (bs : List ℕ)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) {A : ℕ}
    (hA : A ∈ prunedCandidates bs) :
    onesCorrection bs ≤ (2 ^ bs.sum - 3 ^ bs.length) * A ∧
      (2 ^ bs.sum - 3 ^ bs.length) * A ≤ 2 * onesCorrection bs := by
  have hc := (mem_prunedCandidates_iff bs hcontract A).mp hA
  exact fixedPoint_binary_product_bounds hcontract (check_fixed hc)
    (fun i hi => (((binaryCheck_iff bs A).mp hc).2.2 i hi).1)

theorem binary_candidate_le (bs : List ℕ)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) {A : ℕ}
    (hA : A ∈ prunedCandidates bs) :
    A ≤ 2 * onesCorrection bs / (2 ^ bs.sum - 3 ^ bs.length) := by
  have hc := (mem_prunedCandidates_iff bs hcontract A).mp hA
  exact fixedPoint_le_binary_bound hcontract (check_fixed hc)
    (fun i hi => (((binaryCheck_iff bs A).mp hc).2.2 i hi).1)

theorem binary_candidate_count (bs : List ℕ)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) :
    (prunedCandidates bs).card ≤ 2 * onesCorrection bs / (2 ^ bs.sum - 3 ^ bs.length) + 1 := by
  calc
    _ ≤ (Finset.range (2 * onesCorrection bs / (2 ^ bs.sum - 3 ^ bs.length) + 1)).card := by
      apply Finset.card_le_card
      intro A hA
      exact Finset.mem_range.mpr (by have := binary_candidate_le bs hcontract hA; omega)
    _ = _ := Finset.card_range _

theorem profiles_covered {bs : List ℕ} (hb : clockLegal bs)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (hlen : 0 < bs.length)
    (h V : Fin bs.length → ℕ) (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < phaseClock bs i + h (phaseNext i))
    (hi : BinaryRounded.IntegerProfile phaseNext (phaseClock bs) h V) :
    V ⟨0, hlen⟩ ∈ prunedCandidates bs := by
  exact (mem_prunedCandidates_iff bs hcontract _).mpr
    (binaryCheck_of_integerProfile hb hlen h V hh hlegal hi)

/-- An empty certificate excludes every binary height choice and arbitrary
positive state array with the supplied clock schedule. -/
theorem no_profile_of_empty {bs : List ℕ} (hb : clockLegal bs)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) (hlen : 0 < bs.length)
    (hempty : prunedCandidates bs = ∅) (h V : Fin bs.length → ℕ)
    (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < phaseClock bs i + h (phaseNext i)) :
    ¬ BinaryRounded.IntegerProfile phaseNext (phaseClock bs) h V := by
  intro hi
  have hm := profiles_covered hb hcontract hlen h V hh hlegal hi
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

theorem scaling_candidate_le_half (bs : List ℕ) (hclock : clockLegal bs)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum) {A : ℕ}
    (hA : A ∈ prunedCandidates bs) (hsafe : scalingSafe bs A = true) :
    2 * A ≤ greatestFixed bs := by
  have hc := (mem_prunedCandidates_iff bs hcontract A).mp hA
  exact (extrema_verified bs hcontract).2.2 (2 * A)
    (run_double_of_binaryCheck hclock hc hsafe) |>.2

theorem extrema_gap_rejects_scalingSafe (bs : List ℕ) (hclock : clockLegal bs)
    (hcontract : 3 ^ bs.length < 2 ^ bs.sum)
    (hgap : greatestFixed bs < 2 * leastFixed bs) {A : ℕ}
    (hA : A ∈ prunedCandidates bs) : scalingSafe bs A ≠ true := by
  intro hsafe
  have hc := (mem_prunedCandidates_iff bs hcontract A).mp hA
  have hlo := ((extrema_verified bs hcontract).2.2 A (check_fixed hc)).1
  have hhi := scaling_candidate_le_half bs hclock hcontract hA hsafe
  omega

theorem search_verified : SearchCertificate := by
  intro bs hclock hcontract
  refine ⟨mem_prunedCandidates_iff bs hcontract, ?_, extrema_verified bs hcontract,
    ?_, ?_⟩
  · intro A
    rw [mem_candidates_iff bs hcontract, mem_prunedCandidates_iff bs hcontract]
  · intro A hA hsafe
    exact scaling_candidate_le_half bs hclock hcontract hA hsafe
  · intro A hA
    have hlen : 0 < bs.length := by
      by_contra hn
      have hnil : bs = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hnil] at hcontract
    exact ordinary_cycle_of_binaryCheck hclock hlen
      ((mem_prunedCandidates_iff bs hcontract A).mp hA)

/-- Kernel-checked acceptance of the known positive odd cycle, in both
normalizations. These examples are validation, not new cycle exclusions. -/
theorem known_cycle_candidates : prunedCandidates [2] = {1, 2} := by decide

/-- This schedule has nineteen raw rounded fixed points, but no admissible
binary profile. The solver must check offsets and the cyclic legality test. -/
theorem five_clock_rejection : prunedCandidates [1, 2, 1, 2, 2] = ∅ := by decide

theorem scaling_restriction_is_needed :
    BinaryRounded.roundedStep 1 2 = 4 ∧ BinaryRounded.roundedStep 1 4 ≠ 2 * 4 := by decide


end CollatzConjecture.RoundedSearch

namespace CollatzConjecture.RoundedSearchMechanical

open RoundedSearch

theorem pruned_card_le {k s : ℕ} (hk : 0 < k)
    (hcontract : (3 : ℕ) ^ k < 2 ^ s) :
    (prunedCandidates (clocks k s)).card ≤ k * 2 ^ s / (2 ^ s - 3 ^ k) + 1 := by
  have hc : 3 ^ (clocks k s).length < 2 ^ (clocks k s).sum := by
    simpa only [clocks_length, clocks_sum hk] using hcontract
  rw [← candidates_eq_pruned (clocks k s) hc]
  exact candidates_card_le hk hcontract

/-- A small validation of the arithmetic interval bound. This is not a
claim of new period coverage; all binary height choices use one interval. -/
theorem forty_one_clock_cap : bound (clocks 41 65) = 2603 := by decide

theorem forty_one_binary_cap :
    2 * onesCorrection (clocks 41 65) / (2 ^ 65 - 3 ^ 41) = 1734 := by decide


end CollatzConjecture.RoundedSearchMechanical
