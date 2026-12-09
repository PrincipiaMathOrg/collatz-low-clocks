import Collatz.Ledger.RankSparse

/-!
# Rank sign propagation through blocks

Weight a recurrence along a segment so that the change is the sum of
scaled forcing terms. At the end of a homogeneous gap the state is a
multiple of a power of three. The next block preserves its sign when
the accumulated forcing is strictly smaller than that power.
-/

namespace CollatzConjecture.RankSign

variable {ι : Type*}

/-- The product of the segment's scales divided by the same power of three. -/
def segmentWeight (next : ι → ι) (scale : ι → ℤ) (a : ι) (n : ℕ) : ℚ :=
  (∏ t ∈ Finset.range n, (scale (next^[t] a) : ℚ)) / (3 : ℚ) ^ n

private theorem segmentWeight_succ (next : ι → ι) (scale : ι → ℤ) (a : ι) (n : ℕ) :
    segmentWeight next scale a (n + 1) =
      segmentWeight next scale a n * (scale (next^[n] a) : ℚ) / 3 := by
  simp only [segmentWeight, Finset.prod_range_succ, pow_succ]
  field_simp

private theorem segmentWeight_pos {next : ι → ι} {scale : ι → ℤ} {a : ι} {n : ℕ}
    (hscale : ∀ i, 0 < scale i) : 0 < segmentWeight next scale a n := by
  refine div_pos (Finset.prod_pos (fun t _ => ?_)) (by positivity)
  exact_mod_cast hscale (next^[t] a)

private theorem segmentWeight_le {next : ι → ι} {scale : ι → ℤ} {a : ι} {n : ℕ}
    (hscale : ∀ i, 0 < scale i) (hcap : ∀ t < n, scale (next^[t] a) ≤ 4) :
    segmentWeight next scale a n ≤ (4 / 3 : ℚ) ^ n := by
  induction n with
  | zero => simp [segmentWeight]
  | succ n ih =>
    have htail : (scale (next^[n] a) : ℚ) ≤ 4 := by exact_mod_cast hcap n n.lt_succ_self
    rw [segmentWeight_succ, pow_succ]
    calc
      _ ≤ segmentWeight next scale a n * 4 / 3 := by
        gcongr
        exact (segmentWeight_pos hscale).le
      _ ≤ (4 / 3 : ℚ) ^ n * 4 / 3 := by
        gcongr
        exact ih (fun t ht => hcap t (Nat.lt_succ_of_lt ht))
      _ = _ := by ring

private theorem Recurrence.segment_increment {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (a : ι) (n : ℕ) :
    segmentWeight next scale a (n + 1) * (J (next^[n + 1] a) : ℚ) =
      segmentWeight next scale a n * (J (next^[n] a) : ℚ) +
        segmentWeight next scale a n * (H (next^[n] a) : ℚ) / 3 := by
  rw [segmentWeight_succ, Function.iterate_succ_apply']
  have he : (scale (next^[n] a) : ℚ) * (J (next (next^[n] a)) : ℚ) =
      3 * (J (next^[n] a) : ℚ) + (H (next^[n] a) : ℚ) := by
    exact_mod_cast hrec (next^[n] a)
  linear_combination (segmentWeight next scale a n / 3) * he

/-- The normalized state equals the entrance state plus accumulated signed forcing. -/
theorem Recurrence.segment_accumulation {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (a : ι) (n : ℕ) :
    segmentWeight next scale a n * (J (next^[n] a) : ℚ) = (J a : ℚ) +
      ∑ t ∈ Finset.range n, segmentWeight next scale a t * (H (next^[t] a) : ℚ) / 3 := by
  induction n with
  | zero => simp [segmentWeight]
  | succ n ih => rw [hrec.segment_increment, ih, Finset.sum_range_succ, add_assoc]

/-- Scales at most four give the geometric error bound `B * ((4/3)^n - 1)`. -/
theorem Recurrence.segment_error_le {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) {a : ι} {n : ℕ} {B : ℚ}
    (hcap : ∀ t < n, scale (next^[t] a) ≤ 4)
    (hH : ∀ t < n, |(H (next^[t] a) : ℚ)| ≤ B) :
    |segmentWeight next scale a n * (J (next^[n] a) : ℚ) - (J a : ℚ)| ≤
      B * ((4 / 3 : ℚ) ^ n - 1) := by
  induction n with
  | zero => simp [segmentWeight]
  | succ n ih =>
    have hsmall (t : ℕ) (ht : t < n) := Nat.lt_succ_of_lt ht
    have hterm : |segmentWeight next scale a n * (H (next^[n] a) : ℚ) / 3| ≤
        B * (4 / 3 : ℚ) ^ n / 3 := by
      rw [abs_div, abs_mul, abs_of_pos (segmentWeight_pos hscale), abs_of_pos (by norm_num : (0 : ℚ) < 3)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [mul_comm B]
      exact mul_le_mul (segmentWeight_le hscale (fun t ht => hcap t (hsmall t ht)))
        (hH n n.lt_succ_self) (abs_nonneg _) (by positivity)
    rw [hrec.segment_increment]
    calc
      _ = |(segmentWeight next scale a n * (J (next^[n] a) : ℚ) - (J a : ℚ)) +
          segmentWeight next scale a n * (H (next^[n] a) : ℚ) / 3| := by congr 1; ring
      _ ≤ |segmentWeight next scale a n * (J (next^[n] a) : ℚ) - (J a : ℚ)| +
          |segmentWeight next scale a n * (H (next^[n] a) : ℚ) / 3| := abs_add_le _ _
      _ ≤ B * ((4 / 3 : ℚ) ^ n - 1) + B * (4 / 3 : ℚ) ^ n / 3 :=
        add_le_add (ih (fun t ht => hcap t (hsmall t ht)) (fun t ht => hH t (hsmall t ht))) hterm
      _ = _ := by rw [pow_succ]; ring

/-- A nonzero entrance divisible by `3^q` keeps its strict sign through a short block. -/
theorem Recurrence.sign_of_divisible_block {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) {a : ι} {q L : ℕ} {B : ℚ}
    (hB : 0 ≤ B) (hcap : ∀ t < L, scale (next^[t] a) ≤ 4)
    (hH : ∀ t < L, |(H (next^[t] a) : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    (hdiv : (3 : ℤ) ^ q ∣ J a) (hseed : J a ≠ 0) :
    (0 < J a ∧ ∀ t ≤ L, 0 < J (next^[t] a)) ∨ (J a < 0 ∧ ∀ t ≤ L, J (next^[t] a) < 0) := by
  have hd : (3 : ℤ) ^ q ∣ |J a| := by
    rcases le_or_gt 0 (J a) with hn | hn
    · rwa [abs_of_nonneg hn]
    · rw [abs_of_neg hn]
      exact dvd_neg.mpr hdiv
  have hmag : (3 : ℚ) ^ q ≤ |(J a : ℚ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hseed) hd
  have herr (t : ℕ) (ht : t ≤ L) :
      |segmentWeight next scale a t * (J (next^[t] a) : ℚ) - (J a : ℚ)| < |(J a : ℚ)| := by
    refine lt_of_le_of_lt (hrec.segment_error_le hscale (fun i hi => hcap i (hi.trans_le ht))
      (fun i hi => hH i (hi.trans_le ht))) ?_
    have hm := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4 / 3) ht
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hm 1) hB).trans_lt (hstrict.trans_le hmag)
  rcases lt_or_gt_of_ne hseed with hn | hp
  · right
    refine ⟨hn, fun t ht => ?_⟩
    have hj : (J a : ℚ) < 0 := by exact_mod_cast hn
    have hb := (abs_lt.mp (herr t ht)).2
    rw [abs_of_neg hj] at hb
    have hp : 0 < segmentWeight next scale a t * -(J (next^[t] a) : ℚ) := by
      rw [mul_neg]
      linarith
    have hn' : (J (next^[t] a) : ℚ) < 0 :=
      neg_pos.mp ((mul_pos_iff_of_pos_left (segmentWeight_pos hscale)).mp hp)
    exact_mod_cast hn'
  · left
    refine ⟨hp, fun t ht => ?_⟩
    have hj : 0 < (J a : ℚ) := by exact_mod_cast hp
    have hb := (abs_lt.mp (herr t ht)).1
    rw [abs_of_pos hj] at hb
    have hd : 0 < segmentWeight next scale a t * (J (next^[t] a) : ℚ) := by linarith
    have hp' : 0 < (J (next^[t] a) : ℚ) := (mul_pos_iff_of_pos_left (segmentWeight_pos hscale)).mp hd
    exact_mod_cast hp'

/-- A homogeneous gap supplies the divisibility needed to preserve the sign through the next block. -/
theorem Recurrence.sign_of_block_after_zero_gap {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcop : ∀ i, IsCoprime (scale i) (3 : ℤ)) {a b : ι} {q L : ℕ} {B : ℚ}
    (hB : 0 ≤ B) (hcap : ∀ t < L, scale (next^[t] a) ≤ 4)
    (hH : ∀ t < L, |(H (next^[t] a) : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    (ha : next^[q] b = a) (hzero : ∀ t < q, H (next^[t] b) = 0) (hseed : J a ≠ 0) :
    (0 < J a ∧ ∀ t ≤ L, 0 < J (next^[t] a)) ∨ (J a < 0 ∧ ∀ t ≤ L, J (next^[t] a) < 0) := by
  have hdiv := hrec.pow_three_dvd_of_zero_segment hcop hzero
  rw [ha] at hdiv
  exact hrec.sign_of_divisible_block hscale hB hcap hH hstrict hdiv hseed

/-- Every entrance is followed by a short block, a homogeneous gap, and another entrance. -/
def BlockSchedule (next : ι → ι) (H : ι → ℤ) (entrances : Set ι) (q L : ℕ) : Prop :=
  ∀ a ∈ entrances, ∃ l g : ℕ, l ≤ L ∧ q ≤ g ∧ 0 < l + g ∧ next^[l + g] a ∈ entrances ∧
    ∀ t < g, H (next^[t + l] a) = 0

private theorem Recurrence.pos_of_zero_segment {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) {a : ι} {n : ℕ}
    (hzero : ∀ t < n, H (next^[t] a) = 0) (ha : 0 < J a) : 0 < J (next^[n] a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (mul_pos_iff_of_pos_left (hscale (next^[n] a))).mp
    rw [hrec (next^[n] a), hzero n n.lt_succ_self, add_zero]
    exact mul_pos (by norm_num) (ih (fun t ht => hzero t (Nat.lt_succ_of_lt ht)))

private theorem Recurrence.pos_along_block_schedule {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) (hcap : ∀ i, scale i ≤ 4)
    (hcop : ∀ i, IsCoprime (scale i) (3 : ℤ)) {entrances : Set ι} {q L : ℕ} {B : ℚ}
    (hschedule : BlockSchedule next H entrances q L) (hB : 0 ≤ B) (hH : ∀ i, |(H i : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q) (n : ℕ) :
    ∀ a ∈ entrances, (3 : ℤ) ^ q ∣ J a → 0 < J a → 0 < J (next^[n] a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hdiv hpos
    obtain ⟨l, g, hl, hg, hlen, hnext, hzero⟩ := hschedule a ha
    have hsign := hrec.sign_of_divisible_block hscale hB (fun t _ => hcap (next^[t] a))
      (fun t _ => hH (next^[t] a)) hstrict hdiv hpos.ne'
    have hblock : ∀ t ≤ L, 0 < J (next^[t] a) := by
      rcases hsign with hp | hn
      · exact hp.2
      · exact (not_lt_of_ge hpos.le hn.1).elim
    have hthrough (t : ℕ) (ht : t ≤ l + g) : 0 < J (next^[t] a) := by
      by_cases htle : t ≤ l
      · exact hblock t (htle.trans hl)
      · have hsplit : l ≤ t := by omega
        have hz (j : ℕ) (hj : j < t - l) : H (next^[j] (next^[l] a)) = 0 := by
          rw [← Function.iterate_add_apply]
          exact hzero j (by omega)
        have hp := hrec.pos_of_zero_segment hscale hz (hblock l hl)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hsplit] at hp
        exact hp
    by_cases hn : n ≤ l + g
    · exact hthrough n hn
    · have hz (t : ℕ) (ht : t < q) : H (next^[t] (next^[g - q + l] a)) = 0 := by
        rw [← Function.iterate_add_apply, ← Nat.add_assoc]
        exact hzero _ (by omega)
      have hdiv' := hrec.pow_three_dvd_of_zero_segment hcop hz
      rw [← Function.iterate_add_apply, show q + (g - q + l) = l + g by omega] at hdiv'
      have hp := ih (n - (l + g)) (by omega) _ hnext hdiv' (hthrough _ le_rfl)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (show l + g ≤ n by omega)] at hp
      exact hp

/-- A positive entrance preceded by a homogeneous gap forces positivity on its entire orbit. -/
theorem Recurrence.pos_of_block_schedule {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) (hcap : ∀ i, scale i ≤ 4)
    (hcop : ∀ i, IsCoprime (scale i) (3 : ℤ)) {entrances : Set ι} {q L : ℕ} {B : ℚ}
    (hschedule : BlockSchedule next H entrances q L) (hB : 0 ≤ B) (hH : ∀ i, |(H i : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q) {a b : ι} (ha : a ∈ entrances)
    (hb : next^[q] b = a) (hzero : ∀ t < q, H (next^[t] b) = 0) (hseed : 0 < J a) :
    ∀ n, 0 < J (next^[n] a) := by
  have hd := hrec.pow_three_dvd_of_zero_segment hcop hzero
  rw [hb] at hd
  exact fun n => hrec.pos_along_block_schedule hscale hcap hcop hschedule hB hH hstrict n a ha hd hseed

/-- A single nonzero entrance certifies a constant strict sign on a transitive recurrence. -/
theorem Recurrence.sign_of_block_schedule {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) (hcap : ∀ i, scale i ≤ 4)
    (hcop : ∀ i, IsCoprime (scale i) (3 : ℤ)) {entrances : Set ι} {q L : ℕ} {B : ℚ}
    (hschedule : BlockSchedule next H entrances q L) (hB : 0 ≤ B) (hH : ∀ i, |(H i : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q) {a b : ι} (ha : a ∈ entrances)
    (hb : next^[q] b = a) (hzero : ∀ t < q, H (next^[t] b) = 0) (hseed : J a ≠ 0)
    (hreach : ∀ i, ∃ n : ℕ, next^[n] a = i) : (∀ i, 0 < J i) ∨ (∀ i, J i < 0) := by
  rcases lt_or_gt_of_ne hseed with hn | hp
  · right
    have hneg : Recurrence next scale (-J) (-H) := by
      intro i
      simp only [Pi.neg_apply, mul_neg]
      rw [hrec i]
      ring
    have hschedule' : BlockSchedule next (-H) entrances q L := by
      intro x hx
      obtain ⟨l, g, hl, hg, hlen, hnext, hgap⟩ := hschedule x hx
      exact ⟨l, g, hl, hg, hlen, hnext, fun t ht => by simp [hgap t ht]⟩
    have hH' (i : ι) : |((-H) i : ℚ)| ≤ B := by simpa using hH i
    have hzero' (t : ℕ) (ht : t < q) : (-H) (next^[t] b) = 0 := by simp [hzero t ht]
    have hpos := hneg.pos_of_block_schedule hscale hcap hcop hschedule' hB hH' hstrict ha hb hzero'
      (by simpa using hn)
    intro i
    obtain ⟨n, rfl⟩ := hreach i
    simpa using hpos n
  · left
    have hpos := hrec.pos_of_block_schedule hscale hcap hcop hschedule hB hH hstrict ha hb hzero hp
    intro i
    obtain ⟨n, rfl⟩ := hreach i
    exact hpos n

/-- Positive evaluation selects the positive sign and bounds the gap for separated blocks. -/
theorem Recurrence.eval_gap_of_block_schedule [Fintype ι] {next : ι ≃ ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i) (hcap : ∀ i, scale i ≤ 4)
    (hcop : ∀ i, IsCoprime (scale i) (3 : ℤ)) {entrances : Set ι} {q L : ℕ} {B : ℚ}
    (hschedule : BlockSchedule next H entrances q L) (hB : 0 ≤ B) (hH : ∀ i, |(H i : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q) {a b : ι} (ha : a ∈ entrances)
    (hb : next^[q] b = a) (hzero : ∀ t < q, H (next^[t] b) = 0) (hseed : J a ≠ 0)
    (hreach : ∀ i, ∃ n : ℕ, next^[n] a = i) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (he : 0 < eval w J)
    {eigenvalue : ℝ} (heigenvalue : 3 ≤ eigenvalue)
    (hcal : ∀ i, w i * (scale i : ℝ) = eigenvalue * w (next i)) :
    (eigenvalue - 3) * (∑ i, w i) ≤ eval w H := by
  have hp : ∀ i, 0 < J i := by
    rcases hrec.sign_of_block_schedule hscale hcap hcop hschedule hB hH hstrict ha hb hzero hseed hreach with
      hpos | hneg
    · exact hpos
    · have hnonpos : eval w J ≤ 0 :=
        Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (by exact_mod_cast (hneg i).le))
      exact (not_lt_of_ge hnonpos he).elim
  have hsum : (∑ i, w i) ≤ eval w J := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hi : (1 : ℝ) ≤ (J i : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ J i by have := hp i; omega)
    simpa using mul_le_mul_of_nonneg_left hi (hw i)
  rw [hrec.eval_balance hcal]
  exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr heigenvalue)

#print axioms Recurrence.segment_accumulation
#print axioms Recurrence.segment_error_le
#print axioms Recurrence.sign_of_divisible_block
#print axioms Recurrence.sign_of_block_after_zero_gap
#print axioms Recurrence.pos_of_block_schedule
#print axioms Recurrence.sign_of_block_schedule
#print axioms Recurrence.eval_gap_of_block_schedule

end CollatzConjecture.RankSign
