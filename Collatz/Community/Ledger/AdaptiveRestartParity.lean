import Collatz.Community.Ledger.AdaptiveRestartCounting

/-! Both-tail, all-window parity concentration at actual resolved record restarts.
This is a supporting input for HV06, not a growing-edit capacity theorem.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable section

namespace CollatzConjecture.AdaptiveRestartParity

open Finset Function
open ParityCylinder

abbrev Bit := Fin 2
abbrev Word (H : ℕ) := Fin H → Bit

def tilt : ℝ := 10001 / 10000
def decay : ℝ := 10000 / 10001

def stepScore (upper : Bool) (b : Bit) : ℤ :=
  if upper then 200 * (b.val : ℤ) - 101 else 99 - 200 * (b.val : ℤ)

def score (upper : Bool) : (H : ℕ) → Word H → ℤ
  | 0, _ => 0
  | H + 1, w => stepScore upper (w 0) + score upper H (Fin.tail w)

theorem tilt_pos : 0 < tilt := by norm_num [tilt]
theorem tilt_ge_one : 1 ≤ tilt := by norm_num [tilt]
theorem decay_bounds : 0 < decay ∧ decay < 1 := by norm_num [decay]

theorem coin_certificate (upper : Bool) :
    tilt ^ (stepScore upper 0) + tilt ^ (stepScore upper 1) ≤ 2 := by
  cases upper <;> norm_num [tilt, stepScore]

theorem score_moment (upper : Bool) (H : ℕ) :
    (∑ w : Word H, tilt ^ (score upper H w)) ≤ (2 : ℝ) ^ H := by
  induction H with
  | zero => simp [score]
  | succ H ih =>
    rw [MarkedDeviation.sum_words_succ]
    simp_rw [score, Fin.cons_zero, Fin.tail_cons, zpow_add₀ tilt_pos.ne']
    calc
      _ = ∑ b : Bit, tilt ^ (stepScore upper b) *
          (∑ w : Word H, tilt ^ (score upper H w)) := by simp_rw [mul_sum]
      _ ≤ ∑ b : Bit, tilt ^ (stepScore upper b) * (2 : ℝ) ^ H :=
        sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left ih (zpow_nonneg tilt_pos.le _))
      _ = (tilt ^ (stepScore upper 0) + tilt ^ (stepScore upper 1)) * (2 : ℝ) ^ H := by
        rw [Fin.sum_univ_two]
        ring
      _ ≤ 2 * (2 : ℝ) ^ H :=
        mul_le_mul_of_nonneg_right (coin_certificate upper) (by positivity)
      _ = _ := by rw [pow_succ]; ring

def window (H c s : ℕ) (h : c + s ≤ H) (w : Word H) : Word s :=
  fun i => w ⟨c + i.val, by have := i.isLt; omega⟩

def windowScore (upper : Bool) (H c s : ℕ) (h : c + s ≤ H) (w : Word H) : ℤ :=
  score upper s (window H c s h w)

theorem window_moment (upper : Bool) (H c s : ℕ) (h : c + s ≤ H) :
    (∑ w : Word H, tilt ^ (windowScore upper H c s h w)) ≤ (2 : ℝ) ^ H := by
  let P := H - c - s
  have hs : H = c + s + P := by dsimp [P]; omega
  let e : Word H ≃ Word (c + s + P) :=
    Equiv.arrowCongr (finCongr hs) (Equiv.refl Bit)
  have heq : (∑ w : Word H, tilt ^ (windowScore upper H c s h w)) =
      ∑ w : Word (c + s + P), tilt ^ (score upper s (fun i => w ⟨c + i.val, by omega⟩)) := by
    apply Fintype.sum_equiv e
    intro w
    rfl
  rw [heq, MarkedDeviation.sum_word_window c s P (fun w => tilt ^ (score upper s w))]
  calc
    _ ≤ (2 : ℝ) ^ (c + P) * (2 : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (score_moment upper s) (by positivity)
    _ = _ := by rw [← pow_add, show c + P + s = H by omega]

def BadCode (H B : ℕ) (w : Word H) : Prop :=
  ∃ upper : Bool, ∃ c s : ℕ, ∃ h : c + s ≤ H,
    (B : ℤ) ≤ windowScore upper H c s h w

def badWords (H B : ℕ) : Finset (Word H) := by
  classical
  exact univ.filter (BadCode H B)

theorem one_window_card (upper : Bool) (H B c s : ℕ) (h : c + s ≤ H) :
    (((univ : Finset (Word H)).filter
      (fun w => (B : ℤ) ≤ windowScore upper H c s h w)).card : ℝ) ≤
      (2 : ℝ) ^ H * decay ^ B := by
  classical
  let A := (univ : Finset (Word H)).filter
    (fun w => (B : ℤ) ≤ windowScore upper H c s h w)
  have hm : (A.card : ℝ) * tilt ^ B ≤
      ∑ w : Word H, tilt ^ (windowScore upper H c s h w) := by
    calc
      _ = ∑ _w ∈ A, tilt ^ B := by simp
      _ ≤ ∑ w ∈ A, tilt ^ (windowScore upper H c s h w) := by
        apply sum_le_sum
        intro w hw
        simpa only [zpow_natCast] using
          zpow_le_zpow_right₀ tilt_ge_one (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => (zpow_pos tilt_pos _).le)
  have ht := mul_le_mul_of_nonneg_right (hm.trans (window_moment upper H c s h))
    (pow_nonneg decay_bounds.1.le B)
  have hi : tilt ^ B * decay ^ B = 1 := by
    rw [← mul_pow, show tilt * decay = 1 by norm_num [tilt, decay], one_pow]
  simpa only [mul_assoc, hi, mul_one] using ht

theorem all_window_word_card (H B : ℕ) :
    ((badWords H B).card : ℝ) ≤
      2 * ((H : ℝ) + 1) ^ 2 * (2 : ℝ) ^ H * decay ^ B := by
  classical
  let I := Bool × Fin (H + 1) × Fin (H + 1)
  let A : I → Finset (Word H) := fun p =>
    if h : p.2.1.val + p.2.2.val ≤ H then
      univ.filter (fun w => (B : ℤ) ≤ windowScore p.1 H p.2.1.val p.2.2.val h w)
    else ∅
  have hsub : univ.filter (BadCode H B) ⊆ (univ : Finset I).biUnion A := by
    intro w hw
    obtain ⟨upper, c, s, h, hz⟩ := (mem_filter.mp hw).2
    let p : I := (upper, ⟨c, by omega⟩, ⟨s, by omega⟩)
    apply mem_biUnion.mpr
    refine ⟨p, mem_univ _, ?_⟩
    change w ∈ if h' : c + s ≤ H then _ else _
    rw [dite_eq_left h]
    exact mem_filter.mpr ⟨mem_univ _, hz⟩
  have hc (p : I) : ((A p).card : ℝ) ≤ (2 : ℝ) ^ H * decay ^ B := by
    dsimp only [A]
    split_ifs with h
    · exact one_window_card p.1 H B p.2.1.val p.2.2.val h
    · simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (pow_nonneg decay_bounds.1.le B)
  have hcard := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ p : I, ((A p).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p : I, (2 : ℝ) ^ H * decay ^ B := sum_le_sum (fun p _ => hc p)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      dsimp only [I]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

def badResidues (H B : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ H)).filter (fun n => BadCode H B (parityCode H n))

theorem bad_residue_card (H B : ℕ) :
    ((badResidues H B).card : ℝ) ≤
      2 * ((H : ℝ) + 1) ^ 2 * (2 : ℝ) ^ H * decay ^ B := by
  classical
  let A := badResidues H B
  have hinj : Set.InjOn (parityCode H) ↑A := by
    intro n hn m hm he
    have hn' : n < 2 ^ H := mem_range.mp (mem_filter.mp hn).1
    have hm' : m < 2 ^ H := mem_range.mp (mem_filter.mp hm).1
    exact congrArg Fin.val (parityCode_residue_injective H
      (show parityCode H (⟨n, hn'⟩ : Fin (2 ^ H)).val =
        parityCode H (⟨m, hm'⟩ : Fin (2 ^ H)).val from he))
  have hs : A.image (parityCode H) ⊆ badWords H B := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hn).2⟩
  have hc : A.card ≤ (badWords H B).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hs
  exact (show (A.card : ℝ) ≤ ((badWords H B).card : ℝ) by exact_mod_cast hc).trans
    (all_window_word_card H B)

theorem parity_tail (H n : ℕ) :
    Fin.tail (parityCode (H + 1) n) = parityCode H (shortcutStep n) := by
  funext i
  apply Fin.ext
  change shortcutStep^[i.val + 1] n % 2 = shortcutStep^[i.val] (shortcutStep n) % 2
  rw [iterate_succ_apply]

theorem score_actual (upper : Bool) (H n : ℕ) :
    score upper H (parityCode H n) =
      if upper then 200 * (shortcutOddCount H n : ℤ) - 101 * H
      else 99 * (H : ℤ) - 200 * shortcutOddCount H n := by
  induction H generalizing n with
  | zero => simp [score, shortcutOddCount]
  | succ H ih =>
    rw [score, parity_tail, ih, shortcutOddCount]
    by_cases he : Even n
    · have hb : (parityCode (H + 1) n 0).val = 0 := Nat.even_iff.mp he
      rw [stepScore, hb, ite_eq_left he]
      cases upper <;> simp <;> omega
    · have hb : (parityCode (H + 1) n 0).val = 1 := by
        change n % 2 = 1
        rw [Nat.even_iff] at he
        omega
      rw [stepScore, hb, ite_eq_right he]
      cases upper <;> simp <;> omega

theorem window_actual (H c s n : ℕ) (h : c + s ≤ H) :
    window H c s h (parityCode H n) = parityCode s (shortcutStep^[c] n) := by
  funext i
  apply Fin.ext
  change shortcutStep^[c + i.val] n % 2 = shortcutStep^[i.val] (shortcutStep^[c] n) % 2
  rw [Nat.add_comm c i.val, iterate_add_apply]

theorem window_score_actual (upper : Bool) (H c s n : ℕ) (h : c + s ≤ H) :
    windowScore upper H c s h (parityCode H n) =
      if upper then 200 * (shortcutOddCount s (shortcutStep^[c] n) : ℤ) - 101 * s
      else 99 * (s : ℤ) - 200 * shortcutOddCount s (shortcutStep^[c] n) := by
  rw [windowScore, window_actual, score_actual]

def BadDeviation (H B n : ℕ) : Prop :=
  ∃ c s : ℕ, c + s ≤ H ∧
    (101 * s + B ≤ 200 * shortcutOddCount s (shortcutStep^[c] n) ∨
      200 * shortcutOddCount s (shortcutStep^[c] n) + B ≤ 99 * s)

theorem actual_bad_code_iff (H B n : ℕ) :
    BadCode H B (parityCode H n) ↔ BadDeviation H B n := by
  constructor
  · rintro ⟨upper, c, s, h, hz⟩
    rw [window_score_actual] at hz
    refine ⟨c, s, h, ?_⟩
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hz
    · right
      omega
    · left
      omega
  · rintro ⟨c, s, h, hz | hz⟩
    · refine ⟨true, c, s, h, ?_⟩
      rw [window_score_actual]
      simp only [ite_true]
      omega
    · refine ⟨false, c, s, h, ?_⟩
      rw [window_score_actual]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem bad_residue_iff (H B n : ℕ) :
    n % 2 ^ H ∈ badResidues H B ↔ BadDeviation H B n := by
  classical
  constructor
  · intro hn
    have hc := (mem_filter.mp hn).2
    rw [parityCode_mod_pow] at hc
    exact (actual_bad_code_iff H B n).mp hc
  · intro hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [parityCode_mod_pow]
    exact (actual_bad_code_iff H B n).mpr hn

def badSources (N T H B : ℕ) : Finset ℕ :=
  AdaptiveRestart.badRestarts N T (2 ^ H) (badResidues H B)

theorem bad_sources_mem (N T H B n : ℕ) :
    n ∈ badSources N T H B ↔ n ≤ N ∧
      ∃ t ≤ T, AdaptiveRestart.Record t n ∧
        (2 : ℝ) ^ H + t + 1 ≤ AdaptiveRestart.scale t (shortcutOddCount t n) * N ∧
        BadDeviation H B (shortcutStep^[t] n) := by
  classical
  simp only [badSources, AdaptiveRestart.badRestarts, mem_filter, mem_Icc,
    zero_le, true_and, bad_residue_iff, Nat.cast_pow, Nat.cast_ofNat]

/-- Unconditional both-tail, all-subinterval control at every resolved actual restart. -/
theorem bad_sources_bound (N T H B : ℕ) :
    ((badSources N T H B).card : ℝ) ≤
      4 * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * N * decay ^ B := by
  have hcNat := AdaptiveRestart.bad_restarts_bound N T (2 ^ H)
    (badResidues H B) (by positivity)
  have hc : (2 : ℝ) ^ H * (badSources N T H B).card ≤
      2 * ((T : ℝ) + 1) ^ 3 * (badResidues H B).card * N := by
    exact_mod_cast hcNat
  have hw := bad_residue_card H B
  have hm := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 2 * ((T : ℝ) + 1) ^ 3 * N by positivity)
  have hf : (2 : ℝ) ^ H * (badSources N T H B).card ≤
      (2 : ℝ) ^ H * (4 * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * N * decay ^ B) := by
    nlinarith only [hc, hm]
  exact le_of_mul_le_mul_left hf (by positivity)

/-- All original labels obtained by removing at most E initial doublings. -/
def dyadicBadSources (N E T H B : ℕ) : Finset ℕ := by
  classical
  exact (Icc 0 N).filter (fun n => ∃ e ≤ E, ∃ u ∈ badSources N T H B, n = 2 ^ e * u)

theorem dyadic_bad_card (N E T H B : ℕ) :
    (dyadicBadSources N E T H B).card ≤ (E + 1) * (badSources N T H B).card := by
  classical
  let S := badSources N T H B
  let A := fun e => S.image (fun u => 2 ^ e * u)
  have hs : dyadicBadSources N E T H B ⊆ (range (E + 1)).biUnion A := by
    intro n hn
    obtain ⟨_, e, he, u, hu, rfl⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨e, mem_range.mpr (by omega), mem_image.mpr ⟨u, hu, rfl⟩⟩
  calc
    _ ≤ ((range (E + 1)).biUnion A).card := card_le_card hs
    _ ≤ ∑ e ∈ range (E + 1), (A e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ range (E + 1), S.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp [S]

theorem dyadic_bad_bound (N E T H B : ℕ) :
    ((dyadicBadSources N E T H B).card : ℝ) ≤
      4 * ((E : ℝ) + 1) * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * N * decay ^ B := by
  have hc : ((dyadicBadSources N E T H B).card : ℝ) ≤
      ((E : ℝ) + 1) * (badSources N T H B).card := by
    exact_mod_cast dyadic_bad_card N E T H B
  calc
    _ ≤ ((E : ℝ) + 1) * (badSources N T H B).card := hc
    _ ≤ ((E : ℝ) + 1) *
        (4 * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * N * decay ^ B) :=
      mul_le_mul_of_nonneg_left (bad_sources_bound N T H B) (by positivity)
    _ = _ := by ring

/-- Marginal caps are imposed on the original physical labels. -/
theorem bad_marginal_mass (N E T H B : ℕ) {D : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (w : ℕ → ℝ)
    (hw : ∀ n ∈ dyadicBadSources N E T H B, w n ≤ D / (N : ℝ)) :
    (∑ n ∈ dyadicBadSources N E T H B, w n) ≤
      4 * D * ((E : ℝ) + 1) * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * decay ^ B := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _n ∈ dyadicBadSources N E T H B, D / (N : ℝ) := sum_le_sum hw
    _ = ((dyadicBadSources N E T H B).card : ℝ) * (D / (N : ℝ)) := by simp
    _ ≤ (4 * ((E : ℝ) + 1) * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * N * decay ^ B) *
        (D / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (dyadic_bad_bound N E T H B) (div_nonneg hD hNR.le)
    _ = _ := by field_simp

open Filter
open scoped Topology

theorem decay_power_10000_half : decay ^ 10000 ≤ (1 / 2 : ℝ) := by
  have hb := one_add_mul_le_pow (a := (1 / 10000 : ℝ)) (by norm_num) 10000
  simp only [Nat.cast_ofNat] at hb
  have h0 : (1 : ℝ) + 10000 * (1 / 10000) = 2 := by norm_num
  have h1 : (1 : ℝ) + 1 / 10000 = tilt := by norm_num [tilt]
  rw [h0, h1] at hb
  have hp : tilt ^ 10000 * decay ^ 10000 = 1 := by
    rw [← mul_pow, show tilt * decay = 1 by norm_num [tilt, decay], one_pow]
  have hm := mul_le_mul_of_nonneg_right hb (pow_nonneg decay_bounds.1.le 10000)
  rw [hp] at hm
  linarith

theorem decay_power_50000 : decay ^ 50000 ≤ (1 / 32 : ℝ) := by
  calc
    _ = (decay ^ 10000) ^ 5 := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (pow_nonneg decay_bounds.1.le _) decay_power_10000_half 5
    _ = _ := by norm_num

def envelope (l : ℕ) : ℝ :=
  4 * ((2 : ℝ) ^ l + 1) ^ 4 * (((l : ℝ) + 1) ^ 3 + 1) ^ 2 * decay ^ (50000 * l)

theorem envelope_nonneg (l : ℕ) : 0 ≤ envelope l := by
  have hd : 0 ≤ decay := decay_bounds.1.le
  unfold envelope
  positivity

theorem envelope_le_geometric (l : ℕ) (hl1 : 1 ≤ l) :
    envelope l ≤ 16384 * (l : ℝ) ^ 6 * (1 / 2 : ℝ) ^ l := by
  have h1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl1
  have hd : 0 ≤ decay := decay_bounds.1.le
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hpow : ((2 : ℝ) ^ l) ^ 4 = (16 : ℝ) ^ l := by
    rw [← pow_mul, Nat.mul_comm l 4, pow_mul]
    norm_num
  have hT : ((2 : ℝ) ^ l + 1) ^ 4 ≤ 16 * (16 : ℝ) ^ l := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ l) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by rw [mul_pow, hpow]; norm_num
  have hx : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hH : (((l : ℝ) + 1) ^ 3 + 1) ^ 2 ≤ 4 * ((l : ℝ) + 1) ^ 6 := by
    calc
      _ ≤ (2 * ((l : ℝ) + 1) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hQ : ((l : ℝ) + 1) ^ 6 ≤ 64 * (l : ℝ) ^ 6 := by
    calc
      _ ≤ (2 * (l : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      _ = _ := by ring
  have hsmall : (16 * decay ^ 50000) ^ l ≤ (1 / 2 : ℝ) ^ l := by
    have hb := decay_power_50000
    apply pow_le_pow_left₀ (by positivity)
    linarith
  unfold envelope
  calc
    _ ≤ 4 * (16 * (16 : ℝ) ^ l) * (4 * ((l : ℝ) + 1) ^ 6) * decay ^ (50000 * l) := by
      gcongr
    _ = 256 * ((l : ℝ) + 1) ^ 6 * (16 * decay ^ 50000) ^ l := by
      rw [mul_pow, pow_mul]
      ring
    _ ≤ 256 * ((l : ℝ) + 1) ^ 6 * (1 / 2 : ℝ) ^ l := by gcongr
    _ ≤ 256 * (64 * (l : ℝ) ^ 6) * (1 / 2 : ℝ) ^ l := by gcongr
    _ = _ := by ring

theorem envelope_eventually_le : ∀ᶠ l : ℕ in atTop,
    envelope l ≤ 16384 * (l : ℝ) ^ 6 * (1 / 2 : ℝ) ^ l := by
  filter_upwards [eventually_ge_atTop 1] with l hl
  exact envelope_le_geometric l hl

theorem envelope_tendsto : Tendsto envelope atTop (𝓝 0) := by
  have hp := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hc : Tendsto (fun l : ℕ => 16384 * (l : ℝ) ^ 6 * (1 / 2 : ℝ) ^ l) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (tendsto_const_nhds.mul hp : Tendsto
        (fun l : ℕ => 16384 * ((l : ℝ) ^ 6 * (1 / 2 : ℝ) ^ l)) atTop (𝓝 (16384 * 0)))
  exact squeeze_zero' (Eventually.of_forall envelope_nonneg) envelope_eventually_le hc

theorem dyadic_exponent_bound {n u N e : ℕ} (hu : 0 < u)
    (hn : n ≤ N) (hrep : n = 2 ^ e * u) : e ≤ Nat.log2 N := by
  have hp : 2 ^ e ≤ N := by
    have hm := Nat.mul_le_mul_left (2 ^ e) (show 1 ≤ u by omega)
    rw [Nat.mul_one, ← hrep] at hm
    exact hm.trans hn
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) hp

theorem dyadic_bad_of_core {N T H B n u e : ℕ} (hu : 0 < u) (hn : n ≤ N)
    (hrep : n = 2 ^ e * u) (hbad : u ∈ badSources N T H B) :
    n ∈ dyadicBadSources N (Nat.log2 N) T H B := by
  classical
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn⟩,
    e, dyadic_exponent_bound hu hn hrep, u, hbad, hrep⟩

theorem error_le_envelope (E T H l : ℕ) (hE : E ≤ 2 ^ l) (hT : T ≤ 2 ^ l)
    (hH : H ≤ (l + 1) ^ 3) :
    4 * ((E : ℝ) + 1) * ((T : ℝ) + 1) ^ 3 * ((H : ℝ) + 1) ^ 2 * decay ^ (50000 * l) ≤
      envelope l := by
  have hd : 0 ≤ decay := decay_bounds.1.le
  have hEr : (E : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hE
  have hTr : (T : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hT
  have hHr : (H : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by exact_mod_cast hH
  calc
    _ ≤ 4 * ((2 : ℝ) ^ l + 1) * ((2 : ℝ) ^ l + 1) ^ 3 *
        (((l : ℝ) + 1) ^ 3 + 1) ^ 2 * decay ^ (50000 * l) := by gcongr
    _ = _ := by unfold envelope; ring

theorem dyadic_count_le_envelope (N E T H l : ℕ) (hE : E ≤ 2 ^ l) (hT : T ≤ 2 ^ l)
    (hH : H ≤ (l + 1) ^ 3) :
    ((dyadicBadSources N E T H (50000 * l)).card : ℝ) ≤ envelope l * N := by
  have h := mul_le_mul_of_nonneg_right (error_le_envelope E T H l hE hT hH)
    (show (0 : ℝ) ≤ N by positivity)
  have hb := dyadic_bad_bound N E T H (50000 * l)
  nlinarith only [h, hb]

theorem marginal_le_envelope (N E T H l : ℕ) {D : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (hE : E ≤ 2 ^ l) (hT : T ≤ 2 ^ l) (hH : H ≤ (l + 1) ^ 3)
    (w : ℕ → ℝ)
    (hw : ∀ n ∈ dyadicBadSources N E T H (50000 * l), w n ≤ D / (N : ℝ)) :
    (∑ n ∈ dyadicBadSources N E T H (50000 * l), w n) ≤ D * envelope l := by
  have h := mul_le_mul_of_nonneg_left (error_le_envelope E T H l hE hT hH) hD
  have hb := bad_marginal_mass N E T H (50000 * l) hD hN w hw
  nlinarith only [h, hb]

/-- One cutoff works uniformly over all source heights, clock bounds and dyadic lifts. -/
theorem uniform_bad_source_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ l0 : ℕ, ∀ l : ℕ, l0 ≤ l → ∀ N E T H : ℕ, 0 < N →
      E ≤ 2 ^ l → T ≤ 2 ^ l → H ≤ (l + 1) ^ 3 →
      ((dyadicBadSources N E T H (50000 * l)).card : ℝ) < ε * N := by
  obtain ⟨l0, hl0⟩ := eventually_atTop.mp (envelope_tendsto.eventually (Iio_mem_nhds hε))
  refine ⟨l0, ?_⟩
  intro l hl N E T H hN hE hT hH
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  exact (dyadic_count_le_envelope N E T H l hE hT hH).trans_lt
    (mul_lt_mul_of_pos_right (hl0 l hl) hNR)

/-- The same conclusion holds for arbitrary physical marginals, without adaptive independence. -/
theorem uniform_bad_marginal_cutoff {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ l0 : ℕ, ∀ l : ℕ, l0 ≤ l → ∀ N E T H : ℕ, 0 < N →
      E ≤ 2 ^ l → T ≤ 2 ^ l → H ≤ (l + 1) ^ 3 → ∀ w : ℕ → ℝ,
      (∀ n ∈ dyadicBadSources N E T H (50000 * l), w n ≤ D / (N : ℝ)) →
      (∑ n ∈ dyadicBadSources N E T H (50000 * l), w n) < ε := by
  have ht : Tendsto (fun l : ℕ => D * envelope l) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul envelope_tendsto
  obtain ⟨l0, hl0⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨l0, ?_⟩
  intro l hl N E T H hN hE hT hH w hw
  exact (marginal_le_envelope N E T H l hD hN hE hT hH w hw).trans_lt (hl0 l hl)

/-- Every admissible physical pairing has uniformly negligible bad marginal mass. -/
theorem pairing_bad_mass_le_envelope (N E T H l : ℕ) (hN : 0 < N)
    (hE : E ≤ 2 ^ l) (hT : T ≤ 2 ^ l) (hH : H ≤ (l + 1) ^ 3)
    (P : Finset (ℕ × ℕ)) (π : ℕ × ℕ → ℝ)
    (hπ : ∀ p ∈ P, 0 ≤ π p)
    (hleft : ∀ n : ℕ, (∑ p ∈ P with p.1 = n, π p) ≤ 1 / (N : ℝ))
    (hright : ∀ n : ℕ, (∑ p ∈ P with p.2 = n, π p) ≤ 1 / (N : ℝ)) :
    (∑ p ∈ P with p.1 ∈ dyadicBadSources N E T H (50000 * l) ∨
      p.2 ∈ dyadicBadSources N E T H (50000 * l), π p) ≤ 2 * envelope l := by
  classical
  let A := dyadicBadSources N E T H (50000 * l)
  have hl : (∑ p ∈ P with p.1 ∈ A, π p) ≤ envelope l := by
    have h := marginal_le_envelope N E T H l (D := 1) (by norm_num) hN hE hT hH
      (fun n => ∑ p ∈ P with p.1 = n, π p) (fun n _ => hleft n)
    rw [sum_fiberwise_eq_sum_filter P A (fun p => p.1) π] at h
    simpa only [one_mul] using h
  have hr : (∑ p ∈ P with p.2 ∈ A, π p) ≤ envelope l := by
    have h := marginal_le_envelope N E T H l (D := 1) (by norm_num) hN hE hT hH
      (fun n => ∑ p ∈ P with p.2 = n, π p) (fun n _ => hright n)
    rw [sum_fiberwise_eq_sum_filter P A (fun p => p.2) π] at h
    simpa only [one_mul] using h
  have hu : (∑ p ∈ P with p.1 ∈ A ∨ p.2 ∈ A, π p) ≤
      (∑ p ∈ P with p.1 ∈ A, π p) + (∑ p ∈ P with p.2 ∈ A, π p) := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hn := hπ p hp
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2]
    linarith
  exact hu.trans (by linarith)

theorem uniform_pairing_bad_mass_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ l0 : ℕ, ∀ l : ℕ, l0 ≤ l → ∀ N E T H : ℕ, 0 < N →
      E ≤ 2 ^ l → T ≤ 2 ^ l → H ≤ (l + 1) ^ 3 →
      ∀ P : Finset (ℕ × ℕ), ∀ π : ℕ × ℕ → ℝ,
      (∀ p ∈ P, 0 ≤ π p) →
      (∀ n : ℕ, (∑ p ∈ P with p.1 = n, π p) ≤ 1 / (N : ℝ)) →
      (∀ n : ℕ, (∑ p ∈ P with p.2 = n, π p) ≤ 1 / (N : ℝ)) →
      (∑ p ∈ P with p.1 ∈ dyadicBadSources N E T H (50000 * l) ∨
        p.2 ∈ dyadicBadSources N E T H (50000 * l), π p) < ε := by
  have ht : Tendsto (fun l : ℕ => 2 * envelope l) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul envelope_tendsto
  obtain ⟨l0, hl0⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨l0, ?_⟩
  intro l hl N E T H hN hE hT hH P π hπ hleft hright
  exact (pairing_bad_mass_le_envelope N E T H l hN hE hT hH P π hπ hleft hright).trans_lt
    (hl0 l hl)

end CollatzConjecture.AdaptiveRestartParity
