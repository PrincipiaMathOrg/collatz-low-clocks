import Collatz.Community.Ledger.RowZeroBallotConvolution
import Collatz.Community.Ledger.RowZeroBinomialPoint
import Collatz.Community.Ledger.RowZeroReserveLift
import Mathlib

/-! # All-length rotation lower bound for the literal row-zero count

The indexed-rotation argument and exponential tilt are from Ryan Sandford's
findings note n-d3a749fc5f. The part was delegated by Mali. This proof builds
on the already landed RowZeroCycleRotation, RowZeroBinomialPoint,
RowZeroReserveLift and RowZeroBallotConvolution modules. Two gpt-6.2-sol
collaborators formalized the rotation injection and the local binomial
estimate. The six-endpoint sum and integration are by gpt-6.2-astra.
The conclusion supplies one input to RowZeroBallotBand.inequality_of_tails.
-/

/-! # Indexed rotations for the literal row-zero ballot count

The counting argument in Principia note n-d3a749fc5f by Ryan Sandford.
The rotation bound and invariance under indexed rotations are the landed
`RowZeroCycleRotation.rotation_lower` and `RowZeroCycleRotation.rotated_card`.
The parity realization is the landed `RowZeroReserveLift.realize`.
Here the mandatory prefix is added before injecting into the original count `M`.
-/
namespace CollatzConjecture.RowZeroIndexedRotation

open Finset RowZeroCycleRotation RowZeroBallotConvolution FullHorizonOccupancy
open Classical
set_option autoImplicit false
noncomputable section

/-- Logarithm base two of three. -/
def r : ℝ := Real.log 3 / Real.log 2

private theorem r_gt_one : 1 < r := by
  unfold r
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem alpha_pos : 0 < r - 1 := sub_pos.mpr r_gt_one

private def inc (b : Bool) : ℝ := if b then 1 else -1 / (r - 1)

private theorem mul_inc (b : Bool) :
    (r - 1) * inc b = r * (if b then 1 else 0) - 1 := by
  cases b <;> simp [inc]
  field_simp [alpha_pos.ne']

private def pre {n : ℕ} (w : Fin (n+1) → Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ range j, if w (idx n i) then 1 else 0

private theorem pre_full {n : ℕ} (w : Fin (n+1) → Bool) : pre w (n+1) = ones w := by
  unfold pre ones
  rw [← Fin.sum_univ_eq_sum_range (fun i => if w (idx n i) then (1 : ℕ) else 0) (n + 1)]
  simp only [idx_val, card_filter]

private theorem height_eq {n : ℕ} (w : Fin (n+1) → Bool) (j : ℕ) :
    (r - 1) * (∑ i ∈ range j, inc (w (idx n i))) = r * (pre w j : ℝ) - j := by
  induction j with
  | zero => simp [pre]
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih, mul_inc]
    unfold pre
    rw [sum_range_succ, Nat.cast_add, Nat.cast_succ]
    have e : ((if w (idx n j) then 1 else 0 : ℕ) : ℝ) =
        (if w (idx n j) then 1 else 0) := by cases w (idx n j) <;> norm_num
    rw [e]
    ring

private theorem height_pos {n : ℕ} {w : Fin (n+1) → Bool} (hw : PosWord inc w)
    {j : ℕ} (hj : 0 < j) (hle : j ≤ n+1) : (j : ℝ) < r * pre w j := by
  have h := mul_pos alpha_pos (hw j (mem_Icc.mpr ⟨hj, hle⟩))
  rw [height_eq] at h
  linarith

private theorem two_pow_lt_three_pow {i k : ℕ} (h : (i : ℝ) < r * k) :
    (2 : ℕ)^i < 3^k := by
  have hpow : (2 : ℝ) ^ (i : ℝ) < (2 : ℝ) ^ (r * k) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have e : (2 : ℝ) ^ (r * k) = 3 ^ k := by
    change (2 : ℝ) ^ (Real.logb 2 3 * k) = 3 ^ k
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by norm_num), Real.rpow_natCast]
  rw [Real.rpow_natCast, e] at hpow
  exact_mod_cast hpow

private def posCell (n k : ℕ) : Finset (Fin (n+1) → Bool) :=
  univ.filter (fun w => ones w = k ∧ PosWord inc w)

private theorem good_cell (n k b : ℕ) (hk : k ≤ n+1)
    (hb : (b : ℝ) < (r * k - (n+1 : ℕ)) / (r - 1) + 1) :
    b * (n+1).choose k ≤ (n+1) * (posCell n k).card := by
  have h0 : inc false ≤ 1 := by
    show -1 / (r - 1) ≤ 1
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) alpha_pos.le).trans (by norm_num)
  have hw : (k : ℝ) * inc true + ((n + 1 - k : ℕ) : ℝ) * inc false =
      (r * k - (n + 1 : ℕ)) / (r - 1) := by
    rw [Nat.cast_sub hk]
    simp only [inc, Bool.false_eq_true, ↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [alpha_pos.ne']; ring
  -- Each individual word has an integral number of indexed rotations.
  -- Round before the double count; no rounding of the product is valid here.
  have hsingle (w : Fin (n+1) → Bool) (hwk : ones w = k) :
      b ≤ (univ.filter (fun j : Fin (n+1) => PosWord inc (rot j w))).card := by
    let c := (univ.filter (fun j : Fin (n+1) => PosWord inc (rot j w))).card
    have hx : ∀ i, i < n+1 → inc (w (idx n i)) ≤ 1 := by
      intro i _
      cases w (idx n i)
      · exact h0
      · simp [inc]
    have h := rotation_lower (n+1) (fun i => inc (w (idx n i))) hx
    beta_reduce at h
    rw [word_weight, hwk, hw, good_card] at h
    change (r * k - (n+1 : ℕ)) / (r - 1) ≤ (c : ℝ) at h
    by_contra! hnot
    change c < b at hnot
    have hh : ((c+1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (show c+1 ≤ b by omega)
    push_cast at hh
    linarith
  let W := univ.filter (fun w : Fin (n+1) → Bool => ones w = k)
  have hW : W.card = (n+1).choose k := RowZeroBinomialPoint.card_ones n k
  have sums : ∑ w ∈ W, (univ.filter (fun j : Fin (n+1) => PosWord inc (rot j w))).card =
      (n+1) * (posCell n k).card := by
    have count_indices (w : Fin (n+1) → Bool) :
        (univ.filter (fun j : Fin (n+1) => PosWord inc (rot j w))).card =
          ∑ j, if PosWord inc (rot j w) then 1 else 0 := card_filter _ _
    rw [sum_congr rfl (fun w _ => count_indices w), sum_comm]
    have point (j : Fin (n+1)) :
        (∑ w ∈ W, if PosWord inc (rot j w) then (1 : ℕ) else 0) = (posCell n k).card := by
      have h := rotated_card (c := inc) (k := k) j
      change (univ.filter (fun w : Fin (n+1) → Bool =>
        ones w = k ∧ PosWord inc (rot j w))).card = (posCell n k).card at h
      rw [← h, card_filter]
      unfold W
      rw [sum_filter]
      apply sum_congr rfl
      intro w _
      by_cases a : ones w = k <;> by_cases d : PosWord inc (rot j w) <;> simp [a,d]
    rw [sum_congr rfl (fun j _ => point j), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    b * (n+1).choose k = ∑ _w ∈ W, b := by rw [sum_const, hW, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ W, (univ.filter (fun j : Fin (n+1) => PosWord inc (rot j w))).card := by
      exact sum_le_sum (fun w hw => hsingle w (mem_filter.mp hw).2)
    _ = (n+1) * (posCell n k).card := sums

/-- The six mandatory letters are 111011, followed by the suffix. -/
private def withPrefix {n : ℕ} (w : Fin (n+1) → Bool) (i : ℕ) : Bool :=
  if i < 6 then decide (i ≠ 3) else w (idx n (i-6))

private theorem short_count {n : ℕ} (w : Fin (n+1) → Bool) {i : ℕ} (hi : i ≤ 6) :
    RowZeroReserveLift.cnt (withPrefix w) i =
      RowZeroReserveLift.cnt (fun j => decide (j ≠ 3)) i := by
  apply sum_congr rfl
  intro j hj
  have h : j < 6 := lt_of_lt_of_le (mem_range.mp hj) hi
  simp [withPrefix, h]

private theorem short_test :
    ∀ i ≤ 6, 0 < i →
      let k := RowZeroReserveLift.cnt (fun j => decide (j ≠ 3)) i
      (2 : ℕ)^i < 3^k ∧ k = i - if 4 ≤ i then 1 else 0 := by decide

private theorem prefix_six :
    RowZeroReserveLift.cnt (fun j => decide (j ≠ 3)) 6 = 5 := by decide

private theorem long_count {n : ℕ} (w : Fin (n+1) → Bool) (j : ℕ) :
    RowZeroReserveLift.cnt (withPrefix w) (6 + j) = 5 + pre w j := by
  unfold RowZeroReserveLift.cnt
  rw [sum_range_add]
  change RowZeroReserveLift.cnt (withPrefix w) 6 + _ = _
  rw [short_count w le_rfl, prefix_six]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [withPrefix, show ¬6+i<6 by omega, show 6+i-6=i by omega]

private theorem long_test {n : ℕ} {w : Fin (n+1) → Bool} (hw : PosWord inc w)
    {j : ℕ} (h0 : 0 < j) (hj : j ≤ n+1) :
    (2 : ℕ)^(6+j) < 3^(5 + pre w j) := by
  have hs : (2 : ℕ)^j < 3^(pre w j) := two_pow_lt_three_pow (height_pos hw h0 hj)
  rw [pow_add, pow_add]
  have hmul := Nat.mul_lt_mul_of_pos_left hs (by norm_num : 0 < (2 : ℕ)^6)
  have hprefix : (2 : ℕ)^6 ≤ 3^5 := by norm_num
  exact hmul.trans_le (Nat.mul_le_mul_right _ hprefix)

/-- A choice of shell representative whose prefix odd counts encode the entire word. -/
private theorem shell_exists {n : ℕ} (w : Fin (n+1) → Bool) :
    ∃ x, x ∈ Ico (2^(n+1+6)) (2^(n+1+6+1)) ∧
      ∀ i ≤ n+1+6, shortcutOddCount i x = RowZeroReserveLift.cnt (withPrefix w) i := by
  obtain ⟨s, hs, hc⟩ := RowZeroReserveLift.realize (withPrefix w) (2^(n+1+6)) 1
    (by decide : Odd (1 : ℕ)) (n+1+6)
  refine ⟨2^(n+1+6)+s, mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · rw [pow_succ (2 : ℕ) (n+1+6)]
    omega
  · simpa only [one_mul] using hc

private def encode {n : ℕ} (w : Fin (n+1) → Bool) : ℕ := (shell_exists w).choose

private theorem encode_spec {n : ℕ} (w : Fin (n+1) → Bool) :
    encode w ∈ Ico (2^(n+1+6)) (2^(n+1+6+1)) ∧
      ∀ i ≤ n+1+6, shortcutOddCount i (encode w) =
        RowZeroReserveLift.cnt (withPrefix w) i := (shell_exists w).choose_spec

private theorem encode_injective (n : ℕ) : Function.Injective (encode (n := n)) := by
  intro v w h
  have hpre (j : ℕ) (hj : j ≤ n+1) : pre v j = pre w j := by
    have hv := (encode_spec v).2 (6+j) (by omega)
    have hw := (encode_spec w).2 (6+j) (by omega)
    rw [h, long_count] at hv
    rw [long_count] at hw
    omega
  funext i
  have h1 := hpre (i.val + 1) i.isLt
  have h2 := hpre i.val (le_of_lt i.isLt)
  simp only [pre, sum_range_succ, idx_val] at h1
  change (∑ j ∈ range i.val, if v (idx n j) then (1 : ℕ) else 0) =
    (∑ j ∈ range i.val, if w (idx n j) then (1 : ℕ) else 0) at h2
  rw [h2] at h1
  cases hv : v i <;> cases hw : w i <;> simp_all

/-- The exact shell counted by the original recurrence, after setting L=N+8. -/
private def payShell (N : ℕ) : Finset ℕ :=
  (Ico (2^(N+6)) (2^(N+6+1))).filter (fun x =>
    (∀ i, 0 < i → i ≤ N+6 → 2^i < 3^(shortcutOddCount i x) ∧
      (i ≤ 6 → shortcutOddCount i x = i - if 4 ≤ i then 1 else 0)) ∧
      2^(N+11) ≤ 3^(shortcutOddCount (N+6) x))

private theorem payShell_card (N : ℕ) : (payShell N).card = M (N+8) := by
  have h := (counts_eq_cards 0 (N+8)).2.2
  rw [show N+8-2=N+6 by omega, show N+8+3=N+11 by omega] at h
  exact h.symm

private theorem encode_mem_payShell {n : ℕ} {w : Fin (n+1) → Bool}
    (hw : PosWord inc w) (hend : 2^(n+1+11) ≤ 3^(ones w+5)) :
    encode w ∈ payShell (n+1) := by
  have ⟨hmem, hc⟩ := encode_spec w
  unfold payShell
  apply mem_filter.mpr
  refine ⟨hmem, ?_, ?_⟩
  · intro i hi hie
    rw [hc i hie]
    by_cases hil : i ≤ 6
    · rw [short_count w hil]
      exact ⟨(short_test i hil hi).1, fun _ => (short_test i hil hi).2⟩
    · have he : i = 6+(i-6) := by omega
      constructor
      · rw [he, long_count]
        exact long_test hw (by omega) (by omega)
      · omega
  · rw [hc _ le_rfl, show n+1+6=6+(n+1) by omega, long_count, pre_full, add_comm 5]
    exact hend

private def goodWords (n : ℕ) (ends : Finset ℕ) : Finset (Fin (n+1) → Bool) :=
  univ.filter (fun w => ones w ∈ ends ∧ PosWord inc w)

private theorem sum_cells (n : ℕ) (ends : Finset ℕ) :
    ∑ k ∈ ends, (posCell n k).card = (goodWords n ends).card := by
  have hm : Set.MapsTo ones (goodWords n ends : Set (Fin (n+1) → Bool)) (ends : Set ℕ) := by
    intro w hw
    have hw' : w ∈ univ.filter (fun w => ones w ∈ ends ∧ PosWord inc w) := hw
    exact (mem_filter.mp hw').2.1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro k hk
  congr 1
  ext w
  simp only [posCell, goodWords, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, hp⟩
    exact ⟨⟨by simpa only [e] using hk, hp⟩, e⟩
  · rintro ⟨⟨_, hp⟩, e⟩
    exact ⟨e, hp⟩

/-- Integer-index rotation estimate. Every endpoint pays the precise terminal offset
`N+11` after the prefix's five ones, and the literal six gate tests are preserved. -/
theorem indexed_rotation_lower (N : ℕ) (hN : 0 < N) (ends : Finset ℕ) (b : ℕ → ℕ)
    (hk : ∀ k ∈ ends, k ≤ N) (hend : ∀ k ∈ ends, 2^(N+11) ≤ 3^(k+5))
    (hb : ∀ k ∈ ends, (b k : ℝ) < (r * k - N) / (r - 1) + 1) :
    ∑ k ∈ ends, b k * N.choose k ≤ N * M (N+8) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hcard : (goodWords n ends).card ≤ (payShell (n+1)).card := by
    apply card_le_card_of_injOn (encode : (Fin (n+1) → Bool) → ℕ)
    · intro w hw
      have hw' : w ∈ univ.filter (fun w => ones w ∈ ends ∧ PosWord inc w) := hw
      have h := (mem_filter.mp hw').2
      exact encode_mem_payShell h.2 (hend _ h.1)
    · intro v _ w _ he
      exact encode_injective n he
  calc
    _ ≤ ∑ k ∈ ends, (n+1) * (posCell n k).card :=
      sum_le_sum (fun k h => good_cell n k (b k) (hk k h) (hb k h))
    _ = (n+1) * (goodWords n ends).card := by rw [← mul_sum, sum_cells]
    _ ≤ (n+1) * M (n+1+8) := by rw [← payShell_card]; exact Nat.mul_le_mul_left _ hcard

#print axioms indexed_rotation_lower

end
end CollatzConjecture.RowZeroIndexedRotation

namespace CollatzConjecture.RowZeroBallotLowerM

open Real RowZeroBinomialPoint

/-- A fixed-index upper bound suffices because both factorials are far from zero. -/
private theorem stirling_upper_near (n : ℕ) (hn : 32 ≤ n) :
    (n.factorial : ℝ) ≤ (2518 / 1000) * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  have h32 : Stirling.stirlingSeq 32 ≤ 89 / 50 := by
    have he : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he0 := Real.exp_pos 1
    have hpow := pow_le_pow_left₀ he0.le he.le 32
    unfold Stirling.stirlingSeq
    norm_num only [Nat.cast_ofNat]
    rw [div_le_iff₀ (by positivity), div_pow]
    rw [show (89 / 50 : ℝ) * (8 * (32 ^ (32 : ℕ) / Real.exp 1 ^ (32 : ℕ))) =
      ((89 / 50) * 8 * 32 ^ (32 : ℕ)) / Real.exp 1 ^ (32 : ℕ) by ring]
    rw [le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial] at hpow ⊢
    linarith
  have hs := Stirling.stirlingSeq'_antitone (show 31 ≤ n - 1 by omega)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega] at hs
  have h := hs.trans h32
  unfold Stirling.stirlingSeq at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hs2 : √(2 : ℝ) ≤ 14145 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc (n.factorial : ℝ)
      ≤ 89 / 50 * (√2 * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := h
    _ = (89 / 50 * √2) * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
    _ ≤ (2518 / 1000) * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2518 / 1000) * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by ring

set_option maxHeartbeats 4000000 in
/-- Lower bound for the tilted binomial mass at each selected terminal weight. -/
theorem binomial_atom (m k : ℕ) (hm : 2993 ≤ m)
    (hk : |(k : ℝ) - m * (Real.log 2 / Real.log 3)| ≤ 8) :
    (74 / 100 : ℝ) / √(m : ℝ) ≤
      (Nat.choose m k : ℝ) * (Real.log 2 / Real.log 3) ^ k *
        (1 - Real.log 2 / Real.log 3) ^ (m - k) := by
  obtain ⟨hp1, hp2⟩ := p_bounds
  set p := Real.log 2 / Real.log 3 with hpdef
  have hpq := pq_bound p hp1 hp2
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hm0 : (2993 : ℝ) ≤ m := by exact_mod_cast hm
  have hab := abs_le.mp hk
  have hmp1 : 6309 / 10000 * (m : ℝ) ≤ m * p := by nlinarith
  have hmp2 : (m : ℝ) * p ≤ 631 / 1000 * m := by nlinarith
  have hklo : (628 / 1000 : ℝ) * m ≤ k := by nlinarith
  have hk32 : (32 : ℝ) ≤ k := by nlinarith
  have hj32 : (32 : ℝ) ≤ m - k := by nlinarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hklt : (k : ℝ) < m := by linarith
  have hk0 : 32 ≤ k := by exact_mod_cast hk32
  have hkm : k < m := by exact_mod_cast hklt
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  have hj0 : 32 ≤ j := by push_cast at hj32; exact_mod_cast (show (32 : ℝ) ≤ j by linarith)
  rw [Nat.add_sub_cancel_left]
  push_cast at hab hm0 hklo ⊢
  have hK : (0 : ℝ) < k := hkpos
  have hJ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hK
  have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hJ
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM : (0 : ℝ) < (k : ℝ) + j := by linarith
  -- factorial identity and Stirling bounds
  have hchoose : (Nat.choose (k + j) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((k + j).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hL := stirling_lower (k + j) (by omega)
  push_cast at hL
  have hUk := stirling_upper_near k hk0
  have hUj := stirling_upper_near j hj0
  have hUkpos : 0 < (2518 / 1000) * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
    mul_pos (mul_pos (by norm_num) hsk) (pow_pos (div_pos hK he) k)
  have hUjpos : 0 < (2518 / 1000) * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j :=
    mul_pos (mul_pos (by norm_num) hsj) (pow_pos (div_pos hJ he) j)
  -- the main product
  set B : ℝ := √π * √(2 * ((k : ℝ) + j)) / ((2518 / 1000) ^ 2 * (√(k : ℝ) * √(j : ℝ)))
    with hBdef
  set A : ℝ := (((k : ℝ) + j) * p / k) ^ k * (((k : ℝ) + j) * (1 - p) / j) ^ j with hAdef
  have hiden : B * A * (((2518 / 1000) * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      ((2518 / 1000) * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) =
      √π * √(2 * ((k : ℝ) + j)) * (((k : ℝ) + j) / Real.exp 1) ^ (k + j) * p ^ k *
        (1 - p) ^ j := by
    have h1 : √(k : ℝ) ≠ 0 := ne_of_gt hsk
    have h2 : √(j : ℝ) ≠ 0 := ne_of_gt hsj
    have h3 : (k : ℝ) ≠ 0 := ne_of_gt hK
    have h4 : (j : ℝ) ≠ 0 := ne_of_gt hJ
    have h5 : Real.exp 1 ≠ 0 := ne_of_gt he
    rw [hBdef, hAdef]
    simp only [div_pow, mul_pow, pow_add]
    field_simp
  have hcp : 0 ≤ (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k)) (pow_nonneg hq.le j)
  have hX : B * A * (((2518 / 1000) * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      ((2518 / 1000) * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) ≤
      (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j *
      (((2518 / 1000) * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      ((2518 / 1000) * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) := by
    rw [hiden]
    calc √π * √(2 * ((k : ℝ) + j)) * (((k : ℝ) + j) / Real.exp 1) ^ (k + j) * p ^ k *
          (1 - p) ^ j
        ≤ ((k + j).factorial : ℝ) * p ^ k * (1 - p) ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (pow_nonneg hp0.le k))
            (pow_nonneg hq.le j)
      _ = (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j *
          ((k.factorial : ℝ) * (j.factorial : ℝ)) := by rw [← hchoose]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hUk hUj (by positivity) hUkpos.le) hcp
  have hBA : B * A ≤ (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j :=
    le_of_mul_le_mul_right hX (mul_pos hUkpos hUjpos)
  -- the exponential factor
  have hA1 := pow_ge_exp (a := ((k : ℝ) + j) * p) (b := (k : ℝ)) (mul_pos hM hp0) hK k
  have hA2 := pow_ge_exp (a := ((k : ℝ) + j) * (1 - p)) (b := (j : ℝ)) (mul_pos hM hq) hJ j
  have hE : (k : ℝ) * (1 - k / (((k : ℝ) + j) * p)) + j * (1 - j / (((k : ℝ) + j) * (1 - p))) =
      -(((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 / (((k : ℝ) + j) * p * (1 - p))) := by
    have h3 : ((k : ℝ) + j) * p ≠ 0 := ne_of_gt (mul_pos hM hp0)
    have h4 : ((k : ℝ) + j) * (1 - p) ≠ 0 := ne_of_gt (mul_pos hM hq)
    have h5 : ((k : ℝ) + j) * p * (1 - p) ≠ 0 := ne_of_gt (mul_pos (mul_pos hM hp0) hq)
    field_simp
    ring
  have hEb : -(92 / 1000 : ℝ) ≤ -(((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 / (((k : ℝ) + j) * p * (1 - p))) := by
    have hsq : ((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 ≤ (8 : ℝ) ^ 2 := sq_le_sq' hab.1 hab.2
    have hden : 0 < ((k : ℝ) + j) * p * (1 - p) := mul_pos (mul_pos hM hp0) hq
    rw [neg_le_neg_iff, div_le_iff₀ hden]
    have hmpq : ((k : ℝ) + j) * (2327 / 10000) ≤ ((k : ℝ) + j) * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_left hpq hM.le
    nlinarith
  have hAge : (908 / 1000 : ℝ) ≤ A := by
    set E := (k : ℝ) * (1 - k / (((k : ℝ) + j) * p)) + j * (1 - j / (((k : ℝ) + j) * (1 - p)))
      with hEdef
    have hE1 : -(92 / 1000 : ℝ) ≤ E := by rw [hE]; exact hEb
    calc (908 / 1000 : ℝ) ≤ E + 1 := by linarith
      _ ≤ Real.exp E := Real.add_one_le_exp E
      _ = Real.exp ((k : ℝ) * (1 - k / (((k : ℝ) + j) * p))) *
          Real.exp ((j : ℝ) * (1 - j / (((k : ℝ) + j) * (1 - p)))) := by
          rw [hEdef, Real.exp_add]
      _ ≤ A := by
          rw [hAdef]
          exact mul_le_mul hA1 hA2 (Real.exp_pos _).le
            (pow_nonneg (div_pos (mul_pos hM hp0) hK).le k)
  have hB0 : 0 ≤ B := by
    rw [hBdef]; positivity
  -- The selected weights stay on the right of 0.628 m.
  have hfinal : (74 / 100 : ℝ) / √((k : ℝ) + j) ≤ B * (908 / 1000) := by
    have hsm : √(2 * ((k : ℝ) + j)) = √2 * √((k : ℝ) + j) :=
      Real.sqrt_mul (by norm_num) _
    have hmm : √((k : ℝ) + j) * √((k : ℝ) + j) = (k : ℝ) + j := Real.mul_self_sqrt hM.le
    have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hK.le
    have hjj : √(j : ℝ) ^ 2 = j := Real.sq_sqrt hJ.le
    have hmul : (k : ℝ) * j ≤ (484 / 1000 * ((k : ℝ) + j)) ^ 2 := by
      have ha : 0 ≤ (k : ℝ) - 628 / 1000 * ((k : ℝ) + j) := by linarith
      have hb : 0 ≤ (k : ℝ) - 372 / 1000 * ((k : ℝ) + j) := by linarith
      nlinarith only [mul_nonneg ha hb, sq_nonneg ((k : ℝ) + j)]
    have hkj : √(k : ℝ) * √(j : ℝ) ≤ 484 / 1000 * ((k : ℝ) + j) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hkk, hjj]
      exact hmul
    have hpi : (177 / 100 : ℝ) ≤ √π := by
      rw [Real.le_sqrt' (by norm_num)]
      nlinarith [Real.pi_gt_d2]
    have hs2 : (1414 / 1000 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num
    have hc := mul_le_mul hpi hs2 (by norm_num) (by positivity)
    have hcm := mul_le_mul_of_nonneg_right hc hM.le
    have hd := mul_le_mul_of_nonneg_left hkj
      (show 0 ≤ (2518 / 1000 : ℝ) ^ 2 * (74 / 100) by positivity)
    rw [hBdef, show √π * √(2 * ((k : ℝ) + j)) / ((2518 / 1000) ^ 2 *
        (√(k : ℝ) * √(j : ℝ))) * (908 / 1000) =
        (908 / 1000 * √π * √(2 * ((k : ℝ) + j))) /
          ((2518 / 1000) ^ 2 * (√(k : ℝ) * √(j : ℝ))) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity), hsm]
    have hr : 908 / 1000 * √π * (√2 * √((k : ℝ) + j)) * √((k : ℝ) + j) =
        908 / 1000 * (√π * √2) * ((k : ℝ) + j) := by
      calc _ = (908 / 1000) * (√π * √2) * (√((k : ℝ) + j) * √((k : ℝ) + j)) := by ring
           _ = _ := by rw [hmm]
    rw [hr]
    nlinarith only [hcm, hd, hM]
  calc (74 / 100 : ℝ) / √((k : ℝ) + j) ≤ B * (908 / 1000) := hfinal
    _ ≤ B * A := mul_le_mul_of_nonneg_left hAge hB0
    _ ≤ _ := hBA

#print axioms binomial_atom

end CollatzConjecture.RowZeroBallotLowerM

namespace CollatzConjecture.RowZeroRotationLower
open Finset Real
noncomputable section

private def prob : ℝ := log 2 / log 3
private def slope : ℝ := log 3 / log 2
private def alpha := slope - 1

/-- Exponential scale of the tilted row-zero walk. -/
def ballotRho : ℝ := prob ^ (-prob) * (1-prob) ^ (-(1-prob))

private theorem constants :
    15849/10000 < slope ∧ slope < 159/100 ∧ 63/100 < prob ∧ prob < 631/1000 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have c := log_three_gt_d9
  have d := log_three_lt_d9
  norm_num at a b c d
  unfold slope prob
  constructor
  · rw [lt_div_iff₀ h2]; linarith
  constructor
  · rw [div_lt_iff₀ h2]; linarith
  constructor
  · rw [lt_div_iff₀ h3]; linarith
  · rw [div_lt_iff₀ h3]; linarith

private theorem reciprocal : slope * prob = 1 := by
  unfold slope prob
  field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ)<2)),
    ne_of_gt (log_pos (by norm_num : (1:ℝ)<3))]

private theorem alphas : (5849/10000 : ℝ) < alpha ∧ alpha < 1 ∧ alpha = (1-prob)/prob := by
  have ⟨a,b,c,_⟩ := constants
  dsimp [alpha]
  refine ⟨by linarith, by linarith, (eq_div_iff (by linarith)).mpr ?_⟩
  nlinarith [reciprocal]

private theorem rho_pos : 0 < ballotRho := by
  have ⟨_,_,a,b⟩ := constants
  exact mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)

/-- The conversion to unweighted cardinality is exact at every endpoint. -/
private theorem tilt {N k : ℕ} (hk : k ≤ N) :
    (prob^k * (1-prob)^(N-k)) * (ballotRho^N * alpha^((k:ℝ)-N*prob)) = 1 := by
  have ⟨_,_,a,b⟩ := constants
  have hp : 0 < prob := by linarith
  have hq : 0 < 1-prob := by linarith
  have ha : 0 < alpha := by linarith [alphas.1]
  have hr := rho_pos
  have hprod : 0 < (prob^k * (1-prob)^(N-k)) * (ballotRho^N * alpha^((k:ℝ)-N*prob)) := by positivity
  suffices hl : log ((prob^k * (1-prob)^(N-k)) * (ballotRho^N * alpha^((k:ℝ)-N*prob))) = log 1 from
    Real.strictMonoOn_log.injOn hprod (by norm_num : 0 < (1:ℝ)) hl
  rw [Real.log_one]
  have pk := pow_pos hp k
  have qj := pow_pos hq (N-k)
  have rn := pow_pos hr N
  have ad := rpow_pos_of_pos ha ((k:ℝ)-N*prob)
  rw [log_mul (mul_pos pk qj).ne' (mul_pos rn ad).ne', log_mul pk.ne' qj.ne',
    log_mul rn.ne' ad.ne', log_pow, log_pow, log_pow, log_rpow ha]
  rw [show log ballotRho = -prob*log prob + (-(1-prob))*log (1-prob) by
    unfold ballotRho
    rw [Real.log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos hq _).ne',
      log_rpow hp, log_rpow hq], alphas.2.2, log_div hq.ne' hp.ne', Nat.cast_sub hk]
  ring

private def first (N : ℕ) : ℕ := ⌈((N:ℝ)+11)*prob⌉₊ - 5

private theorem first_bounds (N : ℕ) (hN : 2993 ≤ N) :
    19/10 < (first N:ℝ)-N*prob ∧ (first N:ℝ)-N*prob < 3 ∧
    ((N:ℝ)+11)*prob ≤ first N+5 := by
  have ⟨_,_,p0,p1⟩ := constants
  have n0 : (2993:ℝ) ≤ N := by exact_mod_cast hN
  let v := ((N:ℝ)+11)*prob
  have hv : 5 ≤ v := by dsimp [v]; nlinarith [mul_nonneg (by linarith : 0≤(N:ℝ)-2993) (by linarith : 0≤prob)]
  have lo := Nat.le_ceil v
  have hi := Nat.ceil_lt_add_one (by linarith : 0 ≤ v)
  have hf : 5 ≤ ⌈v⌉₊ := by exact_mod_cast (hv.trans lo)
  have he : (first N:ℝ) = (⌈v⌉₊:ℝ)-5 := by
    unfold first
    rw [Nat.cast_sub hf]; norm_num
  rw [he]
  dsimp [v] at lo hi
  constructor
  · linarith
  constructor <;> linarith

private theorem endpoint {N i : ℕ} (hN : 2993 ≤ N) (hi : i < 6) :
    first N+i ≤ N ∧ |((first N+i:ℕ):ℝ)-N*prob| ≤ 8 ∧
    2^(N+11) ≤ 3^(first N+i+5) := by
  obtain ⟨lo,up,h⟩ := first_bounds N hN
  have pn := constants.2.2.2
  have hn : (2993:ℝ) ≤ N := by exact_mod_cast hN
  have ic : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
  have il : 0 ≤ (i:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left pn.le (show (0:ℝ) ≤ N by positivity)
  have hk : (first N:ℝ)+i ≤ N := by linarith
  refine ⟨by exact_mod_cast hk, ?_, ?_⟩
  · rw [Nat.cast_add, abs_le]; constructor <;> linarith
  · suffices v : (2:ℝ)^(N+11) ≤ (3:ℝ)^(first N+i+5) by exact_mod_cast v
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have h3 : 0 < log 3 := log_pos (by norm_num)
    have h2 : (N+11:ℝ)*log 2 ≤ (first N+5:ℝ)*log 3 := by
      unfold prob at h
      rw [← mul_div_assoc, div_le_iff₀ h3] at h
      exact h
    nlinarith [mul_nonneg il h3.le]

private def goodBase (N : ℕ) : ℕ := if (first N:ℝ)-N*prob ≤ 5/2 then 6 else 7
private def coeff (N : ℕ) : ℝ := if (first N:ℝ)-N*prob ≤ 5/2 then 1/4 else 1/5

private theorem turns {N i : ℕ} (hN : 2993 ≤ N) :
    ((goodBase N+2*i:ℕ):ℝ) < (slope*(first N+i:ℕ) - N)/(slope-1) + 1 := by
  have ⟨lo,_,_⟩ := first_bounds N hN
  have ⟨r0,r1,_,_⟩ := constants
  have hr : 0 < slope-1 := by linarith
  have it : 0 ≤ (i:ℝ) := by positivity
  have cancel : slope*((N:ℝ)*prob) = N := by linear_combination (N:ℝ)*reciprocal
  have m := mul_lt_mul_of_pos_left lo (by linarith : 0 < slope)
  have slopei := mul_nonneg it (show 0 ≤ 2-slope by linarith)
  unfold goodBase
  split
  · push_cast
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hr]
    nlinarith
  · rename_i h
    push_cast
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hr]
    have m2 := mul_lt_mul_of_pos_left (lt_of_not_ge h) (by linarith : 0<slope)
    nlinarith

private theorem weight (N i : ℕ) (hN : 2993 ≤ N) :
    coeff N * (29/50:ℝ)^i ≤ alpha^(((first N+i:ℕ):ℝ)-N*prob) := by
  have ⟨a,b,_⟩ := alphas
  have ha : 0 < alpha := by linarith
  have up := (first_bounds N hN).2.1
  have tail : (29/50:ℝ)^i ≤ alpha^i := pow_le_pow_left₀ (by norm_num) (by linarith) i
  have base : coeff N ≤ alpha^((first N:ℝ)-N*prob) := by
    unfold coeff
    split
    · rename_i h
      apply le_trans _ (rpow_le_rpow_of_exponent_ge ha b.le h)
      have hsq : (alpha^((5:ℝ)/2))^2 = alpha^5 := by
        rw [← rpow_natCast, ← rpow_mul ha.le]
        norm_num
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5849/10000) a.le 5
      have pos := rpow_pos_of_pos ha ((5:ℝ)/2)
      nlinarith only [hsq, hpow, pos]
    · apply le_trans _ (rpow_le_rpow_of_exponent_ge ha b.le up.le)
      rw [show (3:ℝ) = (3:ℕ) by norm_num, rpow_natCast]
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5849/10000) a.le 3
      norm_num at hpow ⊢
      linarith
  have hc : 0≤coeff N := by unfold coeff; split <;> norm_num
  rw [Nat.cast_add, show (first N:ℝ)+i-N*prob = ((first N:ℝ)-N*prob)+i by ring,
    rpow_add ha, rpow_natCast]
  exact mul_le_mul base tail (by positivity) (rpow_pos_of_pos ha _).le


/-- The six endpoint contributions after removing their common factor. -/
private theorem sumSix (N : ℕ) :
    31/10 ≤ ∑ i ∈ range 6, ((goodBase N+2*i:ℕ):ℝ)*(74/100)*coeff N*(29/50)^i := by
  by_cases h : (first N:ℝ)-N*prob ≤ 5/2
  · norm_num [goodBase, coeff, h, sum_range_succ]
  · norm_num [goodBase, coeff, h, sum_range_succ]

/-- Converts the exact indexed-rotation and one-atom inequalities to the
lower bound at all six admissible endpoint weights. -/
private theorem assemble (M : ℕ → ℕ) (N : ℕ) (hN : 2993 ≤ N)
    (atom : ∀ k : ℕ, |(k:ℝ)-N*prob| ≤ 8 →
      (74/100:ℝ)/√(N:ℝ) ≤ (N.choose k:ℝ)*prob^k*(1-prob)^(N-k))
    (rot : ∀ (ends : Finset ℕ) (b : ℕ → ℕ),
      (∀ k ∈ ends, k ≤ N) → (∀ k ∈ ends, 2^(N+11) ≤ 3^(k+5)) →
      (∀ k ∈ ends, (b k:ℝ) < (slope*k-N)/(slope-1)+1) →
      ∑ k ∈ ends, b k * N.choose k ≤ N * M (N+8)) :
    (31/10:ℝ)*ballotRho^N*(1/((N:ℝ)*√(N:ℝ))) ≤ M (N+8) := by
  classical
  let ends := (range 6).image (fun i => first N+i)
  let b := fun k : ℕ => goodBase N + 2*(k-first N)
  have hrot := rot ends b (by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (endpoint hN (mem_range.mp hi)).1) (by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (endpoint hN (mem_range.mp hi)).2.2) (by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    simpa [b] using turns (i:=i) hN)
  change ∑ k ∈ (range 6).image (fun i => first N+i), b k * N.choose k ≤ _ at hrot
  rw [sum_image (by intro i _ j _ h; exact Nat.add_left_cancel h)] at hrot
  simp only [b,Nat.add_sub_cancel_left] at hrot
  have rrot : ∑ i ∈ range 6, ((goodBase N+2*i:ℕ):ℝ)*(N.choose (first N+i):ℝ) ≤
      (N:ℝ)*M (N+8) := by exact_mod_cast hrot
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := Real.sqrt_pos.mpr hn
  have hr : 0 < ballotRho^N := pow_pos rho_pos _
  have hpnt (i : ℕ) (hi : i < 6) :
      (74/100:ℝ)/√(N:ℝ)*ballotRho^N*(coeff N*(29/50)^i) ≤ (N.choose (first N+i):ℝ) := by
    let k := first N+i
    obtain ⟨hk,hdev,_⟩ := endpoint hN hi
    have ha : 0 < alpha := by linarith [alphas.1]
    have sc : 0 ≤ ballotRho^N * alpha^((k:ℝ)-N*prob) := by positivity
    calc
      _ ≤ (74/100:ℝ)/√(N:ℝ)*ballotRho^N*alpha^((k:ℝ)-N*prob) :=
        mul_le_mul_of_nonneg_left (weight N i hN) (by positivity)
      _ = ((74/100:ℝ)/√(N:ℝ))*(ballotRho^N*alpha^((k:ℝ)-N*prob)) := by ring
      _ ≤ ((N.choose k:ℝ)*prob^k*(1-prob)^(N-k))*(ballotRho^N*alpha^((k:ℝ)-N*prob)) :=
        mul_le_mul_of_nonneg_right (atom k hdev) sc
      _ = (N.choose k:ℝ) := by
        calc
          _ = (N.choose k:ℝ)*((prob^k*(1-prob)^(N-k))*(ballotRho^N*alpha^((k:ℝ)-N*prob))) := by ring
          _ = _ := by rw [tilt hk, mul_one]
  have total : (31/10:ℝ)*(ballotRho^N/√(N:ℝ)) ≤ (N:ℝ)*M (N+8) := by
    calc
      _ ≤ (∑ i ∈ range 6, ((goodBase N+2*i:ℕ):ℝ)*(74/100)*coeff N*(29/50)^i)*(ballotRho^N/√(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (sumSix N) (by positivity)
      _ = ∑ i ∈ range 6, ((goodBase N+2*i:ℕ):ℝ)*((74/100)/√(N:ℝ)*ballotRho^N*(coeff N*(29/50)^i)) := by
        rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpnt i (mem_range.mp hi)) (by positivity))).trans rrot
  calc
    _ = ((31/10:ℝ)*(ballotRho^N/√(N:ℝ)))/N := by ring
    _ ≤ _ := (div_le_iff₀ hn).mpr (by simpa only [mul_comm (M (N+8):ℝ)] using total)


/-- The same entropy scale as the row-zero ballot paper. -/
theorem ballotRho_eq :
    ballotRho =
      (Real.log 2 / Real.log 3) ^ (-(Real.log 2 / Real.log 3)) *
      (1-Real.log 2 / Real.log 3) ^ (-(1-Real.log 2 / Real.log 3)) := rfl

/-- The lowerM input of RowZeroBallotBand.inequality_of_tails, at its literal
M, horizon and rate. This supplies no Step instance on Residual4. -/
theorem lowerM (L : ℕ) (hL : 3000 < L) :
    (31/10:ℝ)*ballotRho^(L-8)*RowZeroBallotConvolution.rate ((L-8:ℕ):ℝ) ≤
      (RowZeroBallotConvolution.M L:ℝ) := by
  have hN : 2993 ≤ L-8 := by omega
  have hn : 0 < L-8 := by omega
  have hh := assemble RowZeroBallotConvolution.M (L-8) hN
    (fun k hk => RowZeroBallotLowerM.binomial_atom _ k hN hk)
    (fun ends b h1 h2 h3 => RowZeroIndexedRotation.indexed_rotation_lower _ hn ends b h1 h2 h3)
  rwa [show L-8+8=L by omega] at hh

#print axioms lowerM

end
end CollatzConjecture.RowZeroRotationLower
