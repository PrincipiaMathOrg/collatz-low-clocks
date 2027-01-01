import Collatz.Community.Ledger.FewEvenBlockRecursion

/-!
# Parity repeats force a large start: the repeat lemma and Theorem C of spread-even §3

(As corrected by its erratum and critic-370.) `T = Td 1` (`x/2`, `(3x+1)/2`) on integers
`x ≥ 0`; `pw 1 x L` is the parity word (`true` = odd letter); `oc t x` = number of odd letters
among the first `t`. Write `α = log₂ 3`.

* `growth`: `2^{oc t x}·(T^t x + 1) ≤ 3^{oc t x}·(x + 1)` for `x ≥ 0`
  (odd step `u ↦ 3u/2` exactly, even step `u ↦ (u+1)/2 ≤ u`, `u = y + 1`).
* `cong_of_pw_eq` (Terras): equal first `L` parities ⇒ `y ≡ y' [ZMOD 2^L]`;
  `two_pow_le_max`: if moreover `y ≠ y'`, `y, y' ≥ 0`, then `2^L ≤ max y y'`.
* `repeat_floor` (repeat lemma): `s ≤ s'`, `pw (T^s x) L = pw (T^{s'} x) L`,
  `T^s x ≠ T^{s'} x` ⇒ `2^{oc s' x}·(2^L + 1) ≤ 3^{oc s' x}·(x + 1)`;
  `log_form`: hence `L − (α − 1)·oc s' x < log₂(x + 1)`.
* `exists_repeat`, `thmC` (Theorem C, pigeonhole on factors of the prefix `pw 1 x N`):
  fewer distinct length-`L` factors at positions `0..M` than positions (`M + L ≤ N`) and
  `x, …, T^M x` distinct ⇒ `2^{oc M x}(2^L+1) ≤ 3^{oc M x}(x+1)` and `2^M(2^L+1) ≤ 3^M(x+1)`.
  `thmC_complexity`: `nfac (pw 1 x N) L ≤ aL + c`, `aL + c + L ≤ N` ⇒ the same with `M = aL + c`.
* `balanced_floor`: under the named hypothesis `SturmianCount` (balanced words have `≤ L + 1`
  factors of length `L`; standard, not formalised here), for balanced `pw 1 x N`, `N ≥ 1`,
  `L = ⌊(N−1)/2⌋` and `x, …, T^{L+1} x` distinct:
  `2^{L+1}(2^L+1) ≤ 3^{L+1}(x+1)`, the density form with `oc (L+1) x`, and
  `(2 − α)·N < 2·(log₂(x+1) + 1)` (i.e. `N < 4.819·log₂(x+1) + 4.819`).
-/

namespace CollatzConjecture.Ledger.ParityRepeatFloor

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (Td pw pw_length iterate_identity)
open CollatzConjecture.Ledger.BlockTwoCollisions (isCoprime_three_two)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (pw_add)

/-- Number of odd letters among the first `t` letters of the parity word of `x`. -/
def oc (t : ℕ) (x : ℤ) : ℕ := (pw 1 x t).count true

lemma Td_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ Td 1 x := by
  unfold Td; split_ifs <;> omega

lemma iter_nonneg {x : ℤ} (hx : 0 ≤ x) (t : ℕ) : 0 ≤ (Td 1)^[t] x := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (Td_nonneg hx)

lemma oc_succ_even {x : ℤ} (h : x % 2 = 0) (t : ℕ) : oc (t + 1) x = oc t (Td 1 x) := by
  unfold oc; simp [pw, h]

lemma oc_succ_odd {x : ℤ} (h : x % 2 = 1) (t : ℕ) : oc (t + 1) x = oc t (Td 1 x) + 1 := by
  unfold oc; simp [pw, h]

lemma oc_mono {s s' : ℕ} (h : s ≤ s') (x : ℤ) : oc s x ≤ oc s' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold oc; rw [pw_add, List.count_append]; omega

lemma oc_le (t : ℕ) (x : ℤ) : oc t x ≤ t := by
  have := List.count_le_length (a := true) (l := pw 1 x t)
  rwa [pw_length] at this

/-- Raising the exponent of `2^o A ≤ 3^o B` (`B ≥ 0`). -/
lemma lift {o o' : ℕ} (h : o ≤ o') {A B : ℤ} (hB : 0 ≤ B)
    (hAB : 2 ^ o * A ≤ 3 ^ o * B) : 2 ^ o' * A ≤ 3 ^ o' * B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : (2 : ℤ) ^ d ≤ 3 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h2 : (0 : ℤ) ≤ 3 ^ o * B := mul_nonneg (by positivity) hB
  calc (2 : ℤ) ^ (o + d) * A = 2 ^ d * (2 ^ o * A) := by ring
    _ ≤ 2 ^ d * (3 ^ o * B) := mul_le_mul_of_nonneg_left hAB (by positivity)
    _ ≤ 3 ^ d * (3 ^ o * B) := mul_le_mul_of_nonneg_right h1 h2
    _ = 3 ^ (o + d) * B := by ring

/-- Growth: `2^{o(t)}·(T^t x + 1) ≤ 3^{o(t)}·(x + 1)` for `x ≥ 0`. -/
theorem growth (t : ℕ) : ∀ x : ℤ, 0 ≤ x →
    2 ^ oc t x * ((Td 1)^[t] x + 1) ≤ 3 ^ oc t x * (x + 1) := by
  induction t with
  | zero => intro x _; simp [oc, pw]
  | succ t ih =>
    intro x hx
    have h := ih (Td 1 x) (Td_nonneg hx)
    rw [Function.iterate_succ_apply]
    rcases Int.emod_two_eq_zero_or_one x with h2 | h2
    · rw [oc_succ_even h2]
      have hT : Td 1 x + 1 ≤ x + 1 := by unfold Td; simp [h2]; omega
      calc _ ≤ 3 ^ oc t (Td 1 x) * (Td 1 x + 1) := h
        _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
    · rw [oc_succ_odd h2]
      have hT : 2 * (Td 1 x + 1) = 3 * (x + 1) := by unfold Td; simp [h2]; omega
      calc (2 : ℤ) ^ (oc t (Td 1 x) + 1) * ((Td 1)^[t] (Td 1 x) + 1)
          = 2 * (2 ^ oc t (Td 1 x) * ((Td 1)^[t] (Td 1 x) + 1)) := by ring
        _ ≤ 2 * (3 ^ oc t (Td 1 x) * (Td 1 x + 1)) := by linarith
        _ = 3 ^ oc t (Td 1 x) * (2 * (Td 1 x + 1)) := by ring
        _ = 3 ^ (oc t (Td 1 x) + 1) * (x + 1) := by rw [hT]; ring

/-- Terras: equal first `L` parities ⇒ congruent mod `2^L` (any integers). -/
theorem cong_of_pw_eq {L : ℕ} {y y' : ℤ} (h : pw 1 y L = pw 1 y' L) :
    y ≡ y' [ZMOD 2 ^ L] := by
  have i1 := iterate_identity (d := 1) (by norm_num) L y
  have i2 := iterate_identity (d := 1) (by norm_num) L y'
  rw [h] at i1
  have hd : (2 : ℤ) ^ L ∣ (y - y') * 3 ^ (pw 1 y' L).count true :=
    ⟨(Td 1)^[L] y - (Td 1)^[L] y', by linear_combination i2 - i1⟩
  exact (Int.modEq_iff_dvd.2 ((isCoprime_three_two _ L).symm.dvd_of_dvd_mul_right hd)).symm

/-- Distinct nonnegative integers with the same first `L` parities: the larger is `≥ 2^L`. -/
theorem two_pow_le_max {L : ℕ} {y y' : ℤ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hne : y ≠ y')
    (h : pw 1 y L = pw 1 y' L) : (2 : ℤ) ^ L ≤ max y y' := by
  have hd : (2 : ℤ) ^ L ∣ y - y' := (cong_of_pw_eq h).symm.dvd
  have hab : (2 : ℤ) ^ L ≤ |y - y'| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hne)) ((dvd_abs _ _).2 hd)
  rcases le_total y y' with hle | hle
  · rw [max_eq_right hle]; rw [abs_of_nonpos (by linarith)] at hab; linarith
  · rw [max_eq_left hle]; rw [abs_of_nonneg (by linarith)] at hab; linarith

/-- **Repeat lemma.** -/
theorem repeat_floor {x : ℤ} (hx : 0 ≤ x) {s s' L : ℕ} (hss : s ≤ s')
    (hw : pw 1 ((Td 1)^[s] x) L = pw 1 ((Td 1)^[s'] x) L)
    (hne : (Td 1)^[s] x ≠ (Td 1)^[s'] x) :
    2 ^ oc s' x * (2 ^ L + 1) ≤ 3 ^ oc s' x * (x + 1) := by
  have hm := two_pow_le_max (iter_nonneg hx s) (iter_nonneg hx s') hne hw
  have g1 := lift (oc_mono hss x) (by linarith) (growth s x hx)
  have g2 := growth s' x hx
  rcases le_total ((Td 1)^[s] x) ((Td 1)^[s'] x) with hle | hle
  · rw [max_eq_right hle] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) g2
  · rw [max_eq_left hle] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) g1

/-- Real form: `2^o(2^L+1) ≤ 3^o(x+1)` ⇒ `L − (log₂3 − 1)·o < log₂(x+1)`. -/
theorem log_form {x : ℤ} (hx : 0 ≤ x) {o L : ℕ}
    (h : 2 ^ o * (2 ^ L + 1) ≤ 3 ^ o * (x + 1)) :
    (L : ℝ) - (Real.logb 2 3 - 1) * o < Real.logb 2 ((x : ℝ) + 1) := by
  have hxr : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hr : (2 : ℝ) ^ o * (2 ^ L + 1) ≤ 3 ^ o * ((x : ℝ) + 1) := by exact_mod_cast h
  have h' : (2 : ℝ) ^ o * 2 ^ L < 3 ^ o * ((x : ℝ) + 1) := by
    have : (0 : ℝ) < 2 ^ o := by positivity
    nlinarith
  have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h'
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  linarith

/-! ## Factors and Theorem C -/

/-- The factor of length `L` of `w` at position `i`. -/
def fac (w : List Bool) (i L : ℕ) : List Bool := (w.drop i).take L

/-- Number of distinct factors of length `L` of `w` (positions `0, …, |w| − L`). -/
def nfac (w : List Bool) (L : ℕ) : ℕ :=
  ((range (w.length - L + 1)).image (fun i => fac w i L)).card

lemma fac_pw {x : ℤ} {N i L : ℕ} (h : i + L ≤ N) :
    fac (pw 1 x N) i L = pw 1 ((Td 1)^[i] x) L := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold fac
  rw [show i + L + r = i + (L + r) by ring, pw_add, pw_add 1 ((Td 1)^[i] x) L r]
  simp [pw_length]

/-- Pigeonhole: fewer distinct factors at positions `0..M` than positions ⇒ a repeat. -/
theorem exists_repeat (w : List Bool) (L M : ℕ)
    (h : ((range (M + 1)).image (fun i => fac w i L)).card ≤ M) :
    ∃ s s', s < s' ∧ s' ≤ M ∧ fac w s L = fac w s' L := by
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M + 1)) (t := (range (M + 1)).image (fun i => fac w i L))
    (by rw [card_range]; omega) (fun i hi => mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hi)))
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨i, j, hl, by omega, heq⟩
  · exact ⟨j, i, hl, by omega, heq.symm⟩

/-- **Theorem C** (pigeonhole form). -/
theorem thmC {x : ℤ} (hx : 0 ≤ x) {N L M : ℕ} (hML : M + L ≤ N)
    (hcard : ((range (M + 1)).image (fun i => fac (pw 1 x N) i L)).card ≤ M)
    (hdist : ∀ i j, i ≤ M → j ≤ M → (Td 1)^[i] x = (Td 1)^[j] x → i = j) :
    2 ^ oc M x * (2 ^ L + 1) ≤ 3 ^ oc M x * (x + 1) ∧
      2 ^ M * (2 ^ L + 1) ≤ 3 ^ M * (x + 1) := by
  obtain ⟨s, s', hss, hs'M, heq⟩ := exists_repeat _ L M hcard
  rw [fac_pw (by omega), fac_pw (by omega)] at heq
  have hne : (Td 1)^[s] x ≠ (Td 1)^[s'] x := fun e => by
    have := hdist s s' (by omega) hs'M e; omega
  have h1 := repeat_floor hx hss.le heq hne
  have hx1 : (0 : ℤ) ≤ x + 1 := by linarith
  have h2 := lift (oc_mono hs'M x) hx1 h1
  exact ⟨h2, lift (oc_le M x) hx1 h2⟩

/-- **Theorem C** (complexity form): at most `aL + c` distinct factors of length `L` in the
prefix `pw 1 x N`, `aL + c + L ≤ N`, and `x, …, T^{aL+c} x` distinct. -/
theorem thmC_complexity {x : ℤ} (hx : 0 ≤ x) {N L a c : ℕ} (hN : a * L + c + L ≤ N)
    (hfac : nfac (pw 1 x N) L ≤ a * L + c)
    (hdist : ∀ i j, i ≤ a * L + c → j ≤ a * L + c → (Td 1)^[i] x = (Td 1)^[j] x → i = j) :
    2 ^ oc (a * L + c) x * (2 ^ L + 1) ≤ 3 ^ oc (a * L + c) x * (x + 1) ∧
      2 ^ (a * L + c) * (2 ^ L + 1) ≤ 3 ^ (a * L + c) * (x + 1) := by
  apply thmC hx hN _ hdist
  refine le_trans (card_le_card (image_subset_image ?_)) hfac
  intro i hi
  rw [mem_range] at hi ⊢
  rw [pw_length]; omega

/-- With `L = ⌊(N − c)/(a + 1)⌋` the length condition `aL + c + L ≤ N` holds. -/
lemma len_cond {N a c : ℕ} (hc : c ≤ N) :
    a * ((N - c) / (a + 1)) + c + (N - c) / (a + 1) ≤ N := by
  have := Nat.div_mul_le_self (N - c) (a + 1)
  have e : a * ((N - c) / (a + 1)) + c + (N - c) / (a + 1) = (N - c) / (a + 1) * (a + 1) + c := by
    ring
  omega

/-! ## Balanced words -/

/-- Balanced: any two factors of the same length differ by at most one in their number of
odd letters. -/
def Balanced (w : List Bool) : Prop :=
  ∀ i j l, i + l ≤ w.length → j + l ≤ w.length →
    (fac w i l).count true ≤ (fac w j l).count true + 1

/-- The standard fact (finite balanced words are factors of Sturmian words, hence have at most
`L + 1` factors of length `L`), taken as a named hypothesis. -/
def SturmianCount : Prop :=
  ∀ w : List Bool, Balanced w → ∀ L, L ≤ w.length → nfac w L ≤ L + 1

lemma logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

/-- **Balanced corollary.** -/
theorem balanced_floor (hS : SturmianCount) {x : ℤ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N)
    (hbal : Balanced (pw 1 x N))
    (hdist : ∀ i j, i ≤ (N - 1) / 2 + 1 → j ≤ (N - 1) / 2 + 1 →
      (Td 1)^[i] x = (Td 1)^[j] x → i = j) :
    2 ^ oc ((N - 1) / 2 + 1) x * (2 ^ ((N - 1) / 2) + 1) ≤
        3 ^ oc ((N - 1) / 2 + 1) x * (x + 1) ∧
      2 ^ ((N - 1) / 2 + 1) * (2 ^ ((N - 1) / 2) + 1) ≤ 3 ^ ((N - 1) / 2 + 1) * (x + 1) ∧
      (2 - Real.logb 2 3) * N < 2 * (Real.logb 2 ((x : ℝ) + 1) + 1) := by
  set L := (N - 1) / 2 with hL
  have hc := thmC_complexity (a := 1) (c := 1) hx (N := N) (L := L) (by omega)
    (by have := hS _ hbal L (by rw [pw_length]; omega); simpa using this)
    (by simpa using hdist)
  simp only [one_mul] at hc
  refine ⟨hc.1, hc.2, ?_⟩
  have hl := log_form hx hc.2
  have h2L : (N : ℝ) - 2 ≤ 2 * (L : ℝ) := by
    have : N ≤ 2 * L + 2 := by omega
    have : (N : ℝ) ≤ 2 * L + 2 := by exact_mod_cast this
    linarith
  have ha := logb_two_three_lt_two
  push_cast at hl
  nlinarith

end CollatzConjecture.Ledger.ParityRepeatFloor
