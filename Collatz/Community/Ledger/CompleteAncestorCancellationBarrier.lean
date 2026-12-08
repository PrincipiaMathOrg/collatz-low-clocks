import Mathlib
import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.MonksArithmetic

/-!
# Complete actual ancestor cancellation barrier

At s=3/2, full actual ancestor layers have a strictly positive signed
coefficient on ternary-compatible targets, at every prescribed finite depth.
All gaps and original source heights are unbounded, and absolute convergence
is proved. A common cofinal family of targets reaches one, and also defeats
every nonnegative normalized mixture of depths through any fixed D.

The physical source-weight normalization, exact finite sign-selection defect,
and an arbitrary-size actual source-reuse family are included.

These are coefficient and allocation theorems. They do not prove the missing
stationary-profile signed flux bound or either original Collatz obligation.
-/

set_option maxHeartbeats 2000000

/-! Component: OddTail -/

/-! Exact reciprocal-square-root control of every finite positive odd tail. -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Finset

noncomputable def q : ℝ := 1 / (2 * Real.sqrt 2)

theorem q_pos : 0 < q := by unfold q; positivity

theorem q_lt_half : q < 1 / 2 := by
  have hs : 1 < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  unfold q
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)).mpr
  nlinarith

theorem q_sq : q ^ 2 = 1 / 8 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold q
  rw [div_pow, mul_pow, hs]
  norm_num

theorem q_mul_sqrt_two : q * Real.sqrt 2 = 1 / 2 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  unfold q
  field_simp [hs]

/-- A pointwise telescoping majorant.  The proof uses only the two exact
square identities and the arithmetic-geometric mean inequality. -/
theorem reciprocal_sqrt_le_telescope {x : ℝ} (hx : 1 < x) :
    1 / (x * Real.sqrt x) ≤
      1 / Real.sqrt (x - 1) - 1 / Real.sqrt (x + 1) := by
  let p := Real.sqrt (x - 1)
  let r := Real.sqrt (x + 1)
  let t := Real.sqrt x
  have hp : 0 < p := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hp2 : p ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hr2 : r ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = x := Real.sq_sqrt (by linarith)
  have hpr : p * r ≤ x := by nlinarith [sq_nonneg (p - r)]
  have hsum : p + r ≤ 2 * t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hp2, hr2, ht2, hpr]
  have hprod : p * r * (p + r) ≤ 2 * (x * t) := by
    calc
      p * r * (p + r) ≤ x * (2 * t) :=
        mul_le_mul hpr hsum (by positivity) (by linarith)
      _ = 2 * (x * t) := by ring
  have hden : 0 < p * r * (p + r) := by positivity
  have hdiff : 1 / p - 1 / r = 2 / (p * r * (p + r)) := by
    apply (eq_div_iff (ne_of_gt hden)).mpr
    calc
      (1 / p - 1 / r) * (p * r * (p + r)) = r ^ 2 - p ^ 2 := by
        field_simp [ne_of_gt hp, ne_of_gt hr]; ring
      _ = 2 := by linarith only [hp2, hr2]
  change 1 / (x * t) ≤ 1 / p - 1 / r
  rw [hdiff]
  apply (div_le_div_iff₀ (by positivity : 0 < x * t) hden).mpr
  simpa only [one_mul] using hprod

theorem odd_reciprocal_sqrt_le_telescope (k : ℕ) :
    1 / (((2 * k + 3 : ℕ) : ℝ) * Real.sqrt ((2 * k + 3 : ℕ) : ℝ)) ≤
      1 / Real.sqrt (2 * (k : ℝ) + 2) - 1 / Real.sqrt (2 * (k : ℝ) + 4) := by
  have hx : (1 : ℝ) < (2 * k + 3 : ℕ) := by norm_cast; omega
  have h := reciprocal_sqrt_le_telescope hx
  have hminus : ((2 * k + 3 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 2 := by push_cast; ring
  have hplus : ((2 * k + 3 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 4 := by push_cast; ring
  simpa only [hminus, hplus] using h

theorem sum_odd_telescope (n : ℕ) :
    (∑ k ∈ range n, (1 / Real.sqrt (2 * (k : ℝ) + 2) -
      1 / Real.sqrt (2 * (k : ℝ) + 4))) =
      1 / Real.sqrt 2 - 1 / Real.sqrt (2 * (n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    have he : 2 * ((n : ℝ) + 1) + 2 = 2 * (n : ℝ) + 4 := by ring
    rw [he]
    ring

/-- Every finite set of odd naturals at least three obeys the complete tail
bound, with no supplied tail estimate or cardinality cutoff. -/
theorem finite_odd_reciprocal_sqrt_sum_le (A : Finset ℕ)
    (hodd : ∀ a ∈ A, Odd a) (hthree : ∀ a ∈ A, 3 ≤ a) :
    (∑ a ∈ A, 1 / ((a : ℝ) * Real.sqrt (a : ℝ))) ≤ 1 / Real.sqrt 2 := by
  let B := A.sup id
  let I := (range (B + 1)).image (fun k : ℕ => 2 * k + 3)
  have hsub : A ⊆ I := by
    intro a ha
    obtain ⟨k, hk⟩ := hodd a ha
    have h3 := hthree a ha
    have hab : a ≤ B := le_sup (f := id) ha
    apply mem_image.mpr
    refine ⟨k - 1, mem_range.mpr (by omega), ?_⟩
    omega
  calc
    (∑ a ∈ A, 1 / ((a : ℝ) * Real.sqrt (a : ℝ))) ≤
        ∑ a ∈ I, 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ range (B + 1),
        1 / (((2 * k + 3 : ℕ) : ℝ) * Real.sqrt ((2 * k + 3 : ℕ) : ℝ)) := by
      dsimp only [I]
      rw [sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    _ ≤ ∑ k ∈ range (B + 1),
        (1 / Real.sqrt (2 * (k : ℝ) + 2) - 1 / Real.sqrt (2 * (k : ℝ) + 4)) :=
      sum_le_sum (fun k _ => odd_reciprocal_sqrt_le_telescope k)
    _ = 1 / Real.sqrt 2 - 1 / Real.sqrt (2 * ((B + 1 : ℕ) : ℝ) + 2) :=
      sum_odd_telescope (B + 1)
    _ ≤ 1 / Real.sqrt 2 := sub_le_self _ (by positivity)

theorem rpow_neg_three_halves_eq_reciprocal_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = 1 / (x * Real.sqrt x) := by
  have he : -(3 : ℝ) / 2 = -(1 + (1 / 2 : ℝ)) := by ring
  rw [he, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  simp only [one_div]

theorem sum_odd_tail_le (A : Finset ℕ)
    (hodd : ∀ a ∈ A, Odd a) (hthree : ∀ a ∈ A, 3 ≤ a) :
    (∑ a ∈ A, 1 / ((a : ℝ) * Real.sqrt (a : ℝ))) ≤ 1 / Real.sqrt 2 :=
  finite_odd_reciprocal_sqrt_sum_le A hodd hthree

theorem q_eq_rpow : q = (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
  rw [rpow_neg_three_halves_eq_reciprocal_sqrt (by norm_num)]
  rfl

theorem finite_odd_rpow_sum_le (A : Finset ℕ)
    (hodd : ∀ a ∈ A, Odd a) (hthree : ∀ a ∈ A, 3 ≤ a) :
    (∑ a ∈ A, (a : ℝ) ^ (-(3 : ℝ) / 2)) ≤ 1 / Real.sqrt 2 := by
  calc
    (∑ a ∈ A, (a : ℝ) ^ (-(3 : ℝ) / 2)) =
        ∑ a ∈ A, 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
      apply sum_congr rfl
      intro a ha
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (by have := hthree a ha; omega : 0 < a)
      exact rpow_neg_three_halves_eq_reciprocal_sqrt ha0
    _ ≤ 1 / Real.sqrt 2 := finite_odd_reciprocal_sqrt_sum_le A hodd hthree

/-- The unrestricted reciprocal-height sequence is a convergent p-series.
The natural zero term is zero under both reciprocal conventions. -/
theorem summable_reciprocal_height :
    Summable (fun a : ℕ => 1 / ((a : ℝ) * Real.sqrt (a : ℝ))) := by
  have hs : Summable (fun a : ℕ => (a : ℝ) ^ (-(3 : ℝ) / 2)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply hs.congr
  intro a
  by_cases ha : a = 0
  · subst a
    norm_num [Real.zero_rpow]
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast (Nat.pos_of_ne_zero ha)
    exact rpow_neg_three_halves_eq_reciprocal_sqrt ha0

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: ReferenceReplay -/

/-! Actual reflected reference words for ternary-compatible positive paths. -/

namespace CollatzConjecture.SignedCancellation

/-- A genuine odd word for `3a-1`, with positive exponents and positive odd
terminal state. Every earlier state is then positive and odd as well. -/
inductive ReflectedWord : List ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) (ha : 0 < a) (hodd : Odd a) : ReflectedWord [] a a
  | cons {e : ℕ} {w : List ℕ} {a b c : ℕ}
      (he : 0 < e) (hstep : 3 * a = 2 ^ e * b + 1)
      (htail : ReflectedWord w b c) : ReflectedWord (e :: w) a c

theorem ReflectedWord.pos_odd {w : List ℕ} {a b : ℕ} (h : ReflectedWord w a b) :
    0 < a ∧ Odd a := by
  cases h with
  | nil _ ha ho => exact ⟨ha, ho⟩
  | @cons e w a mid b he hs ht =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have htwo : 3 * a = 2 * (2 ^ k * mid) + 1 := by
      rw [pow_succ] at hs
      nlinarith only [hs]
    refine ⟨by omega, ?_⟩
    rw [Nat.odd_iff]
    omega

theorem ReflectedWord.target_pos_odd {w : List ℕ} {a b : ℕ} (h : ReflectedWord w a b) :
    0 < b ∧ Odd b := by
  induction h with
  | nil _ ha ho => exact ⟨ha, ho⟩
  | cons _ _ _ ih => exact ih

theorem ReflectedWord.positive_gaps {w : List ℕ} {a b : ℕ} (h : ReflectedWord w a b) :
    ∀ e ∈ w, 0 < e := by
  induction h with
  | nil => simp
  | cons he _ _ ih => simpa using And.intro he ih

/-- The endpoint formula forces all intermediate natural divisions. -/
theorem reflectedWord_of_formula {w : List ℕ} {a b : ℕ}
    (hb : 0 < b) (hodd : Odd b) (hgap : ∀ e ∈ w, 0 < e)
    (h : 3 ^ w.length * a = 2 ^ w.sum * b + wordNumerator w) : ReflectedWord w a b := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := by simpa [wordNumerator] using h
    subst a
    exact .nil b hb hodd
  | cons e w ih =>
    have heq : 3 ^ w.length + 2 ^ e * (2 ^ w.sum * b + wordNumerator w) =
        3 ^ w.length * (3 * a) := by
      simp only [List.length_cons, List.sum_cons, wordNumerator, pow_add, pow_succ] at h
      nlinarith only [h]
    have htotal : 3 ^ w.length ∣
        3 ^ w.length + 2 ^ e * (2 ^ w.sum * b + wordNumerator w) :=
      ⟨3 * a, heq⟩
    have hprod : 3 ^ w.length ∣ 2 ^ e * (2 ^ w.sum * b + wordNumerator w) :=
      (Nat.dvd_add_iff_right (dvd_refl (3 ^ w.length))).mpr htotal
    have hcop : Nat.Coprime (3 ^ w.length) (2 ^ e) :=
      ((by decide : Nat.Coprime 3 2).pow_left w.length).pow_right e
    obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hprod
    have hstep : 3 * a = 2 ^ e * z + 1 := by
      apply Nat.mul_left_cancel (by positivity : 0 < (3 : ℕ) ^ w.length)
      calc
        3 ^ w.length * (3 * a) =
            3 ^ w.length + 2 ^ e * (3 ^ w.length * z) := by rw [← hz]; exact heq.symm
        _ = 3 ^ w.length * (2 ^ e * z + 1) := by ring
    exact .cons (hgap e (by simp)) hstep
      (ih (fun k hk => hgap k (List.mem_cons_of_mem _ hk)) hz.symm)

/-- The positive path and ternary compatibility construct the reference;
neither its existence nor its injectivity is supplied as a premise. -/
theorem exists_reflected_reference_of_dvd {w : List ℕ} {n y : ℕ}
    (hw : AffineWord w n y) (hgap : ∀ e ∈ w, 0 < e) (hdiv : 3 ^ w.length ∣ y + 1) :
    ∃ a : ℕ, ReflectedWord w a 1 ∧
      n + a = 2 ^ w.sum * ((y + 1) / 3 ^ w.length) := by
  let k := (y + 1) / 3 ^ w.length
  let Q := 2 ^ w.sum * k
  have hk : 3 ^ w.length * k = y + 1 := Nat.mul_div_cancel' hdiv
  have hf := affineWord_formula hw
  have hmul : 3 ^ w.length * Q = 3 ^ w.length * n + (2 ^ w.sum + wordNumerator w) := by
    dsimp only [Q]
    calc
      3 ^ w.length * (2 ^ w.sum * k) = 2 ^ w.sum * (3 ^ w.length * k) := by ring
      _ = 2 ^ w.sum * (y + 1) := by rw [hk]
      _ = _ := by nlinarith only [hf]
  have hle : n ≤ Q := by
    have hbound : 3 ^ w.length * n ≤ 3 ^ w.length * Q := by
      calc
        3 ^ w.length * n ≤ 3 ^ w.length * n + (2 ^ w.sum + wordNumerator w) :=
          Nat.le_add_right _ _
        _ = 3 ^ w.length * Q := hmul.symm
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)
  let a := Q - n
  have hformula : 3 ^ w.length * a = 2 ^ w.sum + wordNumerator w := by
    dsimp only [a]
    rw [Nat.mul_sub_left_distrib, hmul, Nat.add_sub_cancel_left]
  refine ⟨a, reflectedWord_of_formula (by decide) (by decide) hgap ?_, ?_⟩
  · simpa using hformula
  · change n + (Q - n) = Q
    omega

theorem exists_reflected_reference {w : List ℕ} {n y : ℕ}
    (hw : AffineWord w n y) (hgap : ∀ e ∈ w, 0 < e)
    (hternary : 3 ^ (w.length + 1) ∣ y + 1) :
    ∃ a : ℕ, ReflectedWord w a 1 ∧
      n + a = 2 ^ w.sum * ((y + 1) / 3 ^ w.length) := by
  apply exists_reflected_reference_of_dvd hw hgap
  exact (Nat.pow_dvd_pow 3 (by omega : w.length ≤ w.length + 1)).trans hternary

private theorem two_pow_mul_odd_unique {a b i j : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2 ^ i * a = 2 ^ j * b) : i = j ∧ a = b := by
  have hna : ¬2 ∣ a := by
    rintro ⟨k, hk⟩
    exact (Nat.not_even_iff_odd.mpr ha) ⟨k, by omega⟩
  have hnb : ¬2 ∣ b := by
    rintro ⟨k, hk⟩
    exact (Nat.not_even_iff_odd.mpr hb) ⟨k, by omega⟩
  have hnonzero : 2 ^ i * a ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) ha.pos.ne'
  have hleft := Nat.maxPowDvdDiv_of_pow_mul_eq (p := 2) hnonzero
    (rfl : 2 ^ i * a = 2 ^ i * a) hna
  have hright := Nat.maxPowDvdDiv_of_pow_mul_eq (p := 2) hnonzero h.symm hnb
  exact Prod.mk.inj (hleft.symm.trans hright)

/-- A positive odd reflected source determines every positive gap, so two
words of the same depth starting there must be identical. -/
theorem ReflectedWord.word_eq_of_length_eq {w v : List ℕ} {a b c : ℕ}
    (hw : ReflectedWord w a b) (hv : ReflectedWord v a c) (hlen : w.length = v.length) : w = v := by
  induction hw generalizing v c with
  | nil a ha ho =>
    cases hv with
    | nil => rfl
    | cons => simp at hlen
  | @cons e w a mid b he hs ht ih =>
    cases hv with
    | nil => simp at hlen
    | @cons f v _ mid' c hf hs' ht' =>
      have hp : 2 ^ e * mid = 2 ^ f * mid' := by omega
      obtain ⟨hef, hmid⟩ := two_pow_mul_odd_unique ht.pos_odd.2 ht'.pos_odd.2 hp
      subst f
      subst mid'
      exact congrArg (fun u => e :: u) (ih ht' (by simpa using hlen))

theorem reflectedWord_replicate_one (d : ℕ) : ReflectedWord (List.replicate d 1) 1 1 := by
  induction d with
  | zero => exact .nil 1 (by decide) (by decide)
  | succ d ih =>
    rw [List.replicate_succ]
    exact .cons (by decide) (by decide) ih

/-- One reflected odd step spends at least a factor two of division budget. -/
theorem ReflectedWord.mul_budget {w : List ℕ} {a b : ℕ} (h : ReflectedWord w a b) :
    2 ^ w.length * a ≤ 2 ^ w.sum * b := by
  induction h with
  | nil => simp
  | @cons e w a mid b he hs ht ih =>
    have hapos : 0 < a := (ReflectedWord.cons he hs ht).pos_odd.1
    have hstep : 2 * a ≤ 2 ^ e * mid := by omega
    simp only [List.length_cons, List.sum_cons]
    calc
      2 ^ (w.length + 1) * a = 2 ^ w.length * (2 * a) := by rw [pow_succ]; ring
      _ ≤ 2 ^ w.length * (2 ^ e * mid) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ e * (2 ^ w.length * mid) := by ring
      _ ≤ 2 ^ e * (2 ^ w.sum * b) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (e + w.sum) * b := by rw [pow_add]; ring

theorem ReflectedWord.start_budget {w : List ℕ} {a : ℕ} (h : ReflectedWord w a 1) :
    2 ^ w.length * a ≤ 2 ^ w.sum := by simpa using h.mul_budget

end CollatzConjecture.SignedCancellation

/-! Component: TerminatingTargets -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Function

/-- The source of the all-one odd word ending at `y`, whenever the displayed
power of three divides the shifted target. -/
def allOneStart (d y : ℕ) : ℕ := 2 ^ d * ((y + 1) / 3 ^ d) - 1

theorem allOneStart_shifted {d y : ℕ} (hdiv : 3 ^ d ∣ y + 1) :
    3 ^ d * (allOneStart d y + 1) = 2 ^ d * (y + 1) := by
  have hc : 0 < (y + 1) / 3 ^ d :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < y + 1) hdiv) (by positivity)
  have hp : 1 ≤ 2 ^ d * ((y + 1) / 3 ^ d) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) hc)
  unfold allOneStart
  rw [Nat.sub_add_cancel hp]
  calc
    _ = 2 ^ d * (3 ^ d * ((y + 1) / 3 ^ d)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hdiv]

/-- The exact natural-number all-one affine word. -/
theorem replicate_one_affine (d c : ℕ) (hc : 0 < c) :
    AffineWord (List.replicate d 1) (2 ^ d * c - 1) (3 ^ d * c - 1) := by
  induction d generalizing c with
  | zero => simpa using AffineWord.nil (c - 1)
  | succ d ih =>
    rw [List.replicate_succ]
    have hp : 0 < 2 ^ d * c := Nat.mul_pos (by positivity) hc
    have hleft : 2 ^ (d + 1) * c = 2 * (2 ^ d * c) := by rw [pow_succ]; ring
    have hmiddle : 2 ^ d * (3 * c) = 3 * (2 ^ d * c) := by ring
    refine AffineWord.cons (y := 2 ^ d * (3 * c) - 1) ?_ ?_
    · norm_num
      rw [hleft, hmiddle]
      omega
    · simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        ih (3 * c) (by omega)

/-- Extra ternary precision makes the genuine all-one source a positive odd
label in residue two, and certifies its full affine word to the target. -/
theorem allOneStart_word {d y : ℕ} (hy : Odd y) (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    0 < allOneStart d y ∧ Odd (allOneStart d y) ∧ allOneStart d y % 3 = 2 ∧
      AffineWord (List.replicate d 1) (allOneStart d y) y := by
  let c := (y + 1) / 3 ^ d
  have hp3 : 0 < (3 : ℕ) ^ d := by positivity
  have hdiv0 : 3 ^ d ∣ y + 1 := (pow_dvd_pow 3 (by omega : d ≤ d + 1)).trans hdiv
  have hcy : 3 ^ d * c = y + 1 := Nat.mul_div_cancel' hdiv0
  have hc : 0 < c := by nlinarith
  have hcmod : c % 2 = 0 := by
    have h := congrArg (fun n : ℕ => n % 2) hcy
    norm_num [Nat.mul_mod, Nat.pow_mod] at h
    rcases hy with ⟨t, ht⟩
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hck : c = 3 * k := by
    apply Nat.mul_left_cancel hp3
    rw [hcy, hk, pow_succ]
    ring
  have hprodpos : 0 < 2 ^ d * c := Nat.mul_pos (by positivity) hc
  have hprodmod : (2 ^ d * c) % 2 = 0 := by simp [Nat.mul_mod, hcmod]
  have hstartpos : 0 < allOneStart d y := by
    change 0 < 2 ^ d * c - 1
    omega
  have hstartodd : Odd (allOneStart d y) := by
    rw [Nat.odd_iff]
    change (2 ^ d * c - 1) % 2 = 1
    omega
  have hprod3 : 3 ∣ 2 ^ d * c := by rw [hck]; exact ⟨2 ^ d * k, by ring⟩
  have hstartmod : allOneStart d y % 3 = 2 := by
    have hmod : (2 ^ d * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd hprod3
    change (2 ^ d * c - 1) % 3 = 2
    omega
  refine ⟨hstartpos, hstartodd, hstartmod, ?_⟩
  have hword := replicate_one_affine d c hc
  have hend : 3 ^ d * c - 1 = y := by omega
  simpa only [allOneStart, c, hend] using hword

/-- The same actual all-one words are available simultaneously through every
depth below the prescribed ternary precision. -/
theorem allOneStart_word_of_le {D d y : ℕ} (hd : d ≤ D) (hy : Odd y)
    (hdiv : 3 ^ (D + 1) ∣ y + 1) :
    0 < allOneStart d y ∧ Odd (allOneStart d y) ∧ allOneStart d y % 3 = 2 ∧
      AffineWord (List.replicate d 1) (allOneStart d y) y :=
  allOneStart_word hy ((pow_dvd_pow 3 (by omega : d + 1 ≤ D + 1)).trans hdiv)

theorem allOneStart_ordinary_iterate {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    collatzStep^[2 * d] (allOneStart d y) = y := by
  have hword := (allOneStart_word hy hdiv).2.2.2
  have ha : ∀ a ∈ List.replicate d 1, 0 < a := by
    intro a ha
    have h := (List.mem_replicate.mp ha).2
    omega
  simpa [List.sum_replicate, two_mul] using iterate_of_affineWord hword ha

/-- Arbitrarily large positive odd targets have every required finite ternary
precision, satisfy the integer height condition, and genuinely terminate. -/
theorem exists_cofinal_terminating_target (D B : ℕ) :
    ∃ y : ℕ, B ≤ y ∧ Odd y ∧ 3 ^ (D + 1) ∣ y + 1 ∧
      (∃ t : ℕ, collatzStep^[t] y = 1) ∧ 2 * 3 ^ D ≤ 2 ^ D * (y + 2) := by
  let C := max B (2 * 3 ^ D)
  let m := 3 ^ (D + 2)
  have hm3 : 3 ∣ m := dvd_pow_self 3 (by omega : D + 2 ≠ 0)
  have hm2 : 2 ≤ m := by
    have h : (3 : ℕ) ^ 1 ≤ 3 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h
    exact (by omega : 2 ≤ 3 ^ (D + 2))
  have hunit : ¬3 ∣ m - 2 := by
    obtain ⟨a, ha⟩ := hm3
    intro h
    obtain ⟨b, hb⟩ := h
    omega
  obtain ⟨e, he, hmod⟩ := Monks.two_power_unit_multiple (D + 2) 1 (m - 2)
    (3 * C + 4) (by decide) hunit
  have hepos : 0 < e := by omega
  have hmod' : Nat.ModEq m (2 ^ e) (m - 2) := by simpa only [Nat.mul_one] using hmod
  have hplus : m ∣ 2 ^ e + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := hmod'.add (Nat.ModEq.refl 2)
    simpa [Nat.ModEq, Nat.sub_add_cancel hm2] using h
  have hthree : 3 ∣ 2 ^ e + 2 := hm3.trans hplus
  have hp : 1 ≤ (2 : ℕ) ^ e := Nat.succ_le_of_lt (by positivity)
  have hdiv : 3 ∣ 2 ^ e - 1 := by
    obtain ⟨a, ha⟩ := hthree
    exact ⟨a - 1, by omega⟩
  let y := (2 ^ e - 1) / 3
  have heq : 3 * y + 1 = 2 ^ e := by
    have h := Nat.mul_div_cancel' hdiv
    dsimp [y]
    omega
  have hybig : C ≤ y := by
    have hpow : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  have hyodd : Odd y := by
    have htwo : 2 ∣ 2 ^ e := dvd_pow_self 2 hepos.ne'
    obtain ⟨a, ha⟩ := htwo
    rw [Nat.odd_iff]
    omega
  have hydiv : 3 ^ (D + 1) ∣ y + 1 := by
    obtain ⟨a, ha⟩ := hplus
    refine ⟨a, ?_⟩
    dsimp [m] at ha
    rw [show D + 2 = (D + 1) + 1 by omega, pow_succ] at ha
    nlinarith [heq]
  have hword : AffineWord [e] y 1 := .cons (by simpa using heq.symm) (.nil 1)
  have hreach : ∃ t : ℕ, collatzStep^[t] y = 1 := by
    refine ⟨1 + e, ?_⟩
    simpa using iterate_of_affineWord hword (by simpa using hepos)
  refine ⟨y, (le_max_left _ _).trans hybig, hyodd, hydiv, hreach, ?_⟩
  calc
    2 * 3 ^ D ≤ C := le_max_right _ _
    _ ≤ y := hybig
    _ ≤ y + 2 := by omega
    _ ≤ 2 ^ D * (y + 2) := Nat.le_mul_of_pos_left _ (by positivity)

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: ScalarBarrier -/

namespace CollatzConjecture.CompleteAncestorBarrier

noncomputable def heightDenominator (x : ℝ) : ℝ := x * Real.sqrt x

theorem heightDenominator_pos {x : ℝ} (hx : 0 < x) :
    0 < heightDenominator x := by
  exact mul_pos hx (Real.sqrt_pos.2 hx)

theorem heightDenominator_mul {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    heightDenominator (x * y) = heightDenominator x * heightDenominator y := by
  rw [heightDenominator, Real.sqrt_mul hx]
  unfold heightDenominator
  ring

theorem heightDenominator_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    heightDenominator x ≤ heightDenominator y := by
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg x) (hx.trans hxy)

theorem heightDenominator_two_pow (S : ℕ) :
    heightDenominator ((2 : ℝ) ^ S) = (2 * Real.sqrt 2) ^ S := by
  induction S with
  | zero => norm_num [heightDenominator]
  | succ S ih =>
    rw [pow_succ, heightDenominator_mul (by positivity) (by norm_num), ih]
    simp only [heightDenominator, pow_succ]

theorem q_pow_eq_inverse_denominator (S : ℕ) :
    q ^ S = 1 / heightDenominator ((2 : ℝ) ^ S) := by
  rw [heightDenominator_two_pow]
  simp only [q, one_div_pow]

theorem budget_weight_le {d S a : ℕ} (ha : 0 < a)
    (hbudget : 2 ^ d * a ≤ 2 ^ S) :
    q ^ S ≤ q ^ d / ((a : ℝ) * Real.sqrt a) := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbud : (2 : ℝ) ^ d * a ≤ (2 : ℝ) ^ S := by exact_mod_cast hbudget
  have hden := heightDenominator_mono (by positivity : 0 ≤ (2 : ℝ) ^ d * a) hbud
  have hpos : 0 < heightDenominator ((2 : ℝ) ^ d * a) :=
    heightDenominator_pos (by positivity)
  calc
    q ^ S = 1 / heightDenominator ((2 : ℝ) ^ S) := q_pow_eq_inverse_denominator S
    _ ≤ 1 / heightDenominator ((2 : ℝ) ^ d * a) := one_div_le_one_div_of_le hpos hden
    _ = (1 / heightDenominator ((2 : ℝ) ^ d)) / ((a : ℝ) * Real.sqrt a) := by
      rw [heightDenominator_mul (by positivity) har.le]
      simp only [heightDenominator, div_div]
    _ = q ^ d / ((a : ℝ) * Real.sqrt a) := by rw [← q_pow_eq_inverse_denominator]

noncomputable def gamma (d S n y : ℕ) : ℝ :=
  ((3 : ℝ) ^ d * n) / ((2 : ℝ) ^ S * y)

theorem gamma_half_le {d S n a y : ℕ} (hy : 0 < y)
    (hreplay : 3 ^ d * (n + a) = 2 ^ S * (y + 1))
    (hbudget : 2 ^ d * a ≤ 2 ^ S)
    (hheight : 2 * 3 ^ d ≤ 2 ^ d * (y + 2)) :
    (1 / 2 : ℝ) ≤ gamma d S n y := by
  have hrep : (3 : ℝ) ^ d * ((n : ℝ) + a) = (2 : ℝ) ^ S * ((y : ℝ) + 1) := by
    exact_mod_cast hreplay
  have hbud : (2 : ℝ) ^ d * a ≤ (2 : ℝ) ^ S := by exact_mod_cast hbudget
  have hhei : 2 * (3 : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((y : ℝ) + 2) := by
    exact_mod_cast hheight
  have hC : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hbud (by positivity : 0 ≤ 2 * (3 : ℝ) ^ d)
  have h2 := mul_le_mul_of_nonneg_right hhei (by positivity : 0 ≤ (2 : ℝ) ^ S)
  have ha : 2 * (3 : ℝ) ^ d * a ≤ (2 : ℝ) ^ S * ((y : ℝ) + 2) := by
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      (2 : ℝ) ^ d * (2 * (3 : ℝ) ^ d * a) =
          2 * (3 : ℝ) ^ d * ((2 : ℝ) ^ d * a) := by ring
      _ ≤ 2 * (3 : ℝ) ^ d * (2 : ℝ) ^ S := h1
      _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ S * ((y : ℝ) + 2)) := by
        nlinarith only [h2]
  have hyn : (0 : ℝ) < y := by exact_mod_cast hy
  unfold gamma
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ S * y)).mpr
  nlinarith only [hrep, ha]

theorem inverse_sqrt_le_sqrt_two {g : ℝ} (hg : (1 / 2 : ℝ) ≤ g) :
    1 / Real.sqrt g ≤ Real.sqrt 2 := by
  have hgp : 0 < g := by linarith
  have hsp : 0 < Real.sqrt g := Real.sqrt_pos.2 hgp
  apply (div_le_iff₀ hsp).mpr
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (2 * g) := Real.sqrt_le_sqrt (by linarith)

theorem one_le_inverse_sqrt {g : ℝ} (hgp : 0 < g) (hg : g ≤ 1) :
    1 ≤ 1 / Real.sqrt g := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 hgp)).mpr
  simpa only [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt hg

noncomputable def residueCoefficient (n : ℕ) : ℝ :=
  if n % 3 = 0 then -(1 + q) else if n % 3 = 1 then 2 * q - 1 else 2 - q

theorem residueCoefficient_lower (n : ℕ) : -(1 + q) ≤ residueCoefficient n := by
  unfold residueCoefficient
  split_ifs <;> linarith [q_pos]

theorem residueCoefficient_two {n : ℕ} (hn : n % 3 = 2) :
    residueCoefficient n = 2 - q := by simp [residueCoefficient, hn]

theorem residueCoefficient_abs_le (n : ℕ) : |residueCoefficient n| ≤ 2 := by
  apply abs_le.mpr
  unfold residueCoefficient
  split_ifs <;> constructor <;> linarith [q_pos, q_lt_half]

noncomputable def incomingTerm (d y n : ℕ) (w : List ℕ) : ℝ :=
  residueCoefficient n * q ^ w.sum / Real.sqrt (gamma d w.sum n y)

theorem incomingTerm_lower {d y n a : ℕ} {w : List ℕ} (ha : 0 < a)
    (hbudget : 2 ^ d * a ≤ 2 ^ w.sum)
    (hgamma : (1 / 2 : ℝ) ≤ gamma d w.sum n y) :
    -((1 + q) * Real.sqrt 2 * q ^ d) *
      (1 / ((a : ℝ) * Real.sqrt a)) ≤ incomingTerm d y n w := by
  have hgpos : 0 < gamma d w.sum n y := by linarith
  have hden : 0 < Real.sqrt (gamma d w.sum n y) := Real.sqrt_pos.2 hgpos
  have hweight : 0 ≤ q ^ w.sum / Real.sqrt (gamma d w.sum n y) :=
    div_nonneg (pow_nonneg q_pos.le _) hden.le
  have hweightUp : q ^ w.sum / Real.sqrt (gamma d w.sum n y) ≤
      Real.sqrt 2 * q ^ d / ((a : ℝ) * Real.sqrt a) := by
    have h1 := mul_le_mul_of_nonneg_left (inverse_sqrt_le_sqrt_two hgamma)
      (pow_nonneg q_pos.le w.sum)
    have h2 := mul_le_mul_of_nonneg_left (budget_weight_le ha hbudget) (Real.sqrt_nonneg 2)
    calc
      _ = q ^ w.sum * (1 / Real.sqrt (gamma d w.sum n y)) := by ring
      _ ≤ q ^ w.sum * Real.sqrt 2 := h1
      _ ≤ Real.sqrt 2 * (q ^ d / ((a : ℝ) * Real.sqrt a)) := by nlinarith only [h2]
      _ = _ := by ring
  have hc := mul_le_mul_of_nonneg_right (residueCoefficient_lower n) hweight
  have hm := mul_le_mul_of_nonpos_left hweightUp (show -(1 + q) ≤ 0 by linarith [q_pos])
  calc
    -((1 + q) * Real.sqrt 2 * q ^ d) *
        (1 / ((a : ℝ) * Real.sqrt a)) =
        -(1 + q) * (Real.sqrt 2 * q ^ d / ((a : ℝ) * Real.sqrt a)) := by ring
    _ ≤ -(1 + q) * (q ^ w.sum / Real.sqrt (gamma d w.sum n y)) := hm
    _ ≤ residueCoefficient n * (q ^ w.sum / Real.sqrt (gamma d w.sum n y)) := hc
    _ = incomingTerm d y n w := by unfold incomingTerm; ring

theorem incomingTerm_unit_lower {d y n : ℕ}
    (hn : n % 3 = 2)
    (hg0 : 0 < gamma d (List.replicate d 1).sum n y)
    (hg1 : gamma d (List.replicate d 1).sum n y ≤ 1) :
    (2 - q) * q ^ d ≤ incomingTerm d y n (List.replicate d 1) := by
  have hsum : (List.replicate d (1 : ℕ)).sum = d := by simp
  rw [hsum] at hg0 hg1
  unfold incomingTerm
  rw [residueCoefficient_two hn, hsum]
  have hcoef : 0 ≤ (2 - q) * q ^ d := by
    exact mul_nonneg (by linarith [q_lt_half]) (pow_nonneg q_pos.le _)
  calc
    (2 - q) * q ^ d = ((2 - q) * q ^ d) * 1 := by ring
    _ ≤ ((2 - q) * q ^ d) * (1 / Real.sqrt (gamma d d n y)) :=
      mul_le_mul_of_nonneg_left (one_le_inverse_sqrt hg0 hg1) hcoef
    _ = _ := by ring

theorem incomingTerm_abs_le {d y n a : ℕ} {w : List ℕ} (ha : 0 < a)
    (hbudget : 2 ^ d * a ≤ 2 ^ w.sum)
    (hgamma : (1 / 2 : ℝ) ≤ gamma d w.sum n y) :
    |incomingTerm d y n w| ≤
      2 * Real.sqrt 2 * q ^ d * (1 / ((a : ℝ) * Real.sqrt a)) := by
  have hgpos : 0 < gamma d w.sum n y := by linarith
  have hden : 0 < Real.sqrt (gamma d w.sum n y) := Real.sqrt_pos.2 hgpos
  have hp : 0 ≤ q ^ w.sum := pow_nonneg q_pos.le _
  have h1 := mul_le_mul_of_nonneg_left (inverse_sqrt_le_sqrt_two hgamma) hp
  have h2 := mul_le_mul_of_nonneg_left (budget_weight_le ha hbudget) (Real.sqrt_nonneg 2)
  have hwgt : q ^ w.sum / Real.sqrt (gamma d w.sum n y) ≤
      Real.sqrt 2 * q ^ d / ((a : ℝ) * Real.sqrt a) := by
    calc
      _ = q ^ w.sum * (1 / Real.sqrt (gamma d w.sum n y)) := by ring
      _ ≤ q ^ w.sum * Real.sqrt 2 := h1
      _ ≤ Real.sqrt 2 * (q ^ d / ((a : ℝ) * Real.sqrt a)) := by nlinarith only [h2]
      _ = _ := by ring
  unfold incomingTerm
  rw [abs_div, abs_mul, abs_of_nonneg hp, abs_of_nonneg hden.le]
  calc
    |residueCoefficient n| * q ^ w.sum / Real.sqrt (gamma d w.sum n y) ≤
        2 * q ^ w.sum / Real.sqrt (gamma d w.sum n y) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (residueCoefficient_abs_le n) hp) hden.le
    _ = 2 * (q ^ w.sum / Real.sqrt (gamma d w.sum n y)) := by ring
    _ ≤ 2 * (Real.sqrt 2 * q ^ d / ((a : ℝ) * Real.sqrt a)) :=
      mul_le_mul_of_nonneg_left hwgt (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by ring

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: FiniteFamily -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Finset

/-- The distinguished all-one branch cannot be paid for by any finite set of
other branches at the same depth when their reflected odd sources are distinct.
The actual-history theorem derives every input to this finite inequality. -/
theorem finite_family_lower {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (u : ι) (hu : u ∈ F) (a : ι → ℕ) (term : ι → ℝ) (d : ℕ)
    (hinj : Set.InjOn a (↑F : Set ι)) (haunit : a u = 1)
    (hodd : ∀ i ∈ F, Odd (a i)) (hpos : ∀ i ∈ F, 0 < a i)
    (hunit : (2 - q) * q ^ d ≤ term u)
    (hlower : ∀ i ∈ F,
      -((1 + q) * Real.sqrt 2 * q ^ d) *
        (1 / ((a i : ℝ) * Real.sqrt (a i))) ≤ term i) :
    (1 - 2 * q) * q ^ d ≤ ∑ i ∈ F, term i := by
  let G := F.erase u
  let A := G.image a
  have hsub : G ⊆ F := by intro i hi; exact (mem_erase.mp hi).2
  have hinjG : Set.InjOn a (↑G : Set ι) := by
    intro i hi j hj he
    exact hinj (hsub hi) (hsub hj) he
  have hthree (i : ι) (hi : i ∈ G) : 3 ≤ a i := by
    have hne : a i ≠ 1 := by
      intro h
      have he : a i = a u := h.trans haunit.symm
      have hiu : i = u := hinj (hsub hi) hu he
      exact (mem_erase.mp hi).1 hiu
    have ho := Nat.odd_iff.mp (hodd i (hsub hi))
    have hp := hpos i (hsub hi)
    omega
  have hAodd : ∀ x ∈ A, Odd x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hodd i (hsub hi)
  have hAthree : ∀ x ∈ A, 3 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hthree i hi
  have himage : (∑ x ∈ A, 1 / ((x : ℝ) * Real.sqrt x)) =
      ∑ i ∈ G, 1 / ((a i : ℝ) * Real.sqrt (a i)) := by
    exact Finset.sum_image (fun i hi j hj he => hinjG hi hj he)
  have htail : (∑ i ∈ G, 1 / ((a i : ℝ) * Real.sqrt (a i))) ≤
      1 / Real.sqrt 2 := by
    rw [← himage]
    exact sum_odd_tail_le A hAodd hAthree
  let C : ℝ := (1 + q) * Real.sqrt 2 * q ^ d
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by linarith [q_pos]) (Real.sqrt_nonneg 2))
      (pow_nonneg q_pos.le d)
  have hscale := mul_le_mul_of_nonpos_left htail (neg_nonpos.mpr hC)
  have hl : -C * (∑ i ∈ G, 1 / ((a i : ℝ) * Real.sqrt (a i))) ≤
      ∑ i ∈ G, term i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => hlower i (hsub hi))
  have hcancel : -C * (1 / Real.sqrt 2) = -(1 + q) * q ^ d := by
    dsimp [C]
    field_simp
  rw [hcancel] at hscale
  have hsplit : (∑ i ∈ G, term i) + term u = ∑ i ∈ F, term i := by
    exact Finset.sum_erase_add F term hu
  nlinarith only [hunit, hscale, hl, hsplit]

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: ActualLayerBarrier -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Finset SignedCancellation

/-- A finite selection of actual positive odd histories of a common depth.
Only the all-one history is required to be selected; all other branches are
arbitrary and their exponents are unbounded. -/
def ActualFamily (d y : ℕ) (F : Finset (List ℕ)) (n : List ℕ → ℕ) : Prop :=
  List.replicate d 1 ∈ F ∧ ∀ w ∈ F,
    w.length = d ∧ (∀ e ∈ w, 0 < e) ∧ 0 < n w ∧ Odd (n w) ∧ AffineWord w (n w) y

noncomputable def incomingSum (d y : ℕ) (F : Finset (List ℕ))
    (n : List ℕ → ℕ) : ℝ := ∑ w ∈ F, incomingTerm d y (n w) w

theorem compatible_height {d y : ℕ} (hy : 0 < y) (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    2 * 3 ^ d ≤ 2 ^ d * (y + 2) := by
  have hl := Nat.le_of_dvd (by omega : 0 < y + 1) hdiv
  calc
    2 * 3 ^ d ≤ 3 ^ (d + 1) := by rw [pow_succ]; omega
    _ ≤ y + 1 := hl
    _ ≤ y + 2 := by omega
    _ ≤ 2 ^ d * (y + 2) := Nat.le_mul_of_pos_left _ (by positivity)

theorem gamma_le_one_of_affineWord {d y n : ℕ} {w : List ℕ}
    (hy : 0 < y) (hlen : w.length = d) (hw : AffineWord w n y) :
    gamma d w.sum n y ≤ 1 := by
  have hf := affineWord_formula hw
  rw [hlen] at hf
  have hnum : (3 : ℝ) ^ d * n ≤ (2 : ℝ) ^ w.sum * y := by
    exact_mod_cast (show 3 ^ d * n ≤ 2 ^ w.sum * y by omega)
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  unfold gamma
  exact (div_le_one (by positivity : 0 < (2 : ℝ) ^ w.sum * y)).mpr hnum

theorem affineWord_start_unique {w : List ℕ} {n n' y : ℕ}
    (hw : AffineWord w n y) (hv : AffineWord w n' y) : n = n' := by
  apply Nat.mul_left_cancel (by positivity : 0 < (3 : ℕ) ^ w.length)
  exact Nat.add_right_cancel ((affineWord_formula hw).symm.trans (affineWord_formula hv))

/-- Main actual-integer obstruction. On the indicated ternary class, even
arbitrary finite sets of same-depth off-path histories cannot cancel the
all-one branch. Reference existence and injectivity are derived internally. -/
theorem actual_layer_lower {d y : ℕ} (hy : Odd y)
    (hternary : 3 ^ (d + 1) ∣ y + 1)
    (F : Finset (List ℕ)) (n : List ℕ → ℕ) (hF : ActualFamily d y F n) :
    (1 - 2 * q) * q ^ d ≤ incomingSum d y F n := by
  classical
  obtain ⟨hu, hwords⟩ := hF
  have hypos : 0 < y := hy.pos
  have hheight := compatible_height hypos hternary
  have hdiv : 3 ^ d ∣ y + 1 :=
    (Nat.pow_dvd_pow 3 (Nat.le_succ d)).trans hternary
  have hdivide : 3 ^ d * ((y + 1) / 3 ^ d) = y + 1 := Nat.mul_div_cancel' hdiv
  have hex (w : List ℕ) (hw : w ∈ F) : ∃ a : ℕ,
      ReflectedWord w a 1 ∧ n w + a = 2 ^ w.sum * ((y + 1) / 3 ^ d) := by
    obtain ⟨hlen, hgap, _, _, hactual⟩ := hwords w hw
    obtain ⟨a, ha, hsum⟩ := exists_reflected_reference hactual hgap (by
      simpa only [hlen] using hternary)
    exact ⟨a, ha, by simpa only [hlen] using hsum⟩
  let a (w : List ℕ) : ℕ := if hw : w ∈ F then (hex w hw).choose else 1
  have hspec (w : List ℕ) (hw : w ∈ F) :
      ReflectedWord w (a w) 1 ∧ n w + a w = 2 ^ w.sum * ((y + 1) / 3 ^ d) := by
    simpa only [a, dite_eq_left hw] using (hex w hw).choose_spec
  have hinj : Set.InjOn a (↑F : Set (List ℕ)) := by
    intro w hw v hv he
    have hr := (hspec w hw).1
    rw [he] at hr
    exact hr.word_eq_of_length_eq (hspec v hv).1
      ((hwords w hw).1.trans (hwords v hv).1.symm)
  have hapos (w : List ℕ) (hw : w ∈ F) : 0 < a w := (hspec w hw).1.pos_odd.1
  have haodd (w : List ℕ) (hw : w ∈ F) : Odd (a w) := (hspec w hw).1.pos_odd.2
  have hbudget (w : List ℕ) (hw : w ∈ F) : 2 ^ d * a w ≤ 2 ^ w.sum := by
    simpa only [(hwords w hw).1] using (hspec w hw).1.start_budget
  have hrep (w : List ℕ) (hw : w ∈ F) :
      3 ^ d * (n w + a w) = 2 ^ w.sum * (y + 1) := by
    rw [(hspec w hw).2]
    calc
      3 ^ d * (2 ^ w.sum * ((y + 1) / 3 ^ d)) =
          2 ^ w.sum * (3 ^ d * ((y + 1) / 3 ^ d)) := by ring
      _ = _ := by rw [hdivide]
  have hgamma (w : List ℕ) (hw : w ∈ F) : (1 / 2 : ℝ) ≤ gamma d w.sum (n w) y :=
    gamma_half_le hypos (hrep w hw) (hbudget w hw) hheight
  have haunit : a (List.replicate d 1) = 1 := by
    have hb := hbudget _ hu
    have hs : (List.replicate d (1 : ℕ)).sum = d := by simp
    rw [hs] at hb
    have hle : a (List.replicate d 1) ≤ 1 := by
      apply Nat.le_of_mul_le_mul_left (show 2 ^ d * a (List.replicate d 1) ≤ 2 ^ d * 1 by simpa using hb)
        (by positivity : 0 < (2 : ℕ) ^ d)
    have hp := hapos _ hu
    omega
  have hnunit : n (List.replicate d 1) % 3 = 2 := by
    obtain ⟨_, _, hm, hactual⟩ := allOneStart_word hy hternary
    have he := affineWord_start_unique (hwords _ hu).2.2.2.2 hactual
    simpa only [he] using hm
  have hunit : (2 - q) * q ^ d ≤
      incomingTerm d y (n (List.replicate d 1)) (List.replicate d 1) := by
    apply incomingTerm_unit_lower hnunit
    · have hg := hgamma _ hu
      linarith
    · exact gamma_le_one_of_affineWord hypos (by simp) (hwords _ hu).2.2.2.2
  exact finite_family_lower F (List.replicate d 1) hu a
    (fun w => incomingTerm d y (n w) w) d hinj haunit haodd hapos hunit
    (fun w hw => incomingTerm_lower (hapos w hw) (hbudget w hw) (hgamma w hw))

theorem actual_layer_pos {d y : ℕ} (hy : Odd y)
    (hternary : 3 ^ (d + 1) ∣ y + 1)
    (F : Finset (List ℕ)) (n : List ℕ → ℕ) (hF : ActualFamily d y F n) :
    0 < incomingSum d y F n := by
  have hp : 0 < (1 - 2 * q) * q ^ d :=
    mul_pos (by linarith [q_lt_half]) (pow_pos q_pos _)
  exact hp.trans_le (actual_layer_lower hy hternary F n hF)

/-- Arbitrarily large terminating targets simultaneously obstruct every
completed depth up to any prescribed bound. -/
theorem exists_common_terminating_barrier (D B : ℕ) :
    ∃ y : ℕ, B ≤ y ∧ Odd y ∧ (∃ t, collatzStep^[t] y = 1) ∧
      ∀ d ≤ D, ∀ F : Finset (List ℕ), ∀ n : List ℕ → ℕ,
        ActualFamily d y F n → 0 < incomingSum d y F n := by
  obtain ⟨y, hB, hy, hdiv, hreach, _⟩ := exists_cofinal_terminating_target D B
  refine ⟨y, hB, hy, hreach, ?_⟩
  intro d hd F n hF
  apply actual_layer_pos hy _ F n hF
  exact (Nat.pow_dvd_pow 3 (by omega : d + 1 ≤ D + 1)).trans hdiv

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: CompleteLayer -/

/-! The full absolutely convergent actual ancestor-layer obstruction. -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Finset Function Filter SignedCancellation

/-- Every actual positive odd history of the specified depth and target.
Neither the exponents nor the original source have a supplied cutoff. -/
def ActualHistory (d y : ℕ) :=
  {h : List ℕ × ℕ // h.1.length = d ∧ (∀ e ∈ h.1, 0 < e) ∧
    0 < h.2 ∧ Odd h.2 ∧ AffineWord h.1 h.2 y}

/-- The reflected source is computed from the actual source and replay data. -/
def historyReference {d y : ℕ} (h : ActualHistory d y) : ℕ :=
  2 ^ h.val.1.sum * ((y + 1) / 3 ^ d) - h.val.2

noncomputable def historyTerm {d y : ℕ} (h : ActualHistory d y) : ℝ :=
  incomingTerm d y h.val.2 h.val.1

theorem history_reference_spec {d y : ℕ} (hdiv : 3 ^ (d + 1) ∣ y + 1)
    (h : ActualHistory d y) :
    ReflectedWord h.val.1 (historyReference h) 1 ∧
      h.val.2 + historyReference h = 2 ^ h.val.1.sum * ((y + 1) / 3 ^ d) := by
  obtain ⟨hlen, hgap, _, _, hw⟩ := h.property
  obtain ⟨a, ha, he⟩ := exists_reflected_reference hw hgap (by simpa only [hlen] using hdiv)
  rw [hlen] at he
  have href : historyReference h = a := by
    unfold historyReference
    rw [← he]
    omega
  exact ⟨href ▸ ha, by simpa only [href] using he⟩

/-- Distinct actual histories have distinct reflected odd sources. -/
theorem historyReference_injective {d y : ℕ} (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    Injective (historyReference : ActualHistory d y → ℕ) := by
  intro h k he
  have hr := (history_reference_spec hdiv h).1
  rw [he] at hr
  have hw : h.val.1 = k.val.1 := hr.word_eq_of_length_eq
    (history_reference_spec hdiv k).1 (h.property.1.trans k.property.1.symm)
  have hn : h.val.2 = k.val.2 := by
    apply affineWord_start_unique (w := k.val.1)
    · rw [← hw]
      exact h.property.2.2.2.2
    · exact k.property.2.2.2.2
  exact Subtype.ext (Prod.ext hw hn)

theorem history_reference_pos_odd {d y : ℕ} (hdiv : 3 ^ (d + 1) ∣ y + 1)
    (h : ActualHistory d y) : 0 < historyReference h ∧ Odd (historyReference h) :=
  (history_reference_spec hdiv h).1.pos_odd

theorem history_reference_budget {d y : ℕ} (hdiv : 3 ^ (d + 1) ∣ y + 1)
    (h : ActualHistory d y) : 2 ^ d * historyReference h ≤ 2 ^ h.val.1.sum := by
  simpa only [h.property.1] using (history_reference_spec hdiv h).1.start_budget

theorem history_gamma_half {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) (h : ActualHistory d y) :
    (1 / 2 : ℝ) ≤ gamma d h.val.1.sum h.val.2 y := by
  have hdivide : 3 ^ d * ((y + 1) / 3 ^ d) = y + 1 :=
    Nat.mul_div_cancel' ((Nat.pow_dvd_pow 3 (Nat.le_succ d)).trans hdiv)
  have hrep : 3 ^ d * (h.val.2 + historyReference h) = 2 ^ h.val.1.sum * (y + 1) := by
    rw [(history_reference_spec hdiv h).2]
    calc
      3 ^ d * (2 ^ h.val.1.sum * ((y + 1) / 3 ^ d)) =
          2 ^ h.val.1.sum * (3 ^ d * ((y + 1) / 3 ^ d)) := by ring
      _ = _ := by rw [hdivide]
  exact gamma_half_le hy.pos hrep (history_reference_budget hdiv h) (compatible_height hy.pos hdiv)

/-- Every atom is dominated by a pullback of the genuine summable p-series. -/
theorem historyTerm_abs_le {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) (h : ActualHistory d y) :
    |historyTerm h| ≤ (2 * Real.sqrt 2 * q ^ d) *
      (1 / ((historyReference h : ℝ) * Real.sqrt (historyReference h))) := by
  exact incomingTerm_abs_le (history_reference_pos_odd hdiv h).1
    (history_reference_budget hdiv h) (history_gamma_half hy hdiv h)

/-- Absolute summability of the complete actual layer; there is no supplied
summability, injection, reference-selection, or finite-family hypothesis. -/
theorem summable_historyTerm {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    Summable (historyTerm : ActualHistory d y → ℝ) := by
  have hpull : Summable (fun h : ActualHistory d y =>
      1 / ((historyReference h : ℝ) * Real.sqrt (historyReference h))) :=
    summable_reciprocal_height.comp_injective (historyReference_injective hdiv)
  have hdom := hpull.mul_left (2 * Real.sqrt 2 * q ^ d)
  exact hdom.of_norm_bounded (fun h => by
    simpa only [Real.norm_eq_abs] using historyTerm_abs_le hy hdiv h)

/-- The distinguished all-one branch is an actual member of the full layer. -/
def allOneHistory (d y : ℕ) (hy : Odd y) (hdiv : 3 ^ (d + 1) ∣ y + 1) : ActualHistory d y :=
  ⟨(List.replicate d 1, allOneStart d y), by
    obtain ⟨hp, ho, _, hw⟩ := allOneStart_word hy hdiv
    exact ⟨by simp, by simp, hp, ho, hw⟩⟩

theorem allOneHistory_reference {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) : historyReference (allOneHistory d y hy hdiv) = 1 := by
  have hb := history_reference_budget hdiv (allOneHistory d y hy hdiv)
  have hp := (history_reference_pos_odd hdiv (allOneHistory d y hy hdiv)).1
  have hs : (allOneHistory d y hy hdiv).val.1.sum = d := by simp [allOneHistory]
  rw [hs] at hb
  have hle : historyReference (allOneHistory d y hy hdiv) ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by simpa using hb) (by positivity : 0 < (2 : ℕ) ^ d)
  omega

theorem allOneHistory_term_lower {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    (2 - q) * q ^ d ≤ historyTerm (allOneHistory d y hy hdiv) := by
  have hm := (allOneStart_word hy hdiv).2.2.1
  have hg0 : 0 < gamma d (List.replicate d 1).sum (allOneStart d y) y := by
    have hh := history_gamma_half hy hdiv (allOneHistory d y hy hdiv)
    change (1 / 2 : ℝ) ≤ gamma d (List.replicate d 1).sum (allOneStart d y) y at hh
    linarith
  exact incomingTerm_unit_lower hm hg0
    (gamma_le_one_of_affineWord hy.pos (by simp) (allOneStart_word hy hdiv).2.2.2)

theorem finite_history_lower {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) (F : Finset (ActualHistory d y))
    (hu : allOneHistory d y hy hdiv ∈ F) :
    (1 - 2 * q) * q ^ d ≤ ∑ h ∈ F, historyTerm h := by
  classical
  exact finite_family_lower F (allOneHistory d y hy hdiv) hu historyReference historyTerm d
    (historyReference_injective hdiv).injOn (allOneHistory_reference hy hdiv)
    (fun h _ => (history_reference_pos_odd hdiv h).2)
    (fun h _ => (history_reference_pos_odd hdiv h).1)
    (allOneHistory_term_lower hy hdiv)
    (fun h _ => incomingTerm_lower (history_reference_pos_odd hdiv h).1
      (history_reference_budget hdiv h) (history_gamma_half hy hdiv h))

/-- The genuine infinite sum over EVERY actual depth-d odd history. -/
noncomputable def completeLayer (d y : ℕ) : ℝ :=
  ∑' h : ActualHistory d y, historyTerm h

theorem complete_layer_lower {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    (1 - 2 * q) * q ^ d ≤ completeLayer d y := by
  classical
  have hs := summable_historyTerm hy hdiv
  have hevent : ∀ᶠ F : Finset (ActualHistory d y) in atTop,
      (1 - 2 * q) * q ^ d ≤ ∑ h ∈ F, historyTerm h := by
    filter_upwards [eventually_ge_atTop ({allOneHistory d y hy hdiv} : Finset (ActualHistory d y))]
      with F hF
    exact finite_history_lower hy hdiv F (Finset.singleton_subset_iff.mp hF)
  exact ge_of_tendsto hs.hasSum hevent

theorem complete_layer_pos {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) : 0 < completeLayer d y := by
  have hp : 0 < (1 - 2 * q) * q ^ d :=
    mul_pos (by linarith [q_lt_half]) (pow_pos q_pos d)
  exact hp.trans_le (complete_layer_lower hy hdiv)

/-- One arbitrarily large terminating target simultaneously obstructs every
complete inverse layer through any prescribed finite depth. -/
theorem exists_cofinal_complete_barrier (D B : ℕ) :
    ∃ y : ℕ, B ≤ y ∧ Odd y ∧ (∃ t : ℕ, collatzStep^[t] y = 1) ∧
      ∀ d ≤ D, Summable (historyTerm : ActualHistory d y → ℝ) ∧
        (1 - 2 * q) * q ^ d ≤ completeLayer d y ∧ 0 < completeLayer d y := by
  obtain ⟨y, hB, hy, hdiv, hreach, _⟩ := exists_cofinal_terminating_target D B
  refine ⟨y, hB, hy, hreach, ?_⟩
  intro d hd
  have hsmall : 3 ^ (d + 1) ∣ y + 1 :=
    (Nat.pow_dvd_pow 3 (by omega : d + 1 ≤ D + 1)).trans hdiv
  exact ⟨summable_historyTerm hy hsmall, complete_layer_lower hy hsmall,
    complete_layer_pos hy hsmall⟩

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: MixtureBarrier -/

namespace CollatzConjecture.CompleteAncestorBarrier

open Finset

/-- A nonnegative normalized mixture of complete depths cannot remove the
positive coefficient on a common ternary-compatible target. The weights may
be selected after seeing the target. This does not cover branchwise frontiers. -/
theorem complete_mixture_pos {D y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (D + 1) ∣ y + 1) (μ : Fin (D + 1) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1) :
    0 < ∑ i, μ i * completeLayer i.val y := by
  have hc (i : Fin (D + 1)) : 0 < completeLayer i.val y := by
    apply complete_layer_pos hy
    exact (Nat.pow_dvd_pow 3 (by have := i.isLt; omega)).trans hdiv
  have hex : ∃ i, 0 < μ i := by
    by_contra! h
    have hz (i : Fin (D + 1)) : μ i = 0 := le_antisymm (h i) (hμ i)
    simp only [hz, Finset.sum_const_zero] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < μ i * completeLayer i.val y := mul_pos hi (hc i)
  apply hterm.trans_le
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (hμ j) (hc j).le) (Finset.mem_univ i)

/-- Even a target-dependent choice or normalized mixture of finitely many
complete ancestor depths fails pointwise on arbitrarily large terminating
targets. No statement about an escaping profile is inferred. -/
theorem exists_cofinal_mixture_barrier (D B : ℕ) :
    ∃ y : ℕ, B ≤ y ∧ Odd y ∧ (∃ t, collatzStep^[t] y = 1) ∧
      ∀ μ : Fin (D + 1) → ℝ, (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) →
        0 < ∑ i, μ i * completeLayer i.val y := by
  obtain ⟨y, hB, hy, hdiv, hreach, _⟩ := exists_cofinal_terminating_target D B
  exact ⟨y, hB, hy, hreach, fun μ hμ hsum => complete_mixture_pos hy hdiv μ hμ hsum⟩

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: PhysicalBridge -/

namespace CollatzConjecture.CompleteAncestorBarrier

/-- Exact transported source coefficient of an actual odd history. The actual
stationary charge also has the common factor `p y / (3 * (1 - q^2))`.
No component profile is supplied or constructed here. -/
noncomputable def physicalHistoryTerm {d y : ℕ} (h : ActualHistory d y) : ℝ :=
  residueCoefficient h.val.2 * gamma d h.val.1.sum h.val.2 y /
    heightDenominator (h.val.2 : ℝ)

/-- The normalized coefficient is exactly the transported physical source
charge. Positivity of the complete layer is not a profile-mass estimate. -/
theorem physical_atom_identity {d S n y : ℕ} (hn : 0 < n) (hy : 0 < y) :
    residueCoefficient n * gamma d S n y / heightDenominator (n : ℝ) =
      (heightDenominator ((3 : ℝ) ^ d) / heightDenominator (y : ℝ)) *
        (residueCoefficient n * q ^ S / Real.sqrt (gamma d S n y)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have hg : 0 < gamma d S n y := by unfold gamma; positivity
  have hm : (3 : ℝ) ^ d * n = ((2 : ℝ) ^ S * y) * gamma d S n y := by
    unfold gamma
    field_simp
  have hh := congrArg heightDenominator hm
  rw [heightDenominator_mul (by positivity) hnr.le,
    heightDenominator_mul (by positivity) hg.le,
    heightDenominator_mul (by positivity) hyr.le] at hh
  rw [q_pow_eq_inverse_denominator]
  have hdN : heightDenominator (n : ℝ) ≠ 0 := ne_of_gt (heightDenominator_pos hnr)
  have hdY : heightDenominator (y : ℝ) ≠ 0 := ne_of_gt (heightDenominator_pos hyr)
  have hd2 : heightDenominator ((2 : ℝ) ^ S) ≠ 0 :=
    ne_of_gt (heightDenominator_pos (by positivity))
  have hs : Real.sqrt (gamma d S n y) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hg)
  have hcore : gamma d S n y / heightDenominator (n : ℝ) =
      (heightDenominator ((3 : ℝ) ^ d) / heightDenominator (y : ℝ)) *
        ((1 / heightDenominator ((2 : ℝ) ^ S)) / Real.sqrt (gamma d S n y)) := by
    field_simp [hdN, hdY, hd2, hs]
    dsimp only [heightDenominator] at hh ⊢
    nlinarith only [hh]
  calc
    _ = residueCoefficient n * (gamma d S n y / heightDenominator (n : ℝ)) := by ring
    _ = _ := by rw [hcore]; ring

theorem physicalHistoryTerm_eq {d y : ℕ} (hy : 0 < y) (h : ActualHistory d y) :
    physicalHistoryTerm h =
      (heightDenominator ((3 : ℝ) ^ d) / heightDenominator (y : ℝ)) * historyTerm h :=
  physical_atom_identity h.property.2.2.1 hy

theorem summable_physicalHistoryTerm {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    Summable (physicalHistoryTerm : ActualHistory d y → ℝ) := by
  have hs := (summable_historyTerm hy hdiv).mul_left
    (heightDenominator ((3 : ℝ) ^ d) / heightDenominator (y : ℝ))
  exact hs.congr (fun h => (physicalHistoryTerm_eq hy.pos h).symm)

theorem complete_physical_layer_pos {d y : ℕ} (hy : Odd y)
    (hdiv : 3 ^ (d + 1) ∣ y + 1) :
    0 < ∑' h : ActualHistory d y, physicalHistoryTerm h := by
  have heq : (∑' h : ActualHistory d y, physicalHistoryTerm h) =
      (heightDenominator ((3 : ℝ) ^ d) / heightDenominator (y : ℝ)) * completeLayer d y := by
    simp_rw [physicalHistoryTerm_eq hy.pos]
    exact tsum_mul_left
  rw [heq]
  exact mul_pos (div_pos (heightDenominator_pos (by positivity))
    (heightDenominator_pos (by exact_mod_cast hy.pos))) (complete_layer_pos hy hdiv)

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: SelectionDefect -/

namespace CollatzConjecture.CompleteAncestorBarrier

attribute [local instance] Classical.propDecidable

/-- The source charge lost when its endpoint and its source lie on opposite
sides of a selected positive-coefficient partition. -/
noncomputable def partitionCost {α : Type*} (f : α → ℝ) (T : α → α) (x : α) : ℝ :=
  if (0 < f x ↔ 0 < f (T x)) then 0 else |f x|

theorem partitionCost_nonneg {α : Type*} (f : α → ℝ) (T : α → α) (x : α) :
    0 ≤ partitionCost f T x := by
  unfold partitionCost
  split_ifs <;> positivity

/-- Backward selection by the target's sign differs from source selection
by a nonpositive, explicitly quantified edge charge. -/
theorem selection_defect {α : Type*} (f : α → ℝ) (T : α → α) (x : α) :
    f x * ((if 0 < f (T x) then (1 : ℝ) else 0) -
      (if 0 < f x then (1 : ℝ) else 0)) = -partitionCost f T x := by
  by_cases hx : 0 < f x <;> by_cases ht : 0 < f (T x)
  · simp [partitionCost, hx, ht]
  · simp [partitionCost, hx, ht, abs_of_pos hx]
  · simp [partitionCost, hx, ht, abs_of_nonpos (le_of_not_gt hx)]
  · simp [partitionCost, hx, ht]

/-- The exact finite crossing bill. No stationarity or limiting exchange is
assumed: the identity is indexed by the original charged sources. -/
theorem selection_defect_sum {α : Type*} (F : Finset α) (w f : α → ℝ) (T : α → α) :
    (∑ x ∈ F, w x * (f x * ((if 0 < f (T x) then (1 : ℝ) else 0) -
      (if 0 < f x then (1 : ℝ) else 0)))) =
      -(∑ x ∈ F, w x * partitionCost f T x) := by
  simp_rw [selection_defect, mul_neg]
  simp only [Finset.sum_neg_distrib]

theorem selection_defect_sum_nonpos {α : Type*} (F : Finset α)
    (w f : α → ℝ) (T : α → α) (hw : ∀ x ∈ F, 0 ≤ w x) :
    (∑ x ∈ F, w x * (f x * ((if 0 < f (T x) then (1 : ℝ) else 0) -
      (if 0 < f x then (1 : ℝ) else 0)))) ≤ 0 := by
  rw [selection_defect_sum]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun x hx =>
    mul_nonneg (hw x hx) (partitionCost_nonneg f T x)))

/-- A single occupied crossing leaves a strictly positive bill; it cannot
be discarded when replacing the original sum by a selected backward sum. -/
theorem selection_defect_sum_neg {α : Type*} [DecidableEq α] (F : Finset α)
    (w f : α → ℝ) (T : α → α) (hw : ∀ x ∈ F, 0 ≤ w x)
    (a : α) (ha : a ∈ F) (hwa : 0 < w a) (hfa : f a ≠ 0)
    (hcross : ¬(0 < f a ↔ 0 < f (T a))) :
    (∑ x ∈ F, w x * (f x * ((if 0 < f (T x) then (1 : ℝ) else 0) -
      (if 0 < f x then (1 : ℝ) else 0)))) < 0 := by
  rw [selection_defect_sum]
  apply neg_neg_of_pos
  have hterm : 0 < w a * partitionCost f T a := by
    rw [partitionCost, ite_eq_right hcross]
    exact mul_pos hwa (abs_pos.mpr hfa)
  exact hterm.trans_le (Finset.single_le_sum
    (fun x hx => mul_nonneg (hw x hx) (partitionCost_nonneg f T x)) ha)

end CollatzConjecture.CompleteAncestorBarrier

/-! Component: AdaptiveReuse -/

namespace CollatzConjecture.CompleteAncestorBarrier

/-- One genuine negative collapsed-coefficient source. -/
def reuseLeaf (R : ℕ) : ℕ := 2 ^ (R + 2) - 1

/-- Its `j+1`-st genuine all-one odd arrival. -/
def reuseTarget (R : ℕ) (j : Fin (R + 1)) : ℕ :=
  3 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) - 1

theorem reuseLeaf_properties (R : ℕ) :
    0 < reuseLeaf R ∧ Odd (reuseLeaf R) ∧ reuseLeaf R % 3 ≠ 2 := by
  have hp : 4 ≤ (2 : ℕ) ^ (R + 2) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ R + 2)
    norm_num at h
    exact h
  have hmod2 : (2 : ℕ) ^ (R + 2) % 2 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : R + 2 ≠ 0))
  have hmod3 : (2 : ℕ) ^ (R + 2) % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ (2 : ℕ) ^ (R + 2) := Nat.dvd_of_mod_eq_zero h
    have hthree : 3 ∣ (2 : ℕ) := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdiv
    norm_num at hthree
  refine ⟨by unfold reuseLeaf; omega, ?_, ?_⟩
  · rw [Nat.odd_iff]
    unfold reuseLeaf
    omega
  · unfold reuseLeaf
    omega

theorem reuseTarget_shifted (R : ℕ) (j : Fin (R + 1)) :
    reuseTarget R j + 1 = 3 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) := by
  unfold reuseTarget
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

theorem reuseTarget_pos_odd_residue (R : ℕ) (j : Fin (R + 1)) :
    0 < reuseTarget R j ∧ Odd (reuseTarget R j) ∧ reuseTarget R j % 3 = 2 := by
  have hj : j.val < R + 1 := j.isLt
  have htwo : 2 ∣ 2 ^ (R + 1 - j.val) :=
    dvd_pow_self 2 (by omega : R + 1 - j.val ≠ 0)
  have hprod2 : 2 ∣ 3 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) :=
    dvd_mul_of_dvd_right htwo _
  have hprod3 : 3 ∣ 3 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : j.val + 1 ≠ 0)) _
  have hpos : 0 < 3 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) := by positivity
  have hmod2 := Nat.mod_eq_zero_of_dvd hprod2
  have hmod3 := Nat.mod_eq_zero_of_dvd hprod3
  refine ⟨by unfold reuseTarget; omega, ?_, ?_⟩
  · rw [Nat.odd_iff]
    unfold reuseTarget
    omega
  · unfold reuseTarget
    omega

theorem reuseLeaf_coefficient_neg (R : ℕ) :
    residueCoefficient (reuseLeaf R) < 0 := by
  have hnot := (reuseLeaf_properties R).2.2
  have hlt := Nat.mod_lt (reuseLeaf R) (by decide : 0 < 3)
  by_cases hzero : reuseLeaf R % 3 = 0
  · rw [residueCoefficient, ite_eq_left hzero]
    linarith [q_pos]
  · have hone : reuseLeaf R % 3 = 1 := by omega
    rw [residueCoefficient, ite_eq_right hzero, ite_eq_left hone]
    linarith [q_lt_half]

theorem reuseTarget_coefficient_pos (R : ℕ) (j : Fin (R + 1)) :
    0 < residueCoefficient (reuseTarget R j) := by
  rw [residueCoefficient_two (reuseTarget_pos_odd_residue R j).2.2]
  linarith [q_lt_half]

theorem reuseTarget_three_pow_dvd (R : ℕ) (j : Fin (R + 1)) :
    3 ^ (j.val + 1) ∣ reuseTarget R j + 1 := by
  rw [reuseTarget_shifted]
  exact dvd_mul_right _ _

theorem reuseTarget_next_three_pow_not_dvd (R : ℕ) (j : Fin (R + 1)) :
    ¬3 ^ (j.val + 2) ∣ reuseTarget R j + 1 := by
  intro h
  rw [reuseTarget_shifted, show j.val + 2 = (j.val + 1) + 1 by omega, pow_succ] at h
  have hthree : 3 ∣ 2 ^ (R + 1 - j.val) :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ (j.val + 1))).mp h
  have hbad : 3 ∣ (2 : ℕ) := (by decide : Nat.Prime 3).dvd_of_dvd_pow hthree
  norm_num at hbad

/-- The shared negative source reaches every member of the family by its
actual all-one odd word; no recurrence or orbit premise is assumed. -/
theorem reuse_affine_word (R : ℕ) (j : Fin (R + 1)) :
    AffineWord (List.replicate (j.val + 1) 1) (reuseLeaf R) (reuseTarget R j) := by
  have hword := replicate_one_affine (j.val + 1) (2 ^ (R + 1 - j.val)) (by positivity)
  have hexp : j.val + 1 + (R + 1 - j.val) = R + 2 := by have h := j.isLt; omega
  have hstart : 2 ^ (j.val + 1) * 2 ^ (R + 1 - j.val) - 1 = reuseLeaf R := by
    rw [← pow_add, hexp]
    rfl
  simpa only [hstart, reuseTarget] using hword

/-- The distinct exact ternary orders prove distinct physical arrivals. -/
theorem reuseTarget_injective (R : ℕ) : Function.Injective (reuseTarget R) := by
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · apply reuseTarget_next_three_pow_not_dvd R i
    rw [heq]
    exact (pow_dvd_pow 3 (by omega : i.val + 2 ≤ j.val + 1)).trans
      (reuseTarget_three_pow_dvd R j)
  · apply reuseTarget_next_three_pow_not_dvd R j
    rw [← heq]
    exact (pow_dvd_pow 3 (by omega : j.val + 2 ≤ i.val + 1)).trans
      (reuseTarget_three_pow_dvd R i)

theorem reuseTarget_family_card (R : ℕ) :
    (Finset.univ.image (reuseTarget R)).card = R + 1 := by
  rw [Finset.card_image_of_injective _ (reuseTarget_injective R)]
  simp

/-- An arbitrary number of distinct positive physical arrivals share one
negative source through genuine all-one inverse branches. This is a reuse
obstruction, not a mass-preserving allocation theorem. -/
theorem arbitrarily_many_reuses (R : ℕ) :
    ∃ x : ℕ, 0 < x ∧ Odd x ∧ x % 3 ≠ 2 ∧
      ∃ f : Fin (R + 1) → ℕ, Function.Injective f ∧
        ∀ j, 0 < f j ∧ Odd (f j) ∧ f j % 3 = 2 ∧
          AffineWord (List.replicate (j.val + 1) 1) x (f j) := by
  obtain ⟨hx, hodd, hnegative⟩ := reuseLeaf_properties R
  refine ⟨reuseLeaf R, hx, hodd, hnegative, reuseTarget R, reuseTarget_injective R, ?_⟩
  intro j
  obtain ⟨hy, hyodd, hyres⟩ := reuseTarget_pos_odd_residue R j
  exact ⟨hy, hyodd, hyres, reuse_affine_word R j⟩

end CollatzConjecture.CompleteAncestorBarrier
