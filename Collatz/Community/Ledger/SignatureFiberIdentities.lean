import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field

/-!
Signature-fiber identities (jackrichardson, findings note `n-11b3af5e5c`).

Words of length `n = r - 1 ≥ 1` (forced first letter, then steps
`i = 1, …, n`): at step `i` either add `2^i` to `sigma` (grade
unchanged) or replace `sigma` by `3 * sigma` (grade `+1`), starting
from `sigma = 1`, grade `0`.  A word is a `List Bool`, `true` meaning
"multiply".

Proved here, for every `n ≥ 1`:
* `(sigma, grade)` is injective on words of a fixed length
  (`eval_injective`), by a `2^(k+1)`-divisibility argument stripping
  the first letter;
* toggling the first letter (`toggle`) preserves `sigma` and changes
  the grade by exactly one, so every fiber has even size
  (`fiber_even`) and a maximal-grade word in a fiber toggles to
  grade `G - 1` in the same fiber (`toggle_grade_of_maximal`);
* `∑ w, 1 / F w = N`, where `F w` is the fiber size of `w` and `N`
  the number of distinct `sigma` values (`sum_inv_fiber`), i.e.
  `E[1 / F] = N / 2^n` (`expectation_inv_fiber`);
* `∑ w, F w = 2^n + 2 * ∑ l ∈ [1, n], donorPairs l`
  (`sum_fiber_eq`), i.e. `E[F] = 1 + 2 * ∑ l, p l` with `p l` the
  donor-at-gap-`l` probability (`expectation_fiber`), by ordered-pair
  counting using grade distinctness inside a fiber.

This is verification/formalization of jackrichardson's identities, not
a new mechanism.  It does not prove the census values, the
`E_r` extra-fiber identity, any limit/asymptotic constant, or the
identification with the native fixed-`J` height-one failure count;
those remain explicit external links, as does composition toward the
row-314 callbacks.  No callback is discharged.
-/

namespace SignatureFiber

/-- Evaluate a word from starting value `s` at step index `k`:
returns `(sigma, grade)`.  `true` multiplies by `3` (grade `+1`),
`false` adds `2^k`. -/
def eval : List Bool → Nat → Nat → Nat × Nat
  | [], s, _ => (s, 0)
  | b :: bs, s, k =>
      if b then ((eval bs (3 * s) (k + 1)).1, (eval bs (3 * s) (k + 1)).2 + 1)
      else eval bs (s + 2 ^ k) (k + 1)

theorem eval_nil (s k : Nat) : eval [] s k = (s, 0) := rfl

theorem eval_cons_true (bs : List Bool) (s k : Nat) :
    eval (true :: bs) s k =
      ((eval bs (3 * s) (k + 1)).1, (eval bs (3 * s) (k + 1)).2 + 1) := rfl

theorem eval_cons_false (bs : List Bool) (s k : Nat) :
    eval (false :: bs) s k = eval bs (s + 2 ^ k) (k + 1) := rfl

/-- The final `sigma` is `3 ^ grade * s` plus a multiple of `2 ^ k`:
every added `2 ^ i` with `i ≥ k` contributes a multiple of `2 ^ k`
after later multiplications. -/
theorem eval_fst_eq (bs : List Bool) (s k : Nat) :
    ∃ A : Nat, (eval bs s k).1 = 3 ^ (eval bs s k).2 * s + A ∧ 2 ^ k ∣ A := by
  induction bs generalizing s k with
  | nil => exact ⟨0, by simp [eval_nil], dvd_zero _⟩
  | cons b bs ih =>
    cases b with
    | true =>
      obtain ⟨A, hA, hdvd⟩ := ih (3 * s) (k + 1)
      refine ⟨A, ?_, dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd⟩
      rw [eval_cons_true]
      simp only
      rw [hA, pow_succ]
      ring
    | false =>
      obtain ⟨A, hA, hdvd⟩ := ih (s + 2 ^ k) (k + 1)
      refine ⟨3 ^ (eval bs (s + 2 ^ k) (k + 1)).2 * 2 ^ k + A, ?_, ?_⟩
      · rw [eval_cons_false, hA]
        ring
      · exact dvd_add (dvd_mul_left _ _) (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd)

/-- `(sigma, grade)` is injective on words of equal length, from any
common starting value and step index.  The first letter is detected
modulo `2 ^ (k + 1)`: a leading multiplication contributes
`3 ^ grade * s`, a leading addition contributes
`3 ^ grade * s + 3 ^ grade * 2 ^ k`, and the difference
`3 ^ grade * 2 ^ k` is not divisible by `2 ^ (k + 1)`. -/
theorem eval_injective : ∀ (bs cs : List Bool) (s k : Nat),
    bs.length = cs.length → eval bs s k = eval cs s k → bs = cs := by
  intro bs
  induction bs with
  | nil =>
    intro cs s k hlen _
    cases cs with
    | nil => rfl
    | cons c cs => simp at hlen
  | cons b bs ih =>
    intro cs s k hlen heval
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> cases c
      · -- both add: tails have equal eval
        rw [eval_cons_false, eval_cons_false] at heval
        rw [ih cs (s + 2 ^ k) (k + 1) hlen heval]
      · -- b adds, c multiplies: impossible modulo 2 ^ (k + 1)
        exfalso
        obtain ⟨A, hA, hdvdA⟩ := eval_fst_eq bs (s + 2 ^ k) (k + 1)
        obtain ⟨B, hB, hdvdB⟩ := eval_fst_eq cs (3 * s) (k + 1)
        have hfst : (eval (false :: bs) s k).1 = (eval (true :: cs) s k).1 := by
          rw [heval]
        have hsnd : (eval (false :: bs) s k).2 = (eval (true :: cs) s k).2 := by
          rw [heval]
        rw [eval_cons_false, eval_cons_true] at hfst hsnd
        simp only at hfst hsnd
        -- grade of the adding tail equals grade of multiplying tail + 1
        rw [hA, hB] at hfst
        have hpow : (3 : Nat) ^ (eval bs (s + 2 ^ k) (k + 1)).2 =
            3 * 3 ^ (eval cs (3 * s) (k + 1)).2 := by
          rw [hsnd, pow_succ]; ring
        rw [hpow] at hfst
        -- hence B = 3 ^ grade * 3 * 2 ^ k + A, with 2 ^ (k+1) dividing A and B
        have hAB : B = 3 ^ (eval cs (3 * s) (k + 1)).2 * 3 * 2 ^ k + A := by
          have h := hfst
          linear_combination -h
        have hdvd : 2 ^ (k + 1) ∣ 3 ^ (eval cs (3 * s) (k + 1)).2 * 3 * 2 ^ k := by
          have h := Nat.dvd_sub hdvdB hdvdA
          rw [hAB] at h
          simpa only [Nat.add_sub_cancel] using h
        rw [pow_succ] at hdvd
        have h2 : 2 ∣ 3 ^ (eval cs (3 * s) (k + 1)).2 * 3 := by
          have hpos : (0 : Nat) < 2 ^ k := pow_pos (by norm_num) k
          have h : 2 * 2 ^ k ∣ (3 ^ (eval cs (3 * s) (k + 1)).2 * 3) * 2 ^ k := by
            rwa [mul_comm (2 ^ k) 2] at hdvd
          exact (Nat.mul_dvd_mul_iff_right hpos).mp h
        have hodd : Odd (3 ^ (eval cs (3 * s) (k + 1)).2 * 3) :=
          (Odd.pow (⟨1, rfl⟩ : Odd (3 : Nat))).mul (⟨1, rfl⟩ : Odd (3 : Nat))
        obtain ⟨m, hm⟩ := hodd
        obtain ⟨t, ht⟩ := h2
        omega
      · -- b multiplies, c adds: symmetric impossibility
        exfalso
        obtain ⟨A, hA, hdvdA⟩ := eval_fst_eq bs (3 * s) (k + 1)
        obtain ⟨B, hB, hdvdB⟩ := eval_fst_eq cs (s + 2 ^ k) (k + 1)
        have hfst : (eval (true :: bs) s k).1 = (eval (false :: cs) s k).1 := by
          rw [heval]
        have hsnd : (eval (true :: bs) s k).2 = (eval (false :: cs) s k).2 := by
          rw [heval]
        rw [eval_cons_true, eval_cons_false] at hfst hsnd
        simp only at hfst hsnd
        rw [hA, hB] at hfst
        have hpow : (3 : Nat) ^ (eval cs (s + 2 ^ k) (k + 1)).2 =
            3 * 3 ^ (eval bs (3 * s) (k + 1)).2 := by
          rw [← hsnd, pow_succ]; ring
        rw [hpow] at hfst
        have hBA : A = 3 ^ (eval bs (3 * s) (k + 1)).2 * 3 * 2 ^ k + B := by
          have h := hfst
          linear_combination h
        have hdvd : 2 ^ (k + 1) ∣ 3 ^ (eval bs (3 * s) (k + 1)).2 * 3 * 2 ^ k := by
          have h := Nat.dvd_sub hdvdA hdvdB
          rw [hBA] at h
          simpa using h
        rw [pow_succ] at hdvd
        have h2 : 2 ∣ 3 ^ (eval bs (3 * s) (k + 1)).2 * 3 := by
          have hpos : (0 : Nat) < 2 ^ k := pow_pos (by norm_num) k
          have h : 2 * 2 ^ k ∣ (3 ^ (eval bs (3 * s) (k + 1)).2 * 3) * 2 ^ k := by
            rwa [mul_comm (2 ^ k) 2] at hdvd
          exact (Nat.mul_dvd_mul_iff_right hpos).mp h
        have hodd : Odd (3 ^ (eval bs (3 * s) (k + 1)).2 * 3) :=
          (Odd.pow (⟨1, rfl⟩ : Odd (3 : Nat))).mul (⟨1, rfl⟩ : Odd (3 : Nat))
        obtain ⟨m, hm⟩ := hodd
        obtain ⟨t, ht⟩ := h2
        omega
      · -- both multiply: tails have equal eval
        rw [eval_cons_true, eval_cons_true] at heval
        have htail : eval bs (3 * s) (k + 1) = eval cs (3 * s) (k + 1) := by
          apply Prod.ext
          · have h := congrArg Prod.fst heval
            simpa using h
          · have h := congrArg Prod.snd heval
            simp only at h
            omega
        rw [ih cs (3 * s) (k + 1) hlen htail]

/-- All words of length `n`. -/
def words : Nat → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).image (false :: ·) ∪ (words n).image (true :: ·)

theorem mem_words {n : Nat} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    have hwords : words (n + 1) =
        (words n).image (false :: ·) ∪ (words n).image (true :: ·) := rfl
    rw [hwords]
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h <;>
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h <;> simp [ih.mp hu]
    · intro h
      cases w with
      | nil => simp at h
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        cases b
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_image.mpr ⟨bs, ih.mpr h, rfl⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_image.mpr ⟨bs, ih.mpr h, rfl⟩))

theorem card_words (n : Nat) : (words n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hdisj : Disjoint ((words n).image (false :: ·)) ((words n).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw2
      simp at hv
    have hwords : words (n + 1) =
        (words n).image (false :: ·) ∪ (words n).image (true :: ·) := rfl
    rw [hwords, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), ih, pow_succ]
    ring

/-- `sigma` of a word: steps `i = 1, …, n` from `sigma = 1`. -/
def sigma (w : List Bool) : Nat := (eval w 1 1).1

/-- Grade of a word: number of multiplications. -/
def grade (w : List Bool) : Nat := (eval w 1 1).2

theorem sigma_grade_injective {n : Nat} {w u : List Bool}
    (hw : w ∈ words n) (hu : u ∈ words n)
    (hσ : sigma w = sigma u) (hg : grade w = grade u) : w = u := by
  apply eval_injective w u 1 1
  · rw [mem_words.mp hw, mem_words.mp hu]
  · apply Prod.ext <;> assumption

/-- Toggle the first letter. -/
def toggle : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

theorem toggle_toggle (w : List Bool) : toggle (toggle w) = w := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem toggle_ne_self {w : List Bool} (hw : w ≠ []) : toggle w ≠ w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs => cases b <;> simp [toggle]

theorem length_toggle (w : List Bool) : (toggle w).length = w.length := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Toggling the first letter preserves `sigma`: both choices reach
`sigma = 3` after step `1` (`1 + 2 = 3 * 1`), and the remaining steps
act identically on `sigma`. -/
theorem sigma_toggle {w : List Bool} (hw : w ≠ []) : sigma (toggle w) = sigma w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs =>
    cases b <;> simp [toggle, sigma, eval_cons_false, eval_cons_true]

/-- Toggling the first letter changes the grade by exactly one. -/
theorem grade_toggle {w : List Bool} (hw : w ≠ []) :
    grade (toggle w) = grade w + 1 ∨ grade w = grade (toggle w) + 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs =>
    cases b
    · left
      simp [toggle, grade, eval_cons_false, eval_cons_true]
    · right
      simp [toggle, grade, eval_cons_false, eval_cons_true]

/-- The fiber of `w` among words of length `n`. -/
def fiber (n : Nat) (w : List Bool) : Finset (List Bool) :=
  (words n).filter (fun u => sigma u = sigma w)

/-- Fiber size `F w`. -/
def F (n : Nat) (w : List Bool) : Nat := (fiber n w).card

/-- Number `N` of distinct `sigma` values among words of length `n`. -/
def N (n : Nat) : Nat := ((words n).image sigma).card

theorem mem_fiber {n : Nat} {w u : List Bool} :
    u ∈ fiber n w ↔ u ∈ words n ∧ sigma u = sigma w := by
  simp [fiber]

theorem toggle_mem_fiber {n : Nat} (hn : 1 ≤ n) {w u : List Bool}
    (hu : u ∈ fiber n w) : toggle u ∈ fiber n w := by
  rw [mem_fiber] at hu ⊢
  have hlen : u.length = n := mem_words.mp hu.1
  have hne : u ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  constructor
  · rw [mem_words, length_toggle, hlen]
  · rw [sigma_toggle hne, hu.2]

/-- Every fiber has even size: `toggle` is a fixed-point-free
involution of the fiber, pairing words whose first letter is `false`
with words whose first letter is `true`. -/
theorem fiber_even {n : Nat} (hn : 1 ≤ n) (w : List Bool) : Even (F n w) := by
  classical
  set s := fiber n w with hs
  set s0 := s.filter (fun u => u.head? = some false) with hs0
  set s1 := s.filter (fun u => ¬ u.head? = some false) with hs1
  have hcard : s.card = s0.card + s1.card := by
    rw [hs0, hs1, Finset.card_filter_add_card_filter_not]
  have hbij : s0.card = s1.card := by
    apply Finset.card_bij (fun u _ => toggle u)
    · intro u hu
      rw [hs0, Finset.mem_filter] at hu
      rw [hs1, Finset.mem_filter]
      constructor
      · exact toggle_mem_fiber hn hu.1
      · cases u with
        | nil => simp at hu
        | cons b bs =>
          cases b
          · simp [toggle]
          · simp at hu
    · intro u _ v _ huv
      have h := congrArg toggle huv
      rwa [toggle_toggle, toggle_toggle] at h
    · intro u hu
      rw [hs1, Finset.mem_filter] at hu
      refine ⟨toggle u, ?_, toggle_toggle u⟩
      rw [hs0, Finset.mem_filter]
      constructor
      · exact toggle_mem_fiber hn hu.1
      · have hlen : u.length = n := mem_words.mp (mem_fiber.mp hu.1).1
        cases u with
        | nil => simp at hlen; omega
        | cons b bs =>
          cases b
          · simp at hu
          · simp [toggle]
  refine ⟨s0.card, ?_⟩
  show (fiber n w).card = s0.card + s0.card
  rw [← hs, hcard, hbij]

/-- A maximal-grade word `w` in its fiber toggles to a word of grade
`grade w - 1` in the same fiber: grade `G` implies grade `G - 1`
occurs. -/
theorem toggle_grade_of_maximal {n : Nat} (hn : 1 ≤ n) {w : List Bool}
    (hw : w ∈ words n)
    (hmax : ∀ u ∈ words n, sigma u = sigma w → grade u ≤ grade w) :
    toggle w ∈ fiber n w ∧ grade (toggle w) + 1 = grade w := by
  have hlen : w.length = n := mem_words.mp hw
  have hne : w ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hmem : toggle w ∈ fiber n w := by
    rw [mem_fiber]
    constructor
    · rw [mem_words, length_toggle, hlen]
    · exact sigma_toggle hne
  refine ⟨hmem, ?_⟩
  have hle := hmax (toggle w) (mem_fiber.mp hmem).1 (sigma_toggle hne)
  rcases grade_toggle hne with h | h
  · omega
  · omega

theorem eval_snd_le_length : ∀ (bs : List Bool) (s k : Nat),
    (eval bs s k).2 ≤ bs.length := by
  intro bs
  induction bs with
  | nil => intro s k; simp [eval_nil]
  | cons b bs ih =>
    intro s k
    cases b
    · rw [eval_cons_false]
      have h := ih (s + 2 ^ k) (k + 1)
      simp only [List.length_cons]
      omega
    · rw [eval_cons_true]
      have h := ih (3 * s) (k + 1)
      simp only [List.length_cons]
      omega

theorem grade_le_of_mem {n : Nat} {w : List Bool} (hw : w ∈ words n) :
    grade w ≤ n := by
  have h := eval_snd_le_length w 1 1
  rw [mem_words.mp hw] at h
  exact h

/-- Sum over words of the reciprocal fiber size equals the number of
distinct `sigma` values: each fiber of size `F` contributes
`F * (1 / F) = 1`. -/
theorem sum_inv_fiber (n : Nat) :
    ∑ w ∈ words n, (1 / F n w : ℚ) = N n := by
  classical
  have hinner : ∀ s ∈ (words n).image sigma,
      ∑ w ∈ (words n).filter (fun u => sigma u = s), (1 / F n w : ℚ) = 1 := by
    intro s hs
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hs
    set t := (words n).filter (fun u => sigma u = sigma w0) with ht
    have hF : ∀ w ∈ t, F n w = t.card := by
      intro w hw
      have hσw : sigma w = sigma w0 := (Finset.mem_filter.mp hw).2
      rw [F, fiber, ht]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      rw [hσw]
    rw [Finset.sum_congr rfl (fun w hw => by rw [hF w hw])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (t.card : ℚ) ≠ 0 := by
      have hw0t : w0 ∈ t := Finset.mem_filter.mpr ⟨hw0, rfl⟩
      exact_mod_cast Finset.card_pos.mpr ⟨w0, hw0t⟩ |>.ne'
    field_simp
  calc ∑ w ∈ words n, (1 / F n w : ℚ)
      = ∑ s ∈ (words n).image sigma,
          ∑ w ∈ (words n).filter (fun u => sigma u = s), (1 / F n w : ℚ) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩)
          (fun w => (1 / F n w : ℚ))).symm
    _ = ∑ _s ∈ (words n).image sigma, (1 : ℚ) :=
        Finset.sum_congr rfl hinner
    _ = N n := by simp [N]

/-- `E[1 / F] = N / 2^n` for a uniform word of length `n`. -/
theorem expectation_inv_fiber (n : Nat) :
    (∑ w ∈ words n, (1 / F n w : ℚ)) / 2 ^ n = N n / 2 ^ n := by
  rw [sum_inv_fiber]

/-- Ordered donor pairs at grade gap `l`: pairs `(w, u)` of words of
length `n` with `sigma u = sigma w` and `grade u = grade w + l`. -/
def donorPairs (n l : Nat) : Nat :=
  ((words n ×ˢ words n).filter
    (fun p => sigma p.2 = sigma p.1 ∧ grade p.2 = grade p.1 + l)).card

/-- Ordered-pair counting: `∑ w, F w = 2^n + 2 * ∑ l, donorPairs l`.
Pairs in one fiber split into diagonal pairs (grade distinctness,
from injectivity), pairs with `grade u > grade w` (counted by gap),
and their swaps. -/
theorem sum_fiber_eq (n : Nat) :
    ∑ w ∈ words n, F n w =
      2 ^ n + 2 * ∑ l ∈ Finset.Icc 1 n, donorPairs n l := by
  classical
  set P := (words n ×ˢ words n).filter (fun p => sigma p.2 = sigma p.1) with hP
  set Pgt := P.filter (fun p => grade p.1 < grade p.2) with hPgt
  set Plt := P.filter (fun p => grade p.2 < grade p.1) with hPlt
  set Peq := P.filter (fun p => grade p.2 = grade p.1) with hPeq
  -- sum of fiber sizes counts same-sigma ordered pairs
  have hsum : ∑ w ∈ words n, F n w = P.card := by
    calc ∑ w ∈ words n, F n w
        = ∑ w ∈ words n, ∑ u ∈ words n,
            (if sigma u = sigma w then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [F, fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ p ∈ words n ×ˢ words n,
            (if sigma p.2 = sigma p.1 then 1 else 0) :=
          (Finset.sum_product' _ _ _).symm
      _ = P.card := by rw [hP, Finset.card_eq_sum_ones, Finset.sum_filter]
  -- partition pairs by grade comparison
  have hpart : P.card = Peq.card + Pgt.card + Plt.card := by
    have h1 : P.card = Pgt.card +
        (P.filter (fun p => ¬ grade p.1 < grade p.2)).card := by
      rw [hPgt, Finset.card_filter_add_card_filter_not]
    have h2 : (P.filter (fun p => ¬ grade p.1 < grade p.2)).card =
        Peq.card + Plt.card := by
      have heq : (P.filter (fun p => ¬ grade p.1 < grade p.2)).filter
            (fun p => grade p.2 = grade p.1) = Peq := by
        ext p
        simp only [hPeq, Finset.mem_filter]
        constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
      have hlt : (P.filter (fun p => ¬ grade p.1 < grade p.2)).filter
            (fun p => ¬ grade p.2 = grade p.1) = Plt := by
        ext p
        simp only [hPlt, Finset.mem_filter]
        constructor
        · intro h; exact ⟨h.1.1, by omega⟩
        · intro h; exact ⟨⟨h.1, by omega⟩, by omega⟩
      have h := Finset.card_filter_add_card_filter_not
        (s := P.filter (fun p => ¬ grade p.1 < grade p.2))
        (fun p => grade p.2 = grade p.1)
      rw [heq, hlt] at h
      omega
    omega
  -- equal-grade same-sigma pairs are exactly the diagonal
  have hdiag : Peq.card = 2 ^ n := by
    have hset : Peq = (words n).image (fun w => (w, w)) := by
      ext ⟨a, b⟩
      constructor
      · intro h
        rw [hPeq, Finset.mem_filter] at h
        obtain ⟨hP', hg⟩ := h
        rw [hP, Finset.mem_filter, Finset.mem_product] at hP'
        obtain ⟨⟨ha, hb⟩, hσ⟩ := hP'
        have hEq : b = a := sigma_grade_injective hb ha hσ hg
        subst hEq
        exact Finset.mem_image.mpr ⟨b, ha, rfl⟩
      · intro h
        obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp h
        simp only [Prod.mk.injEq] at hww
        obtain ⟨rfl, rfl⟩ := hww
        rw [hPeq, hP]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hw, hw⟩, rfl⟩, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Prod.fst h
      simpa using this), card_words]
  -- swap bijection between the two strict comparisons
  have hswap : Plt.card = Pgt.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      rw [hPlt, Finset.mem_filter] at hp
      rw [hPgt, Finset.mem_filter]
      obtain ⟨hpP, hlt⟩ := hp
      rw [hP, Finset.mem_filter, Finset.mem_product] at hpP
      constructor
      · rw [hP, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hpP.1.2, hpP.1.1⟩, hpP.2.symm⟩
      · exact hlt
    · intro p _ q _ h
      have h2 := congrArg Prod.swap h
      simpa using h2
    · intro p hp
      rw [hPgt, Finset.mem_filter] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      rw [hPlt, Finset.mem_filter]
      obtain ⟨hpP, hlt⟩ := hp
      rw [hP, Finset.mem_filter, Finset.mem_product] at hpP
      constructor
      · rw [hP, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hpP.1.2, hpP.1.1⟩, hpP.2.symm⟩
      · exact hlt
  -- strict pairs counted by grade gap
  have hgap : Pgt.card = ∑ l ∈ Finset.Icc 1 n, donorPairs n l := by
    have hmaps : ∀ p ∈ Pgt, grade p.2 - grade p.1 ∈ Finset.Icc 1 n := by
      intro p hp
      rw [hPgt, Finset.mem_filter] at hp
      obtain ⟨hpP, hlt⟩ := hp
      rw [hP, Finset.mem_filter, Finset.mem_product] at hpP
      have hle := grade_le_of_mem hpP.1.2
      simp only [Finset.mem_Icc]
      omega
    calc Pgt.card = ∑ _p ∈ Pgt, 1 := Finset.card_eq_sum_ones Pgt
      _ = ∑ l ∈ Finset.Icc 1 n,
            ∑ _p ∈ Pgt.filter (fun p => grade p.2 - grade p.1 = l), 1 :=
          (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)).symm
      _ = ∑ l ∈ Finset.Icc 1 n, donorPairs n l := by
          apply Finset.sum_congr rfl
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          rw [(Finset.card_eq_sum_ones _).symm, donorPairs]
          congr 1
          ext p
          simp only [hPgt, hP, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨⟨hw, hu⟩, hσ⟩, hlt⟩, hdiff⟩
            refine ⟨⟨hw, hu⟩, hσ, by omega⟩
          · rintro ⟨⟨hw, hu⟩, hσ, hg⟩
            refine ⟨⟨⟨⟨hw, hu⟩, hσ⟩, by omega⟩, by omega⟩
  omega

/-- `E[F] = 1 + 2 * ∑ l, p l` for a uniform word of length `n`, where
`p l = donorPairs n l / 2^n` is the donor-at-gap-`l` probability
(gaps `l > n` contribute `0` since grades lie in `[0, n]`). -/
theorem expectation_fiber (n : Nat) :
    (∑ w ∈ words n, (F n w : ℚ)) / 2 ^ n =
      1 + 2 * ∑ l ∈ Finset.Icc 1 n, (donorPairs n l : ℚ) / 2 ^ n := by
  have h := sum_fiber_eq n
  have hq : (∑ w ∈ words n, (F n w : ℚ)) =
      2 ^ n + 2 * ∑ l ∈ Finset.Icc 1 n, (donorPairs n l : ℚ) := by
    exact_mod_cast h
  rw [hq, ← Finset.sum_div]
  have hpow : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

#print axioms eval_injective
#print axioms fiber_even
#print axioms toggle_grade_of_maximal
#print axioms sum_inv_fiber
#print axioms sum_fiber_eq
#print axioms expectation_fiber


end SignatureFiber
