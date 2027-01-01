import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseSeqAssembly

/-!
# Five-order reduction for the Q(B) four-letter step model

Part `lean-a1ad7c370e95` (thinking-e, paper n-c2c89c576a §CONSOLIDATION / ADJACENT BLOCKS).
Steps (from `SharpFourPhaseSeq.qstep`): `A : v ↦ (v-2)/2`, `C : v ↦ (v+c)/2`,
`D : v ↦ (3v+c)/2`, `E : v ↦ (3v-2)/2`, and `qbeta c l` runs the word `l` from `v = 0`.

**Main theorem** (`qbeta_le_best`, `isGreatest_best`): for every `0 ≤ c ≤ 2` and every word
`l` with letter counts `(a, g, d, e)`, `qbeta c l ≤ best c a g d e`, the largest of the five
block orders `ACDE, CDEA, DEAC, EACD, ECDA` with the same counts. The bound is attained, so
`best` is the exact maximum over all `(a+g+d+e)! / (a! g! d! e!)` words.

Proof ingredients, each a reusable lemma:
* `qbeta_append`: `qbeta (l₁ ++ l₂) = slope l₂ * qbeta l₁ + qbeta l₂` (affine composition);
* `swap_le`: the six preferred adjacent block orders `A→C, C→D, D→E, D→A, E→A, E→C` beat
  their swaps in every context (the gain is context-independent up to a positive factor);
* `consol`: `X^i G X^j` is beaten by `G X^{i+j}` or by `X^{i+j} G` (any segment `G`);
* an induction on the first letter: prepending any letter to any of the five orders is
  beaten by one of the five orders with the new counts (20 cases, each ≤ 2 moves).

Scope: abstract step model only. The remaining comparison of the five orders against
`max_s ACDE(s)` at the sharp threshold, Q(B), ChartAsk and Collatz are NOT established here.
-/

namespace SharpFourPhaseFiveOrders

open SharpFourPhaseSeq

/-- Multiplier of a step. -/
noncomputable def mult : QStep → ℝ
  | .A => 1 / 2 | .C => 1 / 2 | .D => 3 / 2 | .E => 3 / 2

/-- Additive constant of a step. -/
noncomputable def kap (c : ℝ) : QStep → ℝ
  | .A => -1 | .C => c / 2 | .D => c / 2 | .E => -1

/-- Fixed point of a step (`kap = (1 - mult) * fix`). -/
noncomputable def fix (c : ℝ) : QStep → ℝ
  | .A => -2 | .C => c | .D => -c | .E => 2

theorem qstep_eq (c : ℝ) (s : QStep) (v : ℝ) : qstep c s v = mult s * v + kap c s := by
  cases s <;> simp only [qstep, mult, kap] <;> ring

theorem kap_eq (c : ℝ) (s : QStep) : kap c s = (1 - mult s) * fix c s := by
  cases s <;> simp only [kap, mult, fix] <;> ring

theorem mult_pos (s : QStep) : 0 < mult s := by cases s <;> norm_num [mult]

/-- Total multiplier of a word. -/
noncomputable def slope (l : List QStep) : ℝ := (l.map mult).prod

@[simp] theorem slope_nil : slope [] = 1 := rfl

theorem slope_cons (s : QStep) (l : List QStep) : slope (s :: l) = mult s * slope l := by
  simp [slope]

theorem slope_append (l₁ l₂ : List QStep) : slope (l₁ ++ l₂) = slope l₁ * slope l₂ := by
  simp [slope]

theorem slope_pos (l : List QStep) : 0 < slope l := by
  induction l with
  | nil => simp
  | cons s l ih => rw [slope_cons]; exact mul_pos (mult_pos s) ih

theorem qbetaFrom_eq (c : ℝ) (l : List QStep) (v : ℝ) :
    qbetaFrom c v l = slope l * v + qbeta c l := by
  induction l generalizing v with
  | nil => simp [qbetaFrom, qbeta]
  | cons s l ih =>
    show qbetaFrom c (qstep c s v) l = _
    unfold qbeta
    show _ = _ * v + qbetaFrom c (qstep c s 0) l
    rw [ih, ih (qstep c s 0), qstep_eq, qstep_eq, slope_cons]
    ring

/-- Affine composition of words. -/
theorem qbeta_append (c : ℝ) (l₁ l₂ : List QStep) :
    qbeta c (l₁ ++ l₂) = slope l₂ * qbeta c l₁ + qbeta c l₂ := by
  rw [SharpFourPhaseSeq.qbeta_append, qbetaFrom_eq]

theorem qbeta_cons (c : ℝ) (s : QStep) (l : List QStep) :
    qbeta c (s :: l) = slope l * kap c s + qbeta c l := by
  have h := qbeta_append c [s] l
  simp only [List.singleton_append] at h
  rw [h]
  congr 1
  show slope l * qbetaFrom c (qstep c s 0) [] = _
  simp [qbetaFrom, qstep_eq]

/-- A block `x^n`. -/
abbrev blk (x : QStep) (n : ℕ) : List QStep := List.replicate n x

theorem slope_blk (x : QStep) (n : ℕ) : slope (blk x n) = mult x ^ n := by
  simp [slope, blk, List.map_replicate, List.prod_replicate]

theorem qbeta_blk (c : ℝ) (x : QStep) (n : ℕ) :
    qbeta c (blk x n) = (1 - mult x ^ n) * fix c x := by
  induction n with
  | zero => simp [qbeta, qbetaFrom, blk]
  | succ n ih =>
    have h : blk x (n + 1) = blk x n ++ [x] := by simp [blk, List.replicate_succ']
    have h1 : slope [x] = mult x := by simp [slope]
    have h2 : qbeta c [x] = kap c x := by rw [qbeta_cons]; simp [qbeta, qbetaFrom]
    rw [h, qbeta_append, ih, h1, h2, kap_eq, pow_succ]
    ring

/-- Context lemma: replacing a segment by one of equal slope and larger value increases the
value of the whole word. -/
theorem ctx_le (c : ℝ) {M M' : List QStep} (P S : List QStep) (hs : slope M = slope M')
    (h : qbeta c M ≤ qbeta c M') : qbeta c (P ++ (M ++ S)) ≤ qbeta c (P ++ (M' ++ S)) := by
  simp only [qbeta_append, slope_append, hs]
  have := slope_pos S
  nlinarith

/-- Two-block swap identity. -/
theorem swap_diff (c : ℝ) (x y : QStep) (i j : ℕ) :
    qbeta c (blk x i ++ blk y j) - qbeta c (blk y j ++ blk x i)
      = (1 - mult x ^ i) * (mult y ^ j - 1) * (fix c x - fix c y) := by
  rw [qbeta_append, qbeta_append, qbeta_blk, qbeta_blk, slope_blk, slope_blk]
  ring

theorem half_pow_le (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem three_half_pow_ge (n : ℕ) : 1 ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)

/-- The six preferred adjacent orders (`x` before `y`). -/
def Pref : QStep → QStep → Prop
  | .A, .C => True | .C, .D => True | .D, .E => True
  | .D, .A => True | .E, .A => True | .E, .C => True
  | _, _ => False

theorem swap_gain_nonneg (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) {x y : QStep} (hp : Pref x y)
    (i j : ℕ) : 0 ≤ (1 - mult x ^ i) * (mult y ^ j - 1) * (fix c x - fix c y) := by
  have h1 := half_pow_le i; have h2 := half_pow_le j
  have h3 := three_half_pow_ge i; have h4 := three_half_pow_ge j
  cases x <;> cases y <;> simp only [Pref] at hp <;> simp only [mult, fix]
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)

/-- **Swap lemma**: a preferred adjacent order beats its swap in every context. -/
theorem swap_le (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) {x y : QStep} (hp : Pref x y)
    (i j : ℕ) (P S : List QStep) :
    qbeta c (P ++ (blk y j ++ (blk x i ++ S))) ≤ qbeta c (P ++ (blk x i ++ (blk y j ++ S))) := by
  have h := ctx_le c (M := blk y j ++ blk x i) (M' := blk x i ++ blk y j) P S
    (by rw [slope_append, slope_append, mul_comm])
    (by have := swap_diff c x y i j; have := swap_gain_nonneg c hc0 hc2 hp i j; linarith)
  simpa [List.append_assoc] using h

theorem pow_side (x : QStep) (i j : ℕ) : 0 ≤ (1 - mult x ^ i) * (1 - mult x ^ j) := by
  cases x <;> simp only [mult]
  · exact mul_nonneg (by linarith [half_pow_le i]) (by linarith [half_pow_le j])
  · exact mul_nonneg (by linarith [half_pow_le i]) (by linarith [half_pow_le j])
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [three_half_pow_ge i])
      (by linarith [three_half_pow_ge j])
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [three_half_pow_ge i])
      (by linarith [three_half_pow_ge j])

/-- **Consolidation**: `X^i G X^j` is beaten by `G X^(i+j)` or by `X^(i+j) G`. -/
theorem consol_or (c : ℝ) (x : QStep) (i j : ℕ) (G : List QStep) :
    qbeta c (blk x i ++ (G ++ blk x j)) ≤ qbeta c (G ++ blk x (i + j)) ∨
      qbeta c (blk x i ++ (G ++ blk x j)) ≤ qbeta c (blk x (i + j) ++ G) := by
  simp only [qbeta_append, slope_append, slope_blk, qbeta_blk, pow_add]
  have hpq := pow_side x i j
  have hq : 0 ≤ mult x ^ j := pow_nonneg (le_of_lt (mult_pos x)) j
  generalize mult x ^ i = p at hpq ⊢
  generalize mult x ^ j = q at hpq hq ⊢
  generalize slope G = Q
  generalize qbeta c G = g
  generalize fix c x = f
  have e1 : Q * q * ((1 - p) * f) + (q * g + (1 - q) * f) - (p * q * g + (1 - p * q) * f)
      = q * (1 - p) * (g - (1 - Q) * f) := by ring
  have e2 : Q * q * ((1 - p) * f) + (q * g + (1 - q) * f) - (Q * ((1 - p * q) * f) + g)
      = -((1 - q) * (g - (1 - Q) * f)) := by ring
  have hprod : (q * (1 - p) * (g - (1 - Q) * f)) * (-((1 - q) * (g - (1 - Q) * f)))
      = -(q * ((1 - p) * (1 - q)) * (g - (1 - Q) * f) ^ 2) := by ring
  have hnn : 0 ≤ q * ((1 - p) * (1 - q)) * (g - (1 - Q) * f) ^ 2 :=
    mul_nonneg (mul_nonneg hq hpq) (sq_nonneg _)
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have k1 : 0 < q * (1 - p) * (g - (1 - Q) * f) := by linarith
  have k2 : 0 < -((1 - q) * (g - (1 - Q) * f)) := by linarith
  have := mul_pos k1 k2
  linarith

/-- Consolidation in context. -/
theorem consol_le (c : ℝ) (x : QStep) (i j : ℕ) (G P S : List QStep) (B : ℝ)
    (h1 : qbeta c (P ++ (G ++ (blk x (i + j) ++ S))) ≤ B)
    (h2 : qbeta c (P ++ (blk x (i + j) ++ (G ++ S))) ≤ B) :
    qbeta c (P ++ (blk x i ++ (G ++ (blk x j ++ S)))) ≤ B := by
  have hs1 : slope (blk x i ++ (G ++ blk x j)) = slope (G ++ blk x (i + j)) := by
    simp only [slope_append, slope_blk, pow_add]; ring
  have hs2 : slope (blk x i ++ (G ++ blk x j)) = slope (blk x (i + j) ++ G) := by
    simp only [slope_append, slope_blk, pow_add]; ring
  rcases consol_or c x i j G with h | h
  · have := ctx_le c P S hs1 h
    simp only [List.append_assoc] at this
    linarith
  · have := ctx_le c P S hs2 h
    simp only [List.append_assoc] at this
    linarith

/-! ## The five orders -/

open QStep

/-- `ACDE`. -/
abbrev o1 (a g d e : ℕ) : List QStep := blk A a ++ (blk C g ++ (blk D d ++ blk E e))
/-- `CDEA`. -/
abbrev o2 (a g d e : ℕ) : List QStep := blk C g ++ (blk D d ++ (blk E e ++ blk A a))
/-- `DEAC`. -/
abbrev o3 (a g d e : ℕ) : List QStep := blk D d ++ (blk E e ++ (blk A a ++ blk C g))
/-- `EACD`. -/
abbrev o4 (a g d e : ℕ) : List QStep := blk E e ++ (blk A a ++ (blk C g ++ blk D d))
/-- `ECDA`. -/
abbrev o5 (a g d e : ℕ) : List QStep := blk E e ++ (blk C g ++ (blk D d ++ blk A a))

/-- The best of the five block orders with counts `(a, g, d, e)`. -/
noncomputable def best (c : ℝ) (a g d e : ℕ) : ℝ :=
  max (max (max (max (qbeta c (o1 a g d e)) (qbeta c (o2 a g d e))) (qbeta c (o3 a g d e)))
    (qbeta c (o4 a g d e))) (qbeta c (o5 a g d e))

theorem le1 (c : ℝ) (a g d e : ℕ) : qbeta c (o1 a g d e) ≤ best c a g d e := by
  unfold best; simp only [le_max_iff, le_refl, true_or]
theorem le2 (c : ℝ) (a g d e : ℕ) : qbeta c (o2 a g d e) ≤ best c a g d e := by
  unfold best; simp only [le_max_iff, le_refl, true_or, or_true]
theorem le3 (c : ℝ) (a g d e : ℕ) : qbeta c (o3 a g d e) ≤ best c a g d e := by
  unfold best; simp only [le_max_iff, le_refl, true_or, or_true]
theorem le4 (c : ℝ) (a g d e : ℕ) : qbeta c (o4 a g d e) ≤ best c a g d e := by
  unfold best; simp only [le_max_iff, le_refl, true_or, or_true]
theorem le5 (c : ℝ) (a g d e : ℕ) : qbeta c (o5 a g d e) ≤ best c a g d e := by
  unfold best; simp only [le_max_iff, le_refl, or_true]

theorem blk_one_cons (x : QStep) (l : List QStep) : x :: l = blk x 1 ++ l := rfl

theorem blk_succ (x : QStep) (n : ℕ) (l : List QStep) : x :: (blk x n ++ l) = blk x (n + 1) ++ l := by
  simp [blk, List.replicate_succ]

theorem one_add (n : ℕ) : 1 + n = n + 1 := Nat.add_comm 1 n

section cases
variable (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (a g d e : ℕ)
include hc0 hc2

theorem stepA : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
    qbeta c (A :: l) ≤ best c (a + 1) g d e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl)
  · rw [blk_succ]; exact le1 c _ _ _ _
  · -- A (CDE) A^a
    have := consol_le c A 1 a (blk C g ++ (blk D d ++ blk E e)) [] [] (best c (a + 1) g d e)
      (by simpa [one_add, List.append_assoc] using le2 c (a + 1) g d e)
      (by simpa [one_add, List.append_assoc] using le1 c (a + 1) g d e)
    simpa [List.append_assoc] using this
  · -- A (DE) A^a C
    have := consol_le c A 1 a (blk D d ++ blk E e) [] (blk C g) (best c (a + 1) g d e)
      (by simpa [one_add, List.append_assoc] using le3 c (a + 1) g d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := D) (y := A) trivial d (a + 1) [] (blk E e ++ blk C g)
        have s2 := swap_le c hc0 hc2 (x := E) (y := A) trivial e (a + 1) (blk D d) (blk C g)
        have := le3 c (a + 1) g d e
        simp only [List.nil_append, List.append_assoc] at s1 s2 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · -- A E A^a C D
    have := consol_le c A 1 a (blk E e) [] (blk C g ++ blk D d) (best c (a + 1) g d e)
      (by simpa [one_add, List.append_assoc] using le4 c (a + 1) g d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := E) (y := A) trivial e (a + 1) [] (blk C g ++ blk D d)
        have := le4 c (a + 1) g d e
        simp only [List.nil_append, List.append_assoc] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · -- A (ECD) A^a
    have := consol_le c A 1 a (blk E e ++ (blk C g ++ blk D d)) [] [] (best c (a + 1) g d e)
      (by simpa [one_add, List.append_assoc] using le5 c (a + 1) g d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := E) (y := A) trivial e (a + 1) [] (blk C g ++ blk D d)
        have := le4 c (a + 1) g d e
        simp only [List.nil_append, List.append_assoc, List.append_nil] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this

theorem stepC : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
    qbeta c (C :: l) ≤ best c a (g + 1) d e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl)
  · -- C A^a C^g D E
    have := consol_le c C 1 g (blk A a) [] (blk D d ++ blk E e) (best c a (g + 1) d e)
      (by simpa [one_add, List.append_assoc] using le1 c a (g + 1) d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := A) (y := C) trivial a (g + 1) [] (blk D d ++ blk E e)
        have := le1 c a (g + 1) d e
        simp only [List.nil_append, List.append_assoc] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · rw [blk_succ]; exact le2 c _ _ _ _
  · -- C (DEA) C^g
    have := consol_le c C 1 g (blk D d ++ (blk E e ++ blk A a)) [] [] (best c a (g + 1) d e)
      (by simpa [one_add, List.append_assoc] using le3 c a (g + 1) d e)
      (by simpa [one_add, List.append_assoc] using le2 c a (g + 1) d e)
    simpa [List.append_assoc] using this
  · -- C (EA) C^g D
    have := consol_le c C 1 g (blk E e ++ blk A a) [] (blk D d) (best c a (g + 1) d e)
      (by simpa [one_add, List.append_assoc] using le4 c a (g + 1) d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := E) (y := C) trivial e (g + 1) [] (blk A a ++ blk D d)
        have s2 := swap_le c hc0 hc2 (x := A) (y := C) trivial a (g + 1) (blk E e) (blk D d)
        have := le4 c a (g + 1) d e
        simp only [List.nil_append, List.append_assoc] at s1 s2 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · -- C E C^g D A
    have := consol_le c C 1 g (blk E e) [] (blk D d ++ blk A a) (best c a (g + 1) d e)
      (by simpa [one_add, List.append_assoc] using le5 c a (g + 1) d e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := E) (y := C) trivial e (g + 1) [] (blk D d ++ blk A a)
        have := le5 c a (g + 1) d e
        simp only [List.nil_append, List.append_assoc] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this

theorem stepD : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
    qbeta c (D :: l) ≤ best c a g (d + 1) e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl)
  · -- D (AC) D^d E
    have := consol_le c D 1 d (blk A a ++ blk C g) [] (blk E e) (best c a g (d + 1) e)
      (by simpa [one_add, List.append_assoc] using le1 c a g (d + 1) e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := E) (y := C) trivial e g (blk D (d + 1) ++ blk A a) []
        have s2 := swap_le c hc0 hc2 (x := E) (y := A) trivial e a (blk D (d + 1)) (blk C g)
        have := le3 c a g (d + 1) e
        simp only [List.nil_append, List.append_assoc, List.append_nil] at s1 s2 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · -- D C D^d E A
    have := consol_le c D 1 d (blk C g) [] (blk E e ++ blk A a) (best c a g (d + 1) e)
      (by simpa [one_add, List.append_assoc] using le2 c a g (d + 1) e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := C) (y := D) trivial g (d + 1) [] (blk E e ++ blk A a)
        have := le2 c a g (d + 1) e
        simp only [List.nil_append, List.append_assoc] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · rw [blk_succ]; exact le3 c _ _ _ _
  · -- D (EAC) D^d
    have := consol_le c D 1 d (blk E e ++ (blk A a ++ blk C g)) [] [] (best c a g (d + 1) e)
      (by simpa [one_add, List.append_assoc] using le4 c a g (d + 1) e)
      (by simpa [one_add, List.append_assoc] using le3 c a g (d + 1) e)
    simpa [List.append_assoc] using this
  · -- D (EC) D^d A
    have := consol_le c D 1 d (blk E e ++ blk C g) [] (blk A a) (best c a g (d + 1) e)
      (by simpa [one_add, List.append_assoc] using le5 c a g (d + 1) e)
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := A) (y := C) trivial a g (blk D (d + 1) ++ blk E e) []
        have := le3 c a g (d + 1) e
        simp only [List.nil_append, List.append_assoc, List.append_nil] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this

theorem stepE : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
    qbeta c (E :: l) ≤ best c a g d (e + 1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl)
  · -- E (ACD) E^e
    have := consol_le c E 1 e (blk A a ++ (blk C g ++ blk D d)) [] [] (best c a g d (e + 1))
      (by simpa [one_add, List.append_assoc] using le1 c a g d (e + 1))
      (by simpa [one_add, List.append_assoc] using le4 c a g d (e + 1))
    simpa [List.append_assoc] using this
  · -- E (CD) E^e A
    have := consol_le c E 1 e (blk C g ++ blk D d) [] (blk A a) (best c a g d (e + 1))
      (by simpa [one_add, List.append_assoc] using le2 c a g d (e + 1))
      (by simpa [one_add, List.append_assoc] using le5 c a g d (e + 1))
    simpa [List.append_assoc] using this
  · -- E D E^e A C
    have := consol_le c E 1 e (blk D d) [] (blk A a ++ blk C g) (best c a g d (e + 1))
      (by simpa [one_add, List.append_assoc] using le3 c a g d (e + 1))
      (by
        rw [one_add]
        have s1 := swap_le c hc0 hc2 (x := D) (y := E) trivial d (e + 1) [] (blk A a ++ blk C g)
        have := le3 c a g d (e + 1)
        simp only [List.nil_append, List.append_assoc] at s1 ⊢
        linarith)
    simpa [List.append_assoc] using this
  · rw [blk_succ]; exact le4 c _ _ _ _
  · rw [blk_succ]; exact le5 c _ _ _ _

end cases

/-- The slope of a word depends only on its counts. -/
theorem slope_counts (l : List QStep) :
    slope l = (1 / 2 : ℝ) ^ (l.count A + l.count C) * (3 / 2 : ℝ) ^ (l.count D + l.count E) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [slope_cons, ih]
    cases s <;> simp [List.count_cons, mult, pow_succ] <;> ring

theorem slope_o (a g d e : ℕ) (i : Fin 5) :
    slope ([o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e].get
      ⟨i, by simp⟩) = (1 / 2 : ℝ) ^ (a + g) * (3 / 2 : ℝ) ^ (d + e) := by
  fin_cases i <;> simp [slope_append, slope_blk, mult, pow_add] <;> ring

/-- Prepending a step to the best order. -/
theorem cons_best (c : ℝ) (s : QStep) (a g d e : ℕ) (B : ℝ)
    (hB : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
      qbeta c (s :: l) ≤ B) :
    (1 / 2 : ℝ) ^ (a + g) * (3 / 2 : ℝ) ^ (d + e) * kap c s + best c a g d e ≤ B := by
  have key : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
      (1 / 2 : ℝ) ^ (a + g) * (3 / 2 : ℝ) ^ (d + e) * kap c s + qbeta c l ≤ B := by
    intro l hl
    have h := hB l hl
    rw [qbeta_cons] at h
    have hs : slope l = (1 / 2 : ℝ) ^ (a + g) * (3 / 2 : ℝ) ^ (d + e) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [slope_append, slope_blk, mult, pow_add] <;> ring
    rw [hs] at h; linarith
  unfold best
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at key
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  simp only [← max_add_add_left, max_le_iff]
  exact ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩

/-- **Five-order reduction.** For `0 ≤ c ≤ 2`, every word is beaten by one of the five block
orders `ACDE, CDEA, DEAC, EACD, ECDA` with the same letter counts. -/
theorem qbeta_le_best (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (l : List QStep) :
    qbeta c l ≤ best c (l.count A) (l.count C) (l.count D) (l.count E) := by
  induction l with
  | nil =>
    simp only [List.count_nil]
    exact le1 c 0 0 0 0
  | cons s l ih =>
    rw [qbeta_cons, slope_counts]
    cases s
    · have h := cons_best c A _ _ _ _ _ (stepA c hc0 hc2 (l.count A) (l.count C) (l.count D) (l.count E))
      simp only [List.count_cons_self, List.count_cons_of_ne (show A ≠ C by decide),
        List.count_cons_of_ne (show A ≠ D by decide), List.count_cons_of_ne (show A ≠ E by decide)]
      linarith
    · have h := cons_best c C _ _ _ _ _ (stepC c hc0 hc2 (l.count A) (l.count C) (l.count D) (l.count E))
      simp only [List.count_cons_self, List.count_cons_of_ne (show C ≠ A by decide),
        List.count_cons_of_ne (show C ≠ D by decide), List.count_cons_of_ne (show C ≠ E by decide)]
      linarith
    · have h := cons_best c D _ _ _ _ _ (stepD c hc0 hc2 (l.count A) (l.count C) (l.count D) (l.count E))
      simp only [List.count_cons_self, List.count_cons_of_ne (show D ≠ A by decide),
        List.count_cons_of_ne (show D ≠ C by decide), List.count_cons_of_ne (show D ≠ E by decide)]
      linarith
    · have h := cons_best c E _ _ _ _ _ (stepE c hc0 hc2 (l.count A) (l.count C) (l.count D) (l.count E))
      simp only [List.count_cons_self, List.count_cons_of_ne (show E ≠ A by decide),
        List.count_cons_of_ne (show E ≠ C by decide), List.count_cons_of_ne (show E ≠ D by decide)]
      linarith

theorem count_o (a g d e : ℕ) (l : List QStep)
    (hl : l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e]) :
    l.count A = a ∧ l.count C = g ∧ l.count D = d ∧ l.count E = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;>
    simp [List.count_append, List.count_replicate]

/-- **Exact maximum.** `best c a g d e` is the greatest value of `qbeta c` over all words with
counts `(a, g, d, e)`, for `0 ≤ c ≤ 2`. -/
theorem isGreatest_best (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (a g d e : ℕ) :
    IsGreatest {y | ∃ l : List QStep, l.count A = a ∧ l.count C = g ∧ l.count D = d ∧
      l.count E = e ∧ qbeta c l = y} (best c a g d e) := by
  refine ⟨?_, ?_⟩
  · have mem : ∀ l ∈ [o1 a g d e, o2 a g d e, o3 a g d e, o4 a g d e, o5 a g d e],
        qbeta c l ∈ {y | ∃ l : List QStep, l.count A = a ∧ l.count C = g ∧ l.count D = d ∧
          l.count E = e ∧ qbeta c l = y} := by
      intro l hl
      obtain ⟨h1, h2, h3, h4⟩ := count_o a g d e l hl
      exact ⟨l, h1, h2, h3, h4, rfl⟩
    unfold best
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at mem
    obtain ⟨m1, m2, m3, m4, m5⟩ := mem
    rcases max_choice (max (max (max (qbeta c (o1 a g d e)) (qbeta c (o2 a g d e)))
      (qbeta c (o3 a g d e))) (qbeta c (o4 a g d e))) (qbeta c (o5 a g d e)) with h | h <;>
      rw [h]
    · rcases max_choice (max (max (qbeta c (o1 a g d e)) (qbeta c (o2 a g d e)))
        (qbeta c (o3 a g d e))) (qbeta c (o4 a g d e)) with h' | h' <;> rw [h']
      · rcases max_choice (max (qbeta c (o1 a g d e)) (qbeta c (o2 a g d e)))
          (qbeta c (o3 a g d e)) with h'' | h'' <;> rw [h'']
        · rcases max_choice (qbeta c (o1 a g d e)) (qbeta c (o2 a g d e)) with k | k <;>
            rw [k] <;> assumption
        · exact m3
      · exact m4
    · exact m5
  · rintro y ⟨l, h1, h2, h3, h4, rfl⟩
    have := qbeta_le_best c hc0 hc2 l
    rwa [h1, h2, h3, h4] at this

end SharpFourPhaseFiveOrders
