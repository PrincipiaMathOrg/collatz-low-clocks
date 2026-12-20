import Collatz.Ledger.CycleFormula
import Mathlib.Tactic


/-!
# Carrier minimum divisibility for a contracting repeated stretch

Let `v` be a valuation word (`|v| = L`, every letter `≥ 1`), `P = 3 ^ L`, `Q = 2 ^ v.sum`, and let a
site `y` run the affine relations of `v ^ m` (`AffineWord`, the ledger's word dynamics).  Write
`x` for the site of copy `m` at phase `φ` (`0 ≤ φ < L`, index `(m-1) * L + φ`), `w` for the
rotation `v.drop φ ++ v.take φ` of `v` at `φ`, and
`N = cycleDenominator w * x - wordNumerator w = (Q - P) * x - C'`
for the defect of `x` under that rotation.  With `m = k + 1`:

* `carrier_dvd` : `P ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum ∣ N`, with no positivity, oddness or
  contraction hypothesis at all;
* `carrier_pos` : `0 < N`, **given** that the entrance site `y` lies strictly above the rational
  root `cycleRoot v` of the word;
* `carrier_min` : `P ^ k * 2 ^ L < Q * x`, the carrier minimum, under the same hypothesis.
  In logarithms this is `v.sum > (k * log 2 3 + 1) * L - log 2 x`.

The delegated statement asserted `0 < N` and the corollary with no root hypothesis.  Both are false
as stated, and `root_hypothesis_necessary` is the exact counterexample: `v = [2]`, `y = 1`, `m = 2`,
`φ = 0`, where `N = 0` and the corollary reads `6 < 4`.  That is the trivial cycle `1 → 1`, the one
site sitting exactly on `cycleRoot [2] = 1`.  `defect_eq_descent` and `defect_pos_iff_descent`
identify the repaired hypothesis with strict descent of the phase chain across one copy, which is
what "contracting" means for the stretch, and `defect_pos_iff_root_lt` states it as `cycleRoot v < y`.

Hypotheses kept because the prose states them and not consumed by these proofs: `1 ≤ k` (the prose's
`m ≥ 2`) and `3 ^ v.length < 2 ^ v.sum` (the prose's `Q > P`); everything below holds verbatim for
`k = 0` and for expanding words.  The letters-`≥ 1` hypothesis and `0 < y` are load-bearing, used in
`carrier_min`.
-/

namespace CollatzConjecture

namespace CarrierMinimumDivisibility

/-- `repWord v k` is the word `v ^ k`. -/
def repWord (v : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => v ++ repWord v k

/-- The signed defect of the site `t` under the word `w`: `(Q - P) * t - C_w`. -/
def defect (w : List ℕ) (t : ℤ) : ℤ := cycleDenominator w * t - (wordNumerator w : ℤ)

theorem defect_eq (w : List ℕ) (t : ℤ) :
    defect w t = cycleDenominator w * t - (wordNumerator w : ℤ) := rfl

/-- Restatements of the imported definitions, so that no foreign equation lemma is generated. -/
private theorem den_eq (w : List ℕ) :
    cycleDenominator w = (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length := rfl

private theorem root_eq (w : List ℕ) :
    cycleRoot w = (wordNumerator w : ℚ) / (cycleDenominator w : ℚ) := rfl

private theorem wn_nil : wordNumerator [] = 0 := rfl

private theorem wn_two : wordNumerator ([2] : List ℕ) = 1 := rfl

/-! ### Word bookkeeping -/

private theorem repWord_sum (v : List ℕ) (k : ℕ) : (repWord v k).sum = k * v.sum := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    show (v ++ repWord v k).sum = _
    rw [List.sum_append, ih]; ring

private theorem repWord_length (v : List ℕ) (k : ℕ) : (repWord v k).length = k * v.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    show (v ++ repWord v k).length = _
    rw [List.length_append, ih]; ring

private theorem repWord_succ_right (v : List ℕ) (k : ℕ) :
    repWord v k ++ v = repWord v (k + 1) := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    show (v ++ repWord v k) ++ v = v ++ repWord v (k + 1)
    rw [List.append_assoc, ih]

private theorem sum_take_drop (v : List ℕ) (φ : ℕ) :
    (v.take φ).sum + (v.drop φ).sum = v.sum := by
  have h0 : ((v.take φ) ++ (v.drop φ)).sum = v.sum := by rw [List.take_append_drop]
  rwa [List.sum_append] at h0

private theorem length_take_drop (v : List ℕ) (φ : ℕ) :
    (v.take φ).length + (v.drop φ).length = v.length := by
  have h0 : ((v.take φ) ++ (v.drop φ)).length = v.length := by rw [List.take_append_drop]
  rwa [List.length_append] at h0

private theorem take_length (v : List ℕ) {φ : ℕ} (hφ : φ ≤ v.length) :
    (v.take φ).length = φ := by
  rw [List.length_take]; omega

/-- Chaining the affine relations of two words. -/
theorem affineWord_append {u w : List ℕ} {x y z : ℕ} (h1 : AffineWord u x y) :
    AffineWord w y z → AffineWord (u ++ w) x z := by
  induction h1 with
  | nil x => intro h; simpa using h
  | @cons a u x y' z' hstep _ ih => intro h; exact AffineWord.cons hstep (ih h)

/-- Sites reached from a positive site stay positive. -/
theorem affineWord_pos {w : List ℕ} {x z : ℕ} (h : AffineWord w x z) (hx : 0 < x) : 0 < z := by
  induction h with
  | nil x => exact hx
  | @cons a u x y' z' hstep _ ih =>
    refine ih ?_
    rcases Nat.eq_zero_or_pos y' with hy | hy
    · rw [hy, mul_zero] at hstep; omega
    · exact hy

private theorem length_le_sum {l : List ℕ} (h : ∀ a ∈ l, 1 ≤ a) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := h a (by simp)
    have ht : t.length ≤ t.sum := ih fun b hb => h b (by simp [hb])
    simp only [List.length_cons, List.sum_cons]
    omega

/-! ### The two algebraic identities -/

private theorem affine_formulaZ {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    (2 : ℤ) ^ w.sum * (y : ℤ) = (3 : ℤ) ^ w.length * (x : ℤ) + (wordNumerator w : ℤ) := by
  exact_mod_cast affineWord_formula h

/-- The affine constant of `v ^ k`, paired with the denominator of `v`. -/
theorem den_mul_wordNumerator_repWord (v : List ℕ) (k : ℕ) :
    cycleDenominator v * (wordNumerator (repWord v k) : ℤ)
      = (((2 : ℤ) ^ v.sum) ^ k - ((3 : ℤ) ^ v.length) ^ k) * (wordNumerator v : ℤ) := by
  induction k with
  | zero => simp [repWord, wn_nil]
  | succ k ih =>
    have h1 : wordNumerator (repWord v (k + 1))
        = 3 ^ (repWord v k).length * wordNumerator v
          + 2 ^ v.sum * wordNumerator (repWord v k) := by
      show wordNumerator (v ++ repWord v k) = _
      rw [wordNumerator_append]
    have h2 : ((3 : ℤ)) ^ (repWord v k).length = ((3 : ℤ) ^ v.length) ^ k := by
      rw [repWord_length, mul_comm, pow_mul]
    have hA : (wordNumerator (repWord v (k + 1)) : ℤ)
        = ((3 : ℤ) ^ v.length) ^ k * (wordNumerator v : ℤ)
          + (2 : ℤ) ^ v.sum * (wordNumerator (repWord v k) : ℤ) := by
      rw [h1]; push_cast; rw [h2]
    rw [den_eq] at ih ⊢
    rw [hA, pow_succ, pow_succ]
    linear_combination (2 : ℤ) ^ v.sum * ih

/-- Transport of the defect across `m` copies of the word. -/
theorem defect_transport {v : List ℕ} {m : ℕ} {y u : ℕ} (h : AffineWord (repWord v m) y u) :
    ((2 : ℤ) ^ v.sum) ^ m * defect v (u : ℤ) = ((3 : ℤ) ^ v.length) ^ m * defect v (y : ℤ) := by
  have hf := affine_formulaZ h
  rw [repWord_sum, repWord_length, mul_comm m v.sum, mul_comm m v.length, pow_mul, pow_mul] at hf
  have hw := den_mul_wordNumerator_repWord v m
  rw [den_eq] at hw
  rw [defect_eq, defect_eq, den_eq]
  linear_combination ((2 : ℤ) ^ v.sum - (3 : ℤ) ^ v.length) * hf + hw

/-- The rotation identity: the defect of the closing site under `v` and the defect of the phase-`φ`
site under the rotation of `v` at `φ` differ by explicit monomial factors. -/
theorem rotation_identity (v : List ℕ) (φ : ℕ) {x u : ℕ} (h : AffineWord (v.drop φ) x u) :
    (2 : ℤ) ^ (v.drop φ).sum * defect v (u : ℤ)
      = (3 : ℤ) ^ (v.drop φ).length * defect (v.drop φ ++ v.take φ) (x : ℤ) := by
  have hsum := sum_take_drop v φ
  have hlen := length_take_drop v φ
  have hv : (wordNumerator v : ℤ)
      = (3 : ℤ) ^ (v.drop φ).length * (wordNumerator (v.take φ) : ℤ)
        + (2 : ℤ) ^ (v.take φ).sum * (wordNumerator (v.drop φ) : ℤ) := by
    have h0 : wordNumerator (v.take φ ++ v.drop φ) = wordNumerator v := by
      rw [List.take_append_drop]
    rw [wordNumerator_append] at h0
    rw [← h0]; push_cast; ring
  have hr : (wordNumerator (v.drop φ ++ v.take φ) : ℤ)
      = (3 : ℤ) ^ (v.take φ).length * (wordNumerator (v.drop φ) : ℤ)
        + (2 : ℤ) ^ (v.drop φ).sum * (wordNumerator (v.take φ) : ℤ) := by
    rw [wordNumerator_append]; push_cast; ring
  have hh := affine_formulaZ h
  rw [defect_eq, defect_eq, den_eq, den_eq, List.sum_append, List.length_append,
    ← hsum, ← hlen, pow_add, pow_add, pow_add, pow_add, hv, hr]
  linear_combination
    ((2 : ℤ) ^ (v.take φ).sum * (2 : ℤ) ^ (v.drop φ).sum
      - (3 : ℤ) ^ (v.take φ).length * (3 : ℤ) ^ (v.drop φ).length) * hh

/-! ### The carrier row -/

private theorem coprime_pow (L S k : ℕ) :
    IsCoprime (((3 : ℤ) ^ L) ^ k) (((2 : ℤ) ^ S) ^ k) := by
  have h : IsCoprime (3 : ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  exact (h.pow).pow

/-- **Carrier minimum divisibility.**  `y` runs the affine relations of `v ^ (k+1)`, split at the
site `x` of the last copy at phase `φ`.  Then `P ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum` divides the
defect of `x` under the rotation of `v` at `φ`.  No positivity, oddness or contraction hypothesis. -/
theorem carrier_dvd {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hφ : φ < v.length)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum
      ∣ defect (v.drop φ ++ v.take φ) (x : ℤ) := by
  have hfull : AffineWord (repWord v (k + 1)) y u := by
    have h := affineWord_append h1 h2
    rwa [List.append_assoc, List.take_append_drop, repWord_succ_right] at h
  have hT := defect_transport hfull
  have hco := coprime_pow v.length v.sum (k + 1)
  have hdvd : ((3 : ℤ) ^ v.length) ^ (k + 1) ∣ defect v (u : ℤ) :=
    hco.dvd_of_dvd_mul_left ⟨defect v (y : ℤ), hT⟩
  obtain ⟨K, hK⟩ := hdvd
  have hR := rotation_identity v φ h2
  have hlen : (v.drop φ).length + φ = v.length := by
    have h0 := length_take_drop v φ
    rw [take_length v hφ.le] at h0; omega
  have hsplit : ((3 : ℤ) ^ v.length) ^ (k + 1)
      = (3 : ℤ) ^ (v.drop φ).length * (((3 : ℤ) ^ v.length) ^ k * 3 ^ φ) := by
    rw [pow_succ, ← hlen, pow_add]; ring
  refine ⟨K, ?_⟩
  have hne : ((3 : ℤ) ^ (v.drop φ).length) ≠ 0 := by positivity
  refine mul_left_cancel₀ hne ?_
  rw [← hR, hK, hsplit]
  ring

/-- The same conclusion with the defect written out. -/
theorem carrier_dvd_explicit {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hφ : φ < v.length)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum
      ∣ ((2 : ℤ) ^ v.sum - (3 : ℤ) ^ v.length) * (x : ℤ)
          - (wordNumerator (v.drop φ ++ v.take φ) : ℤ) := by
  have h := carrier_dvd hφ h1 h2
  have hsum := sum_take_drop v φ
  have hlen := length_take_drop v φ
  rw [defect_eq, den_eq, List.sum_append, List.length_append,
    show (v.drop φ).sum + (v.take φ).sum = v.sum by omega,
    show (v.drop φ).length + (v.take φ).length = v.length by omega] at h
  exact h

/-! ### The root hypothesis, and what it is -/

/-- The defect at a site is `Q` times the drop of the site across one copy of the word, so
`0 < defect v y` says exactly that the stretch strictly descends at phase `0`. -/
theorem defect_eq_descent {v : List ℕ} {y a : ℕ} (h : AffineWord v y a) :
    defect v (y : ℤ) = (2 : ℤ) ^ v.sum * ((y : ℤ) - (a : ℤ)) := by
  have hf := affine_formulaZ h
  rw [defect_eq, den_eq]
  linear_combination hf

theorem defect_pos_iff_descent {v : List ℕ} {y a : ℕ} (h : AffineWord v y a) :
    0 < defect v (y : ℤ) ↔ a < y := by
  have hq : (0 : ℤ) < (2 : ℤ) ^ v.sum := by positivity
  rw [defect_eq_descent h]
  constructor
  · intro hp
    by_contra hc
    have hya : (y : ℤ) - (a : ℤ) ≤ 0 := by
      have : (y : ℤ) ≤ (a : ℤ) := by exact_mod_cast Nat.le_of_not_lt hc
      omega
    have := mul_le_mul_of_nonneg_left hya hq.le
    linarith
  · intro hp
    have hya : (0 : ℤ) < (y : ℤ) - (a : ℤ) := by
      have : (a : ℤ) < (y : ℤ) := by exact_mod_cast hp
      omega
    exact mul_pos hq hya

/-- `0 < defect v y` is `cycleRoot v < y`. -/
theorem defect_pos_iff_root_lt {v : List ℕ} {y : ℕ} (hd : 0 < cycleDenominator v) :
    0 < defect v (y : ℤ) ↔ cycleRoot v < (y : ℚ) := by
  have hdq : (0 : ℚ) < (cycleDenominator v : ℚ) := by exact_mod_cast hd
  rw [root_eq, div_lt_iff₀ hdq, defect_eq,
    show ((y : ℚ) * (cycleDenominator v : ℚ)) = ((cycleDenominator v * (y : ℤ) : ℤ) : ℚ) by
      push_cast; ring,
    show ((wordNumerator v : ℚ)) = ((wordNumerator v : ℤ) : ℚ) by push_cast; ring,
    Int.cast_lt]
  omega

/-- **Positivity of the carrier defect**, given that the entrance site is strictly above the
rational root of the word. -/
theorem carrier_pos {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hφ : φ < v.length)
    (hroot : 0 < defect v (y : ℤ))
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    0 < defect (v.drop φ ++ v.take φ) (x : ℤ) := by
  have hfull : AffineWord (repWord v (k + 1)) y u := by
    have h := affineWord_append h1 h2
    rwa [List.append_assoc, List.take_append_drop, repWord_succ_right] at h
  have hT := defect_transport hfull
  have hQ : (0 : ℤ) < ((2 : ℤ) ^ v.sum) ^ (k + 1) := by positivity
  have hP : (0 : ℤ) < ((3 : ℤ) ^ v.length) ^ (k + 1) := by positivity
  have hu : 0 < defect v (u : ℤ) := by
    by_contra hc
    push_neg at hc
    have hle := mul_le_mul_of_nonneg_left hc hQ.le
    rw [mul_zero, hT] at hle
    have := mul_pos hP hroot
    linarith
  have hR := rotation_identity v φ h2
  have h3 : (0 : ℤ) < (3 : ℤ) ^ (v.drop φ).length := by positivity
  have h2' : (0 : ℤ) < (2 : ℤ) ^ (v.drop φ).sum := by positivity
  by_contra hc
  push_neg at hc
  have hle := mul_le_mul_of_nonneg_left hc h3.le
  rw [mul_zero, ← hR] at hle
  have := mul_pos h2' hu
  linarith

/-- **The carrier minimum.**  `Q * x` exceeds `P ^ k * 2 ^ L` at the site of the last copy at any
phase, given the root hypothesis. -/
theorem carrier_min {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 1 ≤ k) (hφ : φ < v.length)
    (hletters : ∀ a ∈ v, 1 ≤ a) (hcontract : (3 : ℤ) ^ v.length < (2 : ℤ) ^ v.sum)
    (hy : 0 < y) (hroot : 0 < defect v (y : ℤ))
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 2 ^ v.length < (2 : ℤ) ^ v.sum * (x : ℤ) := by
  have hN := carrier_pos hφ hroot h1 h2
  have hle : ((3 : ℤ) ^ v.length) ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum
      ≤ defect (v.drop φ ++ v.take φ) (x : ℤ) := Int.le_of_dvd hN (carrier_dvd hφ h1 h2)
  have hsum := sum_take_drop v φ
  have hlen := length_take_drop v φ
  have htakelen : (v.take φ).length = φ := take_length v hφ.le
  have hx : 0 < x := affineWord_pos h1 hy
  have hwn : 0 < wordNumerator (v.drop φ ++ v.take φ) := by
    refine wordNumerator_pos ?_
    intro hnil
    have h0 : (v.drop φ ++ v.take φ).length = 0 := by rw [hnil]; rfl
    rw [List.length_append] at h0
    omega
  have hNlt : defect (v.drop φ ++ v.take φ) (x : ℤ) < (2 : ℤ) ^ v.sum * (x : ℤ) := by
    have hxz : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
    have hwz : (0 : ℤ) < (wordNumerator (v.drop φ ++ v.take φ) : ℤ) := by exact_mod_cast hwn
    have hpz : (0 : ℤ) < (3 : ℤ) ^ v.length := by positivity
    rw [defect_eq, den_eq, List.sum_append, List.length_append,
      show (v.drop φ).sum + (v.take φ).sum = v.sum by omega,
      show (v.drop φ).length + (v.take φ).length = v.length by omega]
    linarith [mul_pos hpz hxz]
  have hdroplen : (v.drop φ).length ≤ (v.drop φ).sum :=
    length_le_sum (fun a ha => hletters a (List.mem_of_mem_drop ha))
  have hpow2 : (2 : ℤ) ^ v.length ≤ 3 ^ φ * 2 ^ (v.drop φ).sum := by
    have e1 : (2 : ℤ) ^ v.length = 2 ^ φ * 2 ^ (v.drop φ).length := by
      rw [← pow_add, show φ + (v.drop φ).length = v.length by omega]
    rw [e1]
    gcongr <;> norm_num
  have hPk : (0 : ℤ) < ((3 : ℤ) ^ v.length) ^ k := by positivity
  calc ((3 : ℤ) ^ v.length) ^ k * 2 ^ v.length
      ≤ ((3 : ℤ) ^ v.length) ^ k * (3 ^ φ * 2 ^ (v.drop φ).sum) :=
        mul_le_mul_of_nonneg_left hpow2 hPk.le
    _ = ((3 : ℤ) ^ v.length) ^ k * 3 ^ φ * 2 ^ (v.drop φ).sum := by ring
    _ ≤ defect (v.drop φ ++ v.take φ) (x : ℤ) := hle
    _ < (2 : ℤ) ^ v.sum * (x : ℤ) := hNlt

/-- The root hypothesis of `carrier_pos` and `carrier_min` cannot be dropped: at the trivial cycle
`1 → 1` with `v = [2]`, `m = 2` (`k = 1`), `φ = 0`, the defect is `0` and the carrier minimum reads
`6 < 4`. -/
theorem root_hypothesis_necessary :
    AffineWord (repWord [2] 1 ++ List.take 0 [2]) 1 1 ∧
    AffineWord (List.drop 0 [2]) 1 1 ∧
    defect (List.drop 0 ([2] : List ℕ) ++ List.take 0 ([2] : List ℕ)) (1 : ℤ) = 0 ∧
    defect ([2] : List ℕ) (1 : ℤ) = 0 ∧
    ¬ (((3 : ℤ) ^ ([2] : List ℕ).length) ^ 1 * 2 ^ ([2] : List ℕ).length
        < (2 : ℤ) ^ ([2] : List ℕ).sum * (1 : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show AffineWord [2] 1 1
    exact AffineWord.cons (by norm_num) (AffineWord.nil 1)
  · show AffineWord [2] 1 1
    exact AffineWord.cons (by norm_num) (AffineWord.nil 1)
  · show defect ([2] : List ℕ) (1 : ℤ) = 0
    rw [defect_eq, den_eq, wn_two]
    norm_num
  · rw [defect_eq, den_eq, wn_two]
    norm_num
  · norm_num

end CarrierMinimumDivisibility

end CollatzConjecture
