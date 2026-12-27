import Collatz.Ledger.MixedResiduesMore

/-!
# Soundness of an affine cell in the expanding paired map

The certificate checks a pair of affine endpoint labels after six source steps and `i`
target steps. Both arm orders are allowed. The divisibility checks justify using the
same affine label at every natural parameter in the cell.
-/

namespace CollatzConjecture.WindowPairCell

open Function

private def endpoint (k base stride : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] base, shortcutSlope k base * (stride / 2 ^ k))

private def endpointsMatch (x M a s i : ℕ) : Bool :=
  let left := endpoint 6 x M
  let right := endpoint 6 (9 * x - 1) (9 * M)
  let first := endpoint i a s
  let second := endpoint i (9 * a - 1) (9 * s)
  decide ((left = first ∧ right = second) ∨ (left = second ∧ right = first))

/-- Check the growth bounds, target residues, and straight or exchanged endpoint labels. -/
def check (x M a s i : ℕ) : Bool :=
  decide (0 < x ∧ 0 < a ∧ a % 9 = 1 ∧
    Nat.testBit 0xF9DF6A72FBF5FF76 (a % 64) = true ∧ s % 576 = 0 ∧
    2 * x ≤ a ∧ a ≤ 2 ^ 28 * x ∧ 2 * M ≤ s ∧ s ≤ 2 ^ 28 * M ∧
    i ≤ 48 ∧ 2 ^ 6 ∣ M ∧ 2 ^ i ∣ s) && endpointsMatch x M a s i

private theorem endpoint_at {k base stride : ℕ} (h : 2 ^ k ∣ stride) (t : ℕ) :
    shortcutStep^[k] (base + stride * t) =
      (endpoint k base stride).1 + (endpoint k base stride).2 * t := by
  calc
    shortcutStep^[k] (base + stride * t) =
        shortcutStep^[k] (base + 2 ^ k * ((stride / 2 ^ k) * t)) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' h]
    _ = _ := by rw [shortcutIterate_add_pow, endpoint, Nat.mul_assoc]

private theorem iterate_eq_of_endpoint_eq {k l x M a s : ℕ}
    (hM : 2 ^ k ∣ M) (hs : 2 ^ l ∣ s) (h : endpoint k x M = endpoint l a s)
    (t : ℕ) : shortcutStep^[k] (x + M * t) = shortcutStep^[l] (a + s * t) := by
  exact (endpoint_at hM t).trans
    ((congrArg (fun p : ℕ × ℕ => p.1 + p.2 * t) h).trans (endpoint_at hs t).symm)

private theorem upper_at {base : ℕ} (h : 0 < base) (stride t : ℕ) :
    9 * (base + stride * t) - 1 = (9 * base - 1) + (9 * stride) * t := by
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem mod_at {m stride : ℕ} (h : m ∣ stride) (base t : ℕ) :
    (base + stride * t) % m = base % m := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem scaled_le {c x M a s : ℕ} (ha : c * x ≤ a) (hs : c * M ≤ s)
    (t : ℕ) : c * (x + M * t) ≤ a + s * t := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc] using
    Nat.add_le_add ha (Nat.mul_le_mul_right t hs)

private theorem le_scaled {c x M a s : ℕ} (ha : a ≤ c * x) (hs : s ≤ c * M)
    (t : ℕ) : a + s * t ≤ c * (x + M * t) := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc] using
    Nat.add_le_add ha (Nat.mul_le_mul_right t hs)

private theorem invariant_iterate {P : ℕ → Prop}
    (h : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => simpa only [iterate_succ_apply'] using ih.trans (h (shortcutStep^[k] n))

private theorem paired_iff {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n))
    {k l x₀ x₁ y₀ y₁ : ℕ}
    (h₀ : shortcutStep^[k] x₀ = shortcutStep^[l] y₀)
    (h₁ : shortcutStep^[k] x₁ = shortcutStep^[l] y₁) :
    (P x₀ ↔ P x₁) ↔ (P y₀ ↔ P y₁) := by
  exact iff_congr
    ((invariant_iterate hP k x₀).trans (h₀.symm ▸ (invariant_iterate hP l y₀).symm))
    ((invariant_iterate hP k x₁).trans (h₁.symm ▸ (invariant_iterate hP l y₁).symm))

private theorem endpointsMatch_sound {x M a s i : ℕ}
    (hx : 0 < x) (ha : 0 < a) (hM : 2 ^ 6 ∣ M) (hs : 2 ^ i ∣ s)
    (h : endpointsMatch x M a s i = true) (t : ℕ) (P : ℕ → Prop)
    (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    ((P (x + M * t) ↔ P (9 * (x + M * t) - 1)) ↔
      (P (a + s * t) ↔ P (9 * (a + s * t) - 1))) := by
  simp only [endpointsMatch, decide_eq_true_eq] at h
  rw [upper_at hx M t, upper_at ha s t]
  exact h.elim
    (fun h => paired_iff hP
      (iterate_eq_of_endpoint_eq hM hs h.1 t)
      (iterate_eq_of_endpoint_eq (dvd_mul_of_dvd_right hM 9) (dvd_mul_of_dvd_right hs 9) h.2 t))
    (fun h => (paired_iff hP
      (iterate_eq_of_endpoint_eq hM (dvd_mul_of_dvd_right hs 9) h.1 t)
      (iterate_eq_of_endpoint_eq (dvd_mul_of_dvd_right hM 9) hs h.2 t)).trans iff_comm)

/-- A passing certificate supplies the stated target at every parameter in the source cell. -/
theorem check_sound {x M a s i : ℕ} (h : check x M a s i = true) (t : ℕ) :
    0 < a + s * t ∧ (a + s * t) % 9 = 1 ∧
      Nat.testBit 0xF9DF6A72FBF5FF76 ((a + s * t) % 64) = true ∧
      2 * (x + M * t) ≤ a + s * t ∧ a + s * t ≤ 2 ^ 28 * (x + M * t) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        ((P (x + M * t) ↔ P (9 * (x + M * t) - 1)) ↔
          (P (a + s * t) ↔ P (9 * (a + s * t) - 1))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, ha, ha9, hamask, hs576, hlo, hhi, hslo, hshi, _, hM, hs⟩, hmatch⟩ := h
  exact ⟨Nat.add_pos_left ha _,
    (mod_at (dvd_trans (by decide : 9 ∣ 576) (Nat.dvd_of_mod_eq_zero hs576)) a t).trans ha9,
    (mod_at (dvd_trans (by decide : 64 ∣ 576) (Nat.dvd_of_mod_eq_zero hs576)) a t).symm ▸ hamask,
    scaled_le hlo hslo t, le_scaled hhi hshi t, endpointsMatch_sound hx ha hM hs hmatch t⟩

end CollatzConjecture.WindowPairCell

#print axioms CollatzConjecture.WindowPairCell.check_sound
