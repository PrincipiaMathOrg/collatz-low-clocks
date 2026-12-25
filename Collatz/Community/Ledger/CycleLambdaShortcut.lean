import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.CycleDescentCount
import Collatz.Community.Ledger.CycleBlockCut

/-!
# The fixed-`r` bound for actual `shortcutStep` cycles

Part lean-0879740a9d87. `CycleBlockCut.cycle_word_lambda` is stated for closed `Path` words.
Here it is applied to a cycle of `shortcutStep` through an odd `n` that avoids `1`:

* `path_of_affine`: an `AffineWord` over `ℕ` is a `CycleBlockAffine.Path` over `ℤ`;
* `affine_split`, `affine_nil`, `odd_of_affine_cons`;
* `affine_iterate`: with positive exponents, `AffineWord w x z → shortcutStep^[w.sum] x = z`
  (no exactness of the exponents is needed);
* `cycle_lambda`: for `n` odd, `0 < k`, `T^[k] n = n`, `T^[i] n ≠ 1` for `i < k`, the word `w`
  of the cycle has `w.sum = k`, its entries `≠ 1` count the descents, and
  `k log 2 - w.length log 3 < CycleBlockCut.bound (descents k n) w.length`.
  The side conditions of `cycle_word_lambda` are proved: every path point is an orbit point,
  odd, `≠ 1`, and `≠ 3, 5` (both reach `1`), hence `≥ 7`; a drop exists since there are
  at least fourteen descents (`fourteen_le_descents_of_cycle`).
-/

namespace CollatzConjecture.CycleLambdaShortcut

open CycleBlockAffine

theorem path_of_affine {w : List ℕ} {x z : ℕ} (h : AffineWord w x z) :
    Path w (x : ℤ) (z : ℤ) := by
  induction h with
  | nil x => exact (path_nil _ _).2 rfl
  | cons h _ ih => exact (path_cons _ _ _ _).2 ⟨_, by exact_mod_cast h, ih⟩

theorem affine_nil {x y : ℕ} (h : AffineWord [] x y) : x = y := by
  cases h
  rfl

theorem affine_split : ∀ (A : List ℕ) {B : List ℕ} {x y : ℕ}, AffineWord (A ++ B) x y →
    ∃ m, AffineWord A x m ∧ AffineWord B m y
  | [], _, x, _, h => ⟨x, AffineWord.nil x, by simpa using h⟩
  | a :: A, B, x, y, h => by
    rw [List.cons_append] at h
    cases h with
    | cons hstep hw =>
      obtain ⟨m, h1, h2⟩ := affine_split A hw
      exact ⟨m, AffineWord.cons hstep h1, h2⟩

theorem odd_of_affine_cons {b : ℕ} {B : List ℕ} {x y : ℕ} (h : AffineWord (b :: B) x y)
    (hb : 0 < b) : x % 2 = 1 := by
  cases h with
  | cons hstep _ =>
    have h2 : 2 ∣ 3 * x + 1 := by
      rw [← hstep]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    omega

theorem affine_iterate {w : List ℕ} {x z : ℕ} (h : AffineWord w x z) :
    (∀ a ∈ w, 0 < a) → shortcutStep^[w.sum] x = z := by
  induction h with
  | nil x =>
    intro _
    rfl
  | @cons a w x y z hstep hw ih =>
    intro hpos
    have ha : 0 < a := hpos a (by simp)
    have ih' := ih (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    have h2 : 2 ∣ 3 * x + 1 := by
      rw [← hstep]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hx : x % 2 = 1 := by omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hT : shortcutStep x = 2 ^ a' * y := by
      rw [shortcutStep_of_mod_two_eq_one hx]
      have e : 3 * x + 1 = 2 * (2 ^ a' * y) := by
        rw [← hstep]
        ring
      rw [e]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have e2 : shortcutStep^[a' + 1] x = y := by
      show shortcutStep^[a'] (shortcutStep x) = y
      rw [hT, shortcutIterate_two_pow_mul]
    rw [List.sum_cons, Nat.add_comm (a' + 1) w.sum, Function.iterate_add_apply, e2, ih']

theorem three_reaches_one : shortcutStep^[5] 3 = 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep 3)))) = 1
  first
    | decide
    | norm_num [shortcutStep_eq_ite_mod]
    | simp [shortcutStep_eq_ite_mod]

theorem five_reaches_one : shortcutStep^[4] 5 = 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep 5))) = 1
  first
    | decide
    | norm_num [shortcutStep_eq_ite_mod]
    | simp [shortcutStep_eq_ite_mod]

/-- **The fixed-`r` bound for a `shortcutStep` cycle avoiding `1`.** `w.length` is the number of
odd points of the cycle and `descents k n` the number of entries `≠ 1` of its word. -/
theorem cycle_lambda {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) :
    ∃ w : List ℕ, w.sum = k ∧
      w.countP (fun a => decide (a ≠ 1)) = CycleDescents.descents k n ∧
      ((k : ℕ) : ℝ) * Real.log 2 - ((w.length : ℕ) : ℝ) * Real.log 3 <
        CycleBlockCut.bound (CycleDescents.descents k n) w.length := by
  have hkn : shortcutStep^[k] n % 2 = 1 := by rw [hc]; exact hn
  obtain ⟨w, hw, hpos, hsum, hcnt⟩ := CycleDescents.exists_word k n hn hkn
  rw [hc] at hw
  have hper : Function.IsPeriodicPt shortcutStep k n := hc
  have hne1 : ∀ i, shortcutStep^[i] n ≠ 1 := fun i => by
    rw [← hper.iterate_mod_apply]
    exact h1 _ (Nat.mod_lt _ hk)
  have h14 := CycleDescents.fourteen_le_descents_of_cycle (by omega : 0 < n) hk hc h1
  have hdrop : ∃ a ∈ w, 2 ≤ a := by
    by_contra hcon
    push_neg at hcon
    have h0 : w.countP (fun a => decide (a ≠ 1)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      have h2 := hcon a ha
      have h3 := hpos a ha
      simp
      omega
    omega
  have h7 : ∀ A B (z : ℤ), w = A ++ B → Path A (n : ℤ) z → 7 ≤ z := by
    intro A B z hAB hz
    have hw' := hw
    rw [hAB] at hw'
    obtain ⟨m, hA, hB⟩ := affine_split A hw'
    have hzm : z = m := CycleBlockCut.path_unique A n z m hz (path_of_affine hA)
    have hposA : ∀ a ∈ A, 0 < a := fun a ha => hpos a (by rw [hAB]; simp [ha])
    have hm : shortcutStep^[A.sum] n = m := affine_iterate hA hposA
    have hm1 : m ≠ 1 := by
      rw [← hm]
      exact hne1 _
    have hm3 : m ≠ 3 := by
      intro h3
      apply hne1 (5 + A.sum)
      rw [Function.iterate_add_apply, hm, h3]
      exact three_reaches_one
    have hm5 : m ≠ 5 := by
      intro h5
      apply hne1 (4 + A.sum)
      rw [Function.iterate_add_apply, hm, h5]
      exact five_reaches_one
    have hmodd : m % 2 = 1 := by
      cases B with
      | nil =>
        rw [affine_nil hB]
        exact hn
      | cons b B' => exact odd_of_affine_cons hB (hpos b (by rw [hAB]; simp))
    have hm7 : 7 ≤ m := by omega
    rw [hzm]
    exact_mod_cast hm7
  have hmain := CycleBlockCut.cycle_word_lambda w (n : ℤ) (fun a ha => hpos a ha) hdrop
    (path_of_affine hw) h7
  have hcp : w.countP (fun a => decide (2 ≤ a)) = CycleDescents.descents k n := by
    rw [← hcnt]
    apply List.countP_congr
    intro a ha
    have h0 := hpos a ha
    rcases Nat.lt_or_ge a 2 with h | h
    · have e : a = 1 := by omega
      subst e
      simp
    · simp [h] <;> omega
  rw [hcp, hsum] at hmain
  exact ⟨w, hsum, hcnt, hmain⟩

#print axioms cycle_lambda

end CollatzConjecture.CycleLambdaShortcut
