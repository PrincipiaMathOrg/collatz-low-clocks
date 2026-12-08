import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.OddRunUnits

/-! # A fixed shortcut horizon bounds composition of counted crest mergers -/

namespace CollatzConjecture

open Function

/-- A same-clock merger preserving the effective odd grade remains matched
    when both paths continue to a longer common clock. -/
theorem shortcutMatch_pad_clock {h t e f x y : ℕ} (ht : t ≤ h)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hgrade : e + shortcutOddCount t x = f + shortcutOddCount t y) :
    shortcutStep^[h] x = shortcutStep^[h] y ∧
      e + shortcutOddCount h x = f + shortcutOddCount h y := by
  have hsum : t + (h - t) = h := Nat.add_sub_of_le ht
  constructor
  · calc
      shortcutStep^[h] x = shortcutStep^[h - t] (shortcutStep^[t] x) := by
        rw [← iterate_add_apply, Nat.sub_add_cancel ht]
      _ = shortcutStep^[h - t] (shortcutStep^[t] y) := by rw [hstate]
      _ = shortcutStep^[h] y := by rw [← iterate_add_apply, Nat.sub_add_cancel ht]
  · rw [← hsum, shortcutOddCount_add, shortcutOddCount_add, hstate]
    omega

/-- A chain of matched comparisons with clocks bounded by `h` is already
    one matched comparison between its endpoints at clock `h`. -/
theorem shortcutMatch_chain_at_clock (n h : ℕ) (x e : ℕ → ℕ)
    (hnext : ∀ i < n, ∃ t ≤ h,
      shortcutStep^[t] (x i) = shortcutStep^[t] (x (i + 1)) ∧
      e i + shortcutOddCount t (x i) = e (i + 1) + shortcutOddCount t (x (i + 1))) :
    shortcutStep^[h] (x 0) = shortcutStep^[h] (x n) ∧
      e 0 + shortcutOddCount h (x 0) = e n + shortcutOddCount h (x n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hprior := ih (fun i hi => hnext i (Nat.lt_succ_of_lt hi))
    obtain ⟨t, ht, hs, hg⟩ := hnext n (Nat.lt_succ_self n)
    have hlast := shortcutMatch_pad_clock ht hs hg
    exact ⟨hprior.1.trans hlast.1, hprior.2.trans hlast.2⟩

private theorem shortcutOddCount_le_pred_of_even_start {h x : ℕ}
    (he : Even x) : shortcutOddCount h x ≤ h - 1 := by
  cases h with
  | zero => simp [shortcutOddCount]
  | succ h => simpa [shortcutOddCount, he] using shortcutOddCount_le h (shortcutStep x)

private theorem matchedCrest_even (e m : ℕ) (hm : Odd m) : Even (3 ^ e * m - 1) := by
  have hp : Odd ((3 : ℕ) ^ e) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨a, ha⟩ := hp.mul hm
  exact ⟨a, by omega⟩

/-- Composing bounded-clock matched shortenings of a fixed all-odd source
    family deletes at most `h - 1` initial odd inputs in total. -/
theorem matchedCrest_chain_deleted_exponents_le (n h m : ℕ) (e : ℕ → ℕ) (hm : Odd m)
    (hnext : ∀ i < n, ∃ t ≤ h,
      shortcutStep^[t] (3 ^ e i * m - 1) = shortcutStep^[t] (3 ^ e (i + 1) * m - 1) ∧
      e i + shortcutOddCount t (3 ^ e i * m - 1) =
        e (i + 1) + shortcutOddCount t (3 ^ e (i + 1) * m - 1)) :
    e 0 - e n ≤ h - 1 ∧ e n - e 0 ≤ h - 1 := by
  let x (i : ℕ) := 3 ^ e i * m - 1
  have hg := (shortcutMatch_chain_at_clock n h x e hnext).2
  have hleft := shortcutOddCount_le_pred_of_even_start (h := h) (matchedCrest_even (e 0) m hm)
  have hright := shortcutOddCount_le_pred_of_even_start (h := h) (matchedCrest_even (e n) m hm)
  change e 0 + shortcutOddCount h (3 ^ e 0 * m - 1) =
    e n + shortcutOddCount h (3 ^ e n * m - 1) at hg
  exact ⟨by omega, by omega⟩

/-- At a fixed odd count the largest shifted correction is bounded by the
    word that places all even slots first. -/
theorem shortcutShiftedCorrection_le_even_slot_budget (h x : ℕ) :
    shortcutShiftedCorrection h x ≤
      3 ^ shortcutOddCount h x * (2 ^ (h - shortcutOddCount h x) - 1) := by
  induction h generalizing x with
  | zero => simp [shortcutOddCount, shortcutShiftedCorrection]
  | succ h ih =>
    let k := shortcutOddCount h (shortcutStep x)
    let c := shortcutShiftedCorrection h (shortcutStep x)
    let u : ℕ := 2 ^ (h - k)
    have hk : k ≤ h := shortcutOddCount_le h (shortcutStep x)
    have hu : 0 < u := by dsimp [u]; positivity
    have hb : c ≤ 3 ^ k * (u - 1) := ih (shortcutStep x)
    by_cases he : Even x
    · rw [shortcutShiftedCorrection, shortcutOddCount, ite_eq_left he, ite_eq_left he,
        Nat.add_zero, shortcutSlope_eq_three_pow]
      change 2 * c + 3 ^ k ≤ 3 ^ k * (2 ^ (h + 1 - k) - 1)
      rw [show h + 1 - k = (h - k) + 1 by omega, pow_succ]
      change 2 * c + 3 ^ k ≤ 3 ^ k * (u * 2 - 1)
      rw [show u * 2 - 1 = 2 * (u - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have ht := Nat.mul_le_mul_left 2 hb
      rw [show 2 * (3 ^ k * (u - 1)) = 3 ^ k * (2 * (u - 1)) by ring] at ht
      exact Nat.add_le_add_right ht _
    · rw [shortcutShiftedCorrection, shortcutOddCount, ite_eq_right he, ite_eq_right he,
        Nat.add_zero]
      change 2 * c ≤ 3 ^ (k + 1) * (2 ^ (h + 1 - (k + 1)) - 1)
      rw [show h + 1 - (k + 1) = h - k by omega, pow_succ (3 : ℕ) k]
      change 2 * c ≤ (3 ^ k * 3) * (u - 1)
      calc
        _ ≤ 2 * (3 ^ k * (u - 1)) := Nat.mul_le_mul_left _ hb
        _ ≤ 3 * (3 ^ k * (u - 1)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

/-- At a positive matching clock, the first even input of the smaller crest
    costs one full ternary grade. This refines the deletion-versus-clock bound. -/
theorem matchedCrest_deleted_power_le_even_slot_budget {e f h m : ℕ}
    (hm : Odd m) (hef : f ≤ e) (hh : 0 < h)
    (hstate : shortcutStep^[h] (3 ^ e * m - 1) = shortcutStep^[h] (3 ^ f * m - 1))
    (hgrade : e + shortcutOddCount h (3 ^ e * m - 1) =
      f + shortcutOddCount h (3 ^ f * m - 1)) :
    3 ^ (e - f) ≤ 2 ^ (h - shortcutOddCount h (3 ^ e * m - 1)) - 1 := by
  let x := 3 ^ e * m - 1
  let y := 3 ^ f * m - 1
  have hx : x + 1 = 3 ^ e * m := by
    dsimp [x]
    exact Nat.sub_add_cancel (show 0 < 3 ^ e * m from Nat.mul_pos (by positivity) hm.pos)
  have hy : y + 1 = 3 ^ f * m := by
    dsimp [y]
    exact Nat.sub_add_cancel (show 0 < 3 ^ f * m from Nat.mul_pos (by positivity) hm.pos)
  have ha := shortcutShifted_affine h x
  have hb := shortcutShifted_affine h y
  change shortcutStep^[h] x = shortcutStep^[h] y at hstate
  change e + shortcutOddCount h x = f + shortcutOddCount h y at hgrade
  have hgpow : shortcutOddCount h x + e = shortcutOddCount h y + f := by omega
  rw [shortcutSlope_eq_three_pow, hx, ← mul_assoc, ← pow_add, hgpow, hstate] at ha
  rw [shortcutSlope_eq_three_pow, hy, ← mul_assoc, ← pow_add] at hb
  have hc : shortcutShiftedCorrection h y = shortcutShiftedCorrection h x :=
    Nat.add_left_cancel (hb.symm.trans ha)
  have hfirst : 3 ^ shortcutOddCount h y ≤ shortcutShiftedCorrection h y := by
    have heven : Even y := matchedCrest_even f m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [shortcutShiftedCorrection, shortcutOddCount, ite_eq_left heven, ite_eq_left heven,
      Nat.add_zero, shortcutSlope_eq_three_pow]
    omega
  have hupper : shortcutShiftedCorrection h y ≤
      3 ^ shortcutOddCount h x * (2 ^ (h - shortcutOddCount h x) - 1) := by
    rw [hc]
    exact shortcutShiftedCorrection_le_even_slot_budget h x
  have hbound := hfirst.trans hupper
  have hcount : shortcutOddCount h y = shortcutOddCount h x + (e - f) := by omega
  rw [hcount, pow_add] at hbound
  exact Nat.le_of_mul_le_mul_left hbound (by positivity)

#print axioms shortcutMatch_pad_clock
#print axioms shortcutMatch_chain_at_clock
#print axioms matchedCrest_chain_deleted_exponents_le
#print axioms shortcutShiftedCorrection_le_even_slot_budget
#print axioms matchedCrest_deleted_power_le_even_slot_budget

end CollatzConjecture
