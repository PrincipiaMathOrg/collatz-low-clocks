import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact
import Collatz.Ledger.ShortcutOddCountMoment

/-! A finite matched-crest certificate in the setting of Lean Assurance Lab,
*Which smaller sources can visit a long Collatz rise?*, §7. -/

namespace CollatzConjecture

open Function

/-- All six crests share the same target and adjusted odd count at fourteen
steps, throughout the indicated affine progression. -/
theorem matchedCrestFive_all (e k : ℕ) (he : e ≤ 5) :
    shortcutStep^[14] (3 ^ e * (3315 + 16384 * k) - 1) = 443 + 2187 * k ∧
      e + shortcutOddCount 14 (3 ^ e * (3315 + 16384 * k) - 1) = 7 := by
  have hpos : 0 < 3 ^ e * 3315 := by positivity
  have hshape : 3 ^ e * (3315 + 16384 * k) - 1 =
      (3 ^ e * 3315 - 1) + 2 ^ 14 * (3 ^ e * k) := by
    rw [Nat.mul_add, show 3 ^ e * (16384 * k) = 2 ^ 14 * (3 ^ e * k) by ring]
    omega
  have ht : shortcutStep^[14] (3 ^ e * 3315 - 1) = 443 := by
    interval_cases e <;> decide
  have hs : shortcutSlope 14 (3 ^ e * 3315 - 1) * 3 ^ e = 2187 := by
    interval_cases e <;> decide
  have hc : e + shortcutOddCount 14 (3 ^ e * 3315 - 1) = 7 := by
    interval_cases e <;> decide
  rw [hshape, shortcutIterate_add_pow, shortcutOddCount_add_pow, ht, ← mul_assoc, hs, hc]
  exact ⟨rfl, rfl⟩

/-- The extreme crests enter the matched target through distinct odd parents. -/
theorem matchedCrestFive_parents (k : ℕ) :
    shortcutStep^[13] (3 ^ 5 * (3315 + 16384 * k) - 1) = 295 + 1458 * k ∧
      shortcutStep^[11] ((3315 + 16384 * k) - 1) = 1181 + 5832 * k := by
  constructor
  · rw [show 3 ^ 5 * (3315 + 16384 * k) - 1 = 805544 + 2 ^ 13 * (486 * k) by
        norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 805544 = 295 by decide,
      show shortcutSlope 13 805544 = 3 by decide]
    ring
  · rw [show (3315 + 16384 * k) - 1 = 3314 + 2 ^ 11 * (8 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[11] 3314 = 1181 by decide,
      show shortcutSlope 11 3314 = 729 by decide]
    ring

private theorem matchedCrestFive_oddPrefix (j m : ℕ) (hm : 0 < m) :
    shortcutStep^[j] (2 ^ j * m - 1) = 3 ^ j * m - 1 := by
  have hpos : 0 < 2 ^ j * m := by positivity
  have hn : 2 ^ j * m - 1 + 1 = 2 ^ j * m := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix j (2 ^ j * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ j * (2 ^ j * m) = 2 ^ j * (3 ^ j * m) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ j) h
  omega

/-- Prepending the two pure odd rises yields a positive odd visitor with
one thirty-second of the shifted original height. -/
theorem matchedCrestFive_visitor {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 16384 = 3315) :
    let b := 2 ^ (j + 5) * m - 1
    let u := 2 ^ j * m - 1
    let k := (3 ^ j * m) / 16384
    b = 32 * u + 31 ∧ 0 < u ∧ Odd u ∧
      shortcutStep^[(j + 5) + 13] b = 295 + 1458 * k ∧
      shortcutStep^[j + 11] u = 1181 + 5832 * k ∧
      shortcutStep^[(j + 5) + 14] b = 443 + 2187 * k ∧
      shortcutStep^[j + 14] u = 443 + 2187 * k := by
  let k := (3 ^ j * m) / 16384
  have hk : 3 ^ j * m = 3315 + 16384 * k := by dsimp [k]; omega
  have hmul : 2 ^ (j + 5) * m = 32 * (2 ^ j * m) := by rw [pow_add]; ring
  have hu : 0 < 2 ^ j * m - 1 ∧ Odd (2 ^ j * m - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hpos : 0 < 2 ^ i * m := by positivity
    rw [pow_succ, show 2 ^ i * 2 * m = 2 * (2 ^ i * m) by ring, Nat.odd_iff]
    omega
  have hb : 2 ^ (j + 5) * m - 1 = 32 * (2 ^ j * m - 1) + 31 := by omega
  have hOld : shortcutStep^[j + 5] (2 ^ (j + 5) * m - 1) =
      3 ^ 5 * (3315 + 16384 * k) - 1 := by
    rw [matchedCrestFive_oddPrefix (j + 5) m hm, pow_add,
      show 3 ^ j * 3 ^ 5 * m = 3 ^ 5 * (3 ^ j * m) by ring, hk]
  have hSide : shortcutStep^[j] (2 ^ j * m - 1) = (3315 + 16384 * k) - 1 := by
    rw [matchedCrestFive_oddPrefix j m hm, hk]
  obtain ⟨hp, hq⟩ := matchedCrestFive_parents k
  refine ⟨hb, hu.1, hu.2, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, iterate_add_apply, hOld, hp]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hq]
  · rw [Nat.add_comm, iterate_add_apply, hOld, (matchedCrestFive_all 5 k (by decide)).1]
  · rw [Nat.add_comm, iterate_add_apply, hSide]
    simpa only [pow_zero, one_mul] using (matchedCrestFive_all 0 k (by decide)).1

/-- At an unbounded target the two visitors first meet at the displayed
matched clocks. -/
theorem matchedCrestFive_firstContact {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 16384 = 3315)
    (hescape : HasUnboundedOrbit (443 + 2187 * ((3 ^ j * m) / 16384))) :
    ∀ i < (j + 5) + 14, ∀ l < j + 14,
      shortcutStep^[i] (2 ^ (j + 5) * m - 1) ≠ shortcutStep^[l] (2 ^ j * m - 1) := by
  let k := (3 ^ j * m) / 16384
  obtain ⟨_, _, _, hp, hq, _, _⟩ := matchedCrestFive_visitor hj hm hgate
  have hp' : Odd (295 + 1458 * k) := by rw [Nat.odd_iff]; omega
  have hq' : Odd (1181 + 5832 * k) := by rw [Nat.odd_iff]; omega
  have hne : 295 + 1458 * k ≠ 1181 + 5832 * k := by omega
  have he : 3 * (295 + 1458 * k) + 1 = 2 ^ (0 + 1) * (443 + 2187 * k) := by ring
  have hf : 3 * (1181 + 5832 * k) + 1 = 2 ^ (2 + 1) * (443 + 2187 * k) := by ring
  have h := shortcutFork_firstContact_of_independent_prefixes hp' hq' hne hescape
    hp hq he hf (by decide)
  simpa only [show (j + 5) + 13 + 1 = (j + 5) + 14 by omega,
    show j + 11 + (2 - 0) + 1 = j + 14 by omega] using h.2.2

#print axioms matchedCrestFive_all
#print axioms matchedCrestFive_parents
#print axioms matchedCrestFive_visitor
#print axioms matchedCrestFive_firstContact

end CollatzConjecture
