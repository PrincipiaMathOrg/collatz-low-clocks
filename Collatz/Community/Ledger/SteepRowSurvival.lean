import Collatz.Community.Ledger.OneFamilySparseNeverDrops
import Collatz.Community.Ledger.SparseMersenneBothArms

/-!
# Sources of the steepest request row that survive the bit-length test

Part think-e5221c729b99, findings n-2d2cdff9bc (Lemma 2). The steepest request row of the
paper table has sources `n = 1661904667 + 1289945088 t`; they lie in the class
`n = 42779 + 65536 w`. On this class the first sixteen shortcut steps are forced
(`OOEOOOOOOOOOOEOO`), `T^16 n = 3122216 + 4782969 w`, and no iterate is below `n`.

* `steep_live`: if `T^16 n + 1 = a 2^M` (an odd run of length `M` follows) and
  `2^(Nat.size n) ≤ 3^(M+14)`, then `drops n (Nat.size n) n = false`.

The proof is an unbounded-clock argument: sixteen forced steps, `M` odd steps, then at most
`Nat.size n - 16 - M` steps, each of which at worst halves.
-/

namespace CollatzConjecture.SteepRowSurvival
open Function TriplingOneFamilySparseRequests

private theorem st {x y : ℕ} (h : (x % 2 = 0 ∧ 2 * y = x) ∨ (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) :
    shortcutStep x = y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e : Even x := Nat.even_iff.mpr h0
    simp only [shortcutStep, e, ite_true]; omega
  · have e : ¬Even x := by rw [Nat.even_iff]; omega
    simp only [shortcutStep, e, ite_false]; omega

private theorem iter_step {n x y z : ℕ} (h1 : shortcutStep x = y) (h2 : shortcutStep^[n] y = z) :
    shortcutStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h1, h2]

theorem pre_1 (w : ℕ) :
    shortcutStep^[1] (42779 + 65536 * w) = 64169 + 98304 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (rfl)

theorem pre_2 (w : ℕ) :
    shortcutStep^[2] (42779 + 65536 * w) = 96254 + 147456 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (rfl))

theorem pre_3 (w : ℕ) :
    shortcutStep^[3] (42779 + 65536 * w) = 48127 + 73728 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (rfl)))

theorem pre_4 (w : ℕ) :
    shortcutStep^[4] (42779 + 65536 * w) = 72191 + 110592 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (rfl))))

theorem pre_5 (w : ℕ) :
    shortcutStep^[5] (42779 + 65536 * w) = 108287 + 165888 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (rfl)))))

theorem pre_6 (w : ℕ) :
    shortcutStep^[6] (42779 + 65536 * w) = 162431 + 248832 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (rfl))))))

theorem pre_7 (w : ℕ) :
    shortcutStep^[7] (42779 + 65536 * w) = 243647 + 373248 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (rfl)))))))

theorem pre_8 (w : ℕ) :
    shortcutStep^[8] (42779 + 65536 * w) = 365471 + 559872 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (rfl))))))))

theorem pre_9 (w : ℕ) :
    shortcutStep^[9] (42779 + 65536 * w) = 548207 + 839808 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (rfl)))))))))

theorem pre_10 (w : ℕ) :
    shortcutStep^[10] (42779 + 65536 * w) = 822311 + 1259712 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (rfl))))))))))

theorem pre_11 (w : ℕ) :
    shortcutStep^[11] (42779 + 65536 * w) = 1233467 + 1889568 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (rfl)))))))))))

theorem pre_12 (w : ℕ) :
    shortcutStep^[12] (42779 + 65536 * w) = 1850201 + 2834352 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (iter_step (st (y := 1850201 + 2834352 * w) (by omega))
    (rfl))))))))))))

theorem pre_13 (w : ℕ) :
    shortcutStep^[13] (42779 + 65536 * w) = 2775302 + 4251528 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (iter_step (st (y := 1850201 + 2834352 * w) (by omega))
    (iter_step (st (y := 2775302 + 4251528 * w) (by omega))
    (rfl)))))))))))))

theorem pre_14 (w : ℕ) :
    shortcutStep^[14] (42779 + 65536 * w) = 1387651 + 2125764 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (iter_step (st (y := 1850201 + 2834352 * w) (by omega))
    (iter_step (st (y := 2775302 + 4251528 * w) (by omega))
    (iter_step (st (y := 1387651 + 2125764 * w) (by omega))
    (rfl))))))))))))))

theorem pre_15 (w : ℕ) :
    shortcutStep^[15] (42779 + 65536 * w) = 2081477 + 3188646 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (iter_step (st (y := 1850201 + 2834352 * w) (by omega))
    (iter_step (st (y := 2775302 + 4251528 * w) (by omega))
    (iter_step (st (y := 1387651 + 2125764 * w) (by omega))
    (iter_step (st (y := 2081477 + 3188646 * w) (by omega))
    (rfl)))))))))))))))

theorem pre_16 (w : ℕ) :
    shortcutStep^[16] (42779 + 65536 * w) = 3122216 + 4782969 * w :=
  iter_step (st (y := 64169 + 98304 * w) (by omega))
    (iter_step (st (y := 96254 + 147456 * w) (by omega))
    (iter_step (st (y := 48127 + 73728 * w) (by omega))
    (iter_step (st (y := 72191 + 110592 * w) (by omega))
    (iter_step (st (y := 108287 + 165888 * w) (by omega))
    (iter_step (st (y := 162431 + 248832 * w) (by omega))
    (iter_step (st (y := 243647 + 373248 * w) (by omega))
    (iter_step (st (y := 365471 + 559872 * w) (by omega))
    (iter_step (st (y := 548207 + 839808 * w) (by omega))
    (iter_step (st (y := 822311 + 1259712 * w) (by omega))
    (iter_step (st (y := 1233467 + 1889568 * w) (by omega))
    (iter_step (st (y := 1850201 + 2834352 * w) (by omega))
    (iter_step (st (y := 2775302 + 4251528 * w) (by omega))
    (iter_step (st (y := 1387651 + 2125764 * w) (by omega))
    (iter_step (st (y := 2081477 + 3188646 * w) (by omega))
    (iter_step (st (y := 3122216 + 4782969 * w) (by omega))
    (rfl))))))))))))))))

/-- No iterate is below the start during the sixteen forced steps. -/
theorem prefix_ge (w j : ℕ) (hj : j ≤ 16) :
    42779 + 65536 * w ≤ shortcutStep^[j] (42779 + 65536 * w) := by
  interval_cases j
  · exact le_rfl
  · rw [pre_1]; omega
  · rw [pre_2]; omega
  · rw [pre_3]; omega
  · rw [pre_4]; omega
  · rw [pre_5]; omega
  · rw [pre_6]; omega
  · rw [pre_7]; omega
  · rw [pre_8]; omega
  · rw [pre_9]; omega
  · rw [pre_10]; omega
  · rw [pre_11]; omega
  · rw [pre_12]; omega
  · rw [pre_13]; omega
  · rw [pre_14]; omega
  · rw [pre_15]; omega
  · rw [pre_16]; omega

private theorem two_step (x : ℕ) : x ≤ 2 * shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [SparseMersenneBothArms.step_even h]; omega
  · rw [SparseMersenneBothArms.step_odd h]; omega

/-- A shortcut step at worst halves. -/
theorem half_le : ∀ (i x : ℕ), x ≤ 2 ^ i * shortcutStep^[i] x
  | 0, x => by simp
  | i + 1, x => by
    rw [Function.iterate_succ_apply, pow_succ]
    calc x ≤ 2 * shortcutStep x := two_step x
      _ ≤ 2 * (2 ^ i * shortcutStep^[i] (shortcutStep x)) :=
        Nat.mul_le_mul_left 2 (half_le i (shortcutStep x))
      _ = 2 ^ i * 2 * shortcutStep^[i] (shortcutStep x) := by ring

/-- Every iterate through the bit length stays at or above the start. -/
theorem survive_all (w a M : ℕ) (ha : 0 < a)
    (h16 : 3122216 + 4782969 * w + 1 = a * 2 ^ M)
    (hsize : 2 ^ Nat.size (42779 + 65536 * w) ≤ 3 ^ (M + 14)) (j : ℕ)
    (hj : j ≤ Nat.size (42779 + 65536 * w)) :
    42779 + 65536 * w ≤ shortcutStep^[j] (42779 + 65536 * w) := by
  by_cases c1 : j ≤ 16
  · exact prefix_ge w j c1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 16 := ⟨j - 16, by omega⟩
  have hA : 2 ^ M * a = a * 2 ^ M := Nat.mul_comm _ _
  have hy : 3122216 + 4782969 * w = 2 ^ M * a - 1 := by omega
  rw [Function.iterate_add_apply, pre_16, hy]
  by_cases c2 : i ≤ M
  · have em : 2 ^ i * (a * 2 ^ (M - i)) = 2 ^ M * a := by
      calc 2 ^ i * (a * 2 ^ (M - i)) = 2 ^ i * 2 ^ (M - i) * a := by ring
        _ = 2 ^ M * a := by rw [← pow_add, Nat.add_sub_cancel' c2]
    have mpos : 0 < a * 2 ^ (M - i) := Nat.mul_pos ha (by positivity)
    have run := SparseMersenneBothArms.odd_run i (a * 2 ^ (M - i)) mpos
    rw [em] at run
    rw [run]
    have big : 2 ^ i * (a * 2 ^ (M - i)) ≤ 3 ^ i * (a * 2 ^ (M - i)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
    rw [em] at big
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + M := ⟨i - M, by omega⟩
    rw [Function.iterate_add_apply, SparseMersenneBothArms.odd_run M a ha]
    by_contra hc
    have hlt : shortcutStep^[k] (3 ^ M * a - 1) < 42779 + 65536 * w := not_le.mp hc
    have hl := half_le k (3 ^ M * a - 1)
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have f1 : 3 ^ M * a ≤ 2 ^ k * (42779 + 65536 * w) := by
      calc 3 ^ M * a ≤ 2 ^ k * shortcutStep^[k] (3 ^ M * a - 1) + 2 ^ k := by omega
        _ = 2 ^ k * (shortcutStep^[k] (3 ^ M * a - 1) + 1) := by ring
        _ ≤ 2 ^ k * (42779 + 65536 * w) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
    have f2 : 2 ^ k * 2 ^ M * 65536 ≤ 3 ^ M * 4782969 := by
      calc 2 ^ k * 2 ^ M * 65536 = 2 ^ (k + M + 16) := by rw [pow_add, pow_add]; norm_num
        _ ≤ 2 ^ Nat.size (42779 + 65536 * w) := Nat.pow_le_pow_right (by norm_num) hj
        _ ≤ 3 ^ (M + 14) := hsize
        _ = 3 ^ M * 4782969 := by rw [pow_add]; norm_num
    have f3 : a * 2 ^ M * 65536 = 4782969 * (42779 + 65536 * w) + 6982461 := by
      rw [← h16]; ring
    have g3 : 3 ^ M * a * (2 ^ M * 65536) =
        3 ^ M * (4782969 * (42779 + 65536 * w) + 6982461) := by
      rw [← f3]; ring
    have h : 3 ^ M * (4782969 * (42779 + 65536 * w) + 6982461) ≤
        3 ^ M * 4782969 * (42779 + 65536 * w) := by
      calc 3 ^ M * (4782969 * (42779 + 65536 * w) + 6982461)
          = 3 ^ M * a * (2 ^ M * 65536) := g3.symm
        _ ≤ 2 ^ k * (42779 + 65536 * w) * (2 ^ M * 65536) := Nat.mul_le_mul_right _ f1
        _ = 2 ^ k * 2 ^ M * 65536 * (42779 + 65536 * w) := by ring
        _ ≤ 3 ^ M * 4782969 * (42779 + 65536 * w) := Nat.mul_le_mul_right _ f2
    have e : 3 ^ M * (4782969 * (42779 + 65536 * w) + 6982461) =
        3 ^ M * 4782969 * (42779 + 65536 * w) + 3 ^ M * 6982461 := by ring
    have p1 : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- **Survival.** A source of the class `42779 + 65536 w` whose sixteenth iterate starts an
odd run of length `M` survives its bit-length test as soon as `2^(Nat.size n) ≤ 3^(M+14)`. -/
theorem steep_live (w a M : ℕ) (ha : 0 < a)
    (h16 : 3122216 + 4782969 * w + 1 = a * 2 ^ M)
    (hsize : 2 ^ Nat.size (42779 + 65536 * w) ≤ 3 ^ (M + 14)) :
    drops (42779 + 65536 * w) (Nat.size (42779 + 65536 * w)) (42779 + 65536 * w) = false := by
  cases t : drops (42779 + 65536 * w) (Nat.size (42779 + 65536 * w)) (42779 + 65536 * w) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, hj, -, lt⟩ := (OneFamilySparseNeverDrops.drops_iff _ _ _).mp t
    have key := survive_all w a M ha h16 hsize j hj
    omega

#print axioms prefix_ge
#print axioms half_le
#print axioms survive_all
#print axioms steep_live
end CollatzConjecture.SteepRowSurvival
