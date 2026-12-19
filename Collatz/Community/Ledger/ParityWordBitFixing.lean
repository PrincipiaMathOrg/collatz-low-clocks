import Collatz.Community.Ledger.ForcedPrefixDichotomy
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Bit-fixing for shortcut parity words (n-ebbb41db19, part (a) of lean-f803fcc5dd10)

For every parity word `w : Fin k → Bool` there is exactly one `r < 2^k` whose first `k`
shortcut steps have parities `w` (`w i = false` ↔ `T^i r` even).
-/

namespace CollatzConjecture.ParityWordBitFixing

open CollatzConjecture

/-- On `r + 2^k t` the parity of the `k`-th shortcut iterate flips with the parity of `t`. -/
theorem even_iterate_add_pow (k r t : ℕ) :
    Even (shortcutStep^[k] (r + 2 ^ k * t)) ↔ (Even (shortcutStep^[k] r) ↔ Even t) := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  have h3 : ¬ Even (3 ^ shortcutOddCount k r) :=
    Nat.not_even_iff_odd.mpr (Odd.pow (by decide))
  rw [Nat.even_add, Nat.even_mul]
  tauto

/-- Equal parities on the first `k` shortcut steps force congruence modulo `2^k`. -/
theorem modEq_of_parity (k : ℕ) : ∀ r r' : ℕ,
    (∀ i < k, (Even (shortcutStep^[i] r) ↔ Even (shortcutStep^[i] r'))) →
      r ≡ r' [MOD 2 ^ k] := by
  induction k with
  | zero =>
    intro r r' _
    simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    intro r r' h
    have hk := ih r r' (fun i hi => h i (by omega))
    have main : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD 2 ^ k] →
        (Even (shortcutStep^[k] a) ↔ Even (shortcutStep^[k] b)) → a ≡ b [MOD 2 ^ (k + 1)] := by
      intro a b hab hm hp
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hab).mp hm
      have hb : b = a + 2 ^ k * t := by
        generalize 2 ^ k * t = M at ht
        omega
      rw [hb, even_iterate_add_pow] at hp
      have he : Even t := by tauto
      obtain ⟨s, hs⟩ := he
      apply (Nat.modEq_iff_dvd' hab).mpr
      exact ⟨s, by rw [ht, hs, pow_succ]; ring⟩
    rcases le_total r r' with h1 | h1
    · exact main r r' h1 hk (h k (by omega))
    · exact (main r' r h1 hk.symm (h k (by omega)).symm).symm

/-- The parity word of `r`: letter `i` is `true` iff `T^i r` is odd. -/
def word (k r : ℕ) : Fin k → Bool := fun i => decide (shortcutStep^[(i : ℕ)] r % 2 = 1)

theorem word_eq_false_iff (k r : ℕ) (i : Fin k) :
    word k r i = false ↔ Even (shortcutStep^[(i : ℕ)] r) := by
  rw [Nat.even_iff, word, decide_eq_false_iff_not]
  constructor <;> intro h <;> omega

theorem word_injective (k : ℕ) :
    Function.Injective (fun x : Fin (2 ^ k) => word k x.val) := by
  intro x y hxy
  have hm : x.val ≡ y.val [MOD 2 ^ k] := by
    apply modEq_of_parity
    intro i hi
    have := congrFun hxy ⟨i, hi⟩
    simp only at this
    rw [← word_eq_false_iff k x.val ⟨i, hi⟩, ← word_eq_false_iff k y.val ⟨i, hi⟩, this]
  apply Fin.ext
  have := hm
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at this

theorem word_bijective (k : ℕ) :
    Function.Bijective (fun x : Fin (2 ^ k) => word k x.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨word_injective k, by simp⟩

/-- Bit-fixing: every parity word of length `k` is realised by exactly one `r < 2^k`. -/
theorem bit_fixing (k : ℕ) (w : Fin k → Bool) :
    ∃! r : ℕ, r < 2 ^ k ∧ ∀ i : Fin k, (Even (shortcutStep^[(i : ℕ)] r) ↔ w i = false) := by
  obtain ⟨x, hx⟩ := (word_bijective k).2 w
  have hxw : ∀ i : Fin k, (Even (shortcutStep^[(i : ℕ)] x.val) ↔ w i = false) := by
    intro i
    rw [← word_eq_false_iff, ← hx]
  refine ⟨x.val, ⟨x.2, hxw⟩, ?_⟩
  rintro y ⟨hy, hyw⟩
  have hm : y ≡ x.val [MOD 2 ^ k] := by
    apply modEq_of_parity
    intro i hi
    rw [hyw ⟨i, hi⟩, hxw ⟨i, hi⟩]
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt x.2] at hm

/-! ## Part (b): passing records carry infinitely many `E` points (n-ebbb41db19, item (3)) -/

theorem lt_two_pow' : ∀ k : ℕ, k < 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    have := lt_two_pow' k
    rw [pow_succ]
    omega

/-- Each shortcut step at least multiplies by `3/2` (odd) or `1/2` (even). -/
theorem lower_bound (j : ℕ) : ∀ n : ℕ,
    3 ^ shortcutOddCount j n * n ≤ 2 ^ j * shortcutStep^[j] n := by
  induction j with
  | zero => intro n; simp [shortcutOddCount]
  | succ j ih =>
    intro n
    have h := ih n
    rw [shortcutOddCount_succ_last, Function.iterate_succ_apply', pow_add, pow_succ]
    generalize shortcutStep^[j] n = x at h ⊢
    generalize 3 ^ shortcutOddCount j n = X at h ⊢
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
    · rw [MersenneAscentE.step_double, show 2 * m % 2 = 0 by omega, pow_zero, mul_one]
      have e : 2 ^ j * 2 * m = 2 ^ j * (2 * m) := by ring
      rw [e]; exact h
    · rw [MersenneAscentE.step_double_add_one, show (2 * m + 1) % 2 = 1 by omega, pow_one]
      have hz : 0 ≤ 2 ^ j := Nat.zero_le _
      nlinarith [h, hz]

/-- `E` membership from the parity counts alone. -/
theorem mem_E_of_pow (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j, 1 ≤ j → j ≤ Nat.size n → 2 ^ j ≤ 3 ^ shortcutOddCount j n) :
    n ∈ MersenneAscentE.E := by
  refine ⟨hn, fun j hj1 hj => ?_⟩
  have h1 := lower_bound j n
  have h3 : 2 ^ j * n ≤ 2 ^ j * shortcutStep^[j] n :=
    le_trans (Nat.mul_le_mul_right n (h j hj1 hj)) h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

theorem oc_mono (i d n : ℕ) : shortcutOddCount i n ≤ shortcutOddCount (i + d) n := by
  rw [shortcutOddCount_iterate_add]; omega

theorem oc_run (m q i : ℕ) (hq : 0 < q) (hi : i ≤ m) :
    shortcutOddCount i (2 ^ m * q - 1) = i := by
  have e : 2 ^ m * q = 2 ^ i * (2 ^ (m - i) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact shortcutOddCount_two_pow_mul_sub_one i (by positivity)

/-- An odd multiplier is invertible modulo `2^m`. -/
theorem solve (A Q m : ℕ) (hQ : Odd Q) : ∃ t < 2 ^ m, 2 ^ m ∣ A + Q * t := by
  have h2 : Nat.Coprime Q 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h => (Nat.not_even_iff_odd.mpr hQ) (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime Q (2 ^ m) := Nat.Coprime.pow_right m h2
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  obtain ⟨u, hu⟩ : ∃ u : (ZMod (2 ^ m))ˣ, (u : ZMod (2 ^ m)) = Q :=
    ⟨ZMod.unitOfCoprime Q hcop, ZMod.coe_unitOfCoprime Q hcop⟩
  refine ⟨((-(A : ZMod (2 ^ m))) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))).val,
    ZMod.val_lt _, ?_⟩
  rw [← CharP.cast_eq_zero_iff (ZMod (2 ^ m)) (2 ^ m)]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, mul_left_comm, Units.mul_inv,
    mul_one]
  ring

theorem pow_slack (c r : ℕ) : 2 ^ (2 * c + r + c) ≤ 3 ^ (2 * c + r) := by
  have e1 : 2 ^ (2 * c + r + c) = 8 ^ c * 2 ^ r := by
    rw [show 2 * c + r + c = 3 * c + r by ring, pow_add, pow_mul]; norm_num
  have e2 : 3 ^ (2 * c + r) = 9 ^ c * 3 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [e1, e2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) c) (Nat.pow_le_pow_left (by norm_num) r)

/-- For a passing prefix, every bound `b` is beaten by some `t` with `n0 + 2^a·o·t ∈ E`. -/
theorem exists_large (n0 a o : ℕ) (ho : Odd o)
    (hpass : ∀ j ≤ a, 2 ^ j ≤ 3 ^ shortcutOddCount j n0) (b : ℕ) :
    ∃ t, b < t ∧ n0 + 2 ^ a * o * t ∈ MersenneAscentE.E := by
  have hPo : Odd (3 ^ shortcutOddCount a n0 * o) := (Odd.pow (by decide)).mul ho
  obtain ⟨t, htm, hdvd⟩ := solve (shortcutStep^[a] n0 + 1) (3 ^ shortcutOddCount a n0 * o)
    (2 * (n0 + o) + (shortcutStep^[a] n0 + 1 + 3 ^ shortcutOddCount a n0 * o * b + 1)) hPo
  generalize hm : 2 * (n0 + o) + (shortcutStep^[a] n0 + 1 + 3 ^ shortcutOddCount a n0 * o * b + 1)
    = m at htm hdvd
  have hpos : 0 < shortcutStep^[a] n0 + 1 + 3 ^ shortcutOddCount a n0 * o * t := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt : shortcutStep^[a] n0 + 1 + 3 ^ shortcutOddCount a n0 * o * b + 1 < 2 ^ m :=
    lt_of_lt_of_le (lt_two_pow' _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbt : b < t := by
    by_contra hcon
    push Not at hcon
    have : 3 ^ shortcutOddCount a n0 * o * t ≤ 3 ^ shortcutOddCount a n0 * o * b :=
      Nat.mul_le_mul_left _ hcon
    omega
  refine ⟨t, hbt, ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have hn : n0 + 2 ^ a * o * t = n0 + 2 ^ a * (o * t) := by ring
  have hTa : shortcutStep^[a] (n0 + 2 ^ a * o * t) = 2 ^ m * q - 1 := by
    rw [hn, ForcedPrefixDichotomy.iterate_block]
    have e : 3 ^ shortcutOddCount a n0 * (o * t) = 3 ^ shortcutOddCount a n0 * o * t := by ring
    rw [e]; omega
  have hoc_j : ∀ j ≤ a, shortcutOddCount j (n0 + 2 ^ a * o * t) = shortcutOddCount j n0 := by
    intro j hj
    have e : n0 + 2 ^ a * o * t = n0 + 2 ^ j * (2 ^ (a - j) * o * t) := by
      rw [show 2 ^ a = 2 ^ j * 2 ^ (a - j) by rw [← pow_add, Nat.add_sub_cancel' hj]]; ring
    rw [e, ForcedPrefixDichotomy.oddCount_block]
  have hoc_mid : ∀ i ≤ m, shortcutOddCount (a + i) (n0 + 2 ^ a * o * t) =
      shortcutOddCount a n0 + i := by
    intro i hi
    rw [shortcutOddCount_iterate_add, hoc_j a le_rfl, hTa, oc_run m q i hq0 hi]
  -- size bound
  have ho1 : 1 ≤ o := ho.pos
  have hsize : Nat.size (n0 + 2 ^ a * o * t) ≤ a + m + (n0 + o) := by
    rw [Nat.size_le]
    have h1 : 2 ^ a * o * t ≤ 2 ^ a * o * 2 ^ m := Nat.mul_le_mul_left _ htm.le
    have h2 : n0 ≤ 2 ^ (a + m) * n0 := Nat.le_mul_of_pos_left n0 (by positivity)
    have h3 : 2 ^ a * o * 2 ^ m = 2 ^ (a + m) * o := by rw [pow_add]; ring
    have h4 : n0 + o < 2 ^ (n0 + o) := lt_two_pow' _
    have hp : 0 < 2 ^ (a + m) := by positivity
    have h5 : 2 ^ (a + m) * (n0 + o) < 2 ^ (a + m) * 2 ^ (n0 + o) :=
      mul_lt_mul_of_pos_left h4 hp
    rw [pow_add 2 (a + m)]
    have h6 : 2 ^ (a + m) * (n0 + o) = 2 ^ (a + m) * n0 + 2 ^ (a + m) * o := by ring
    omega
  have hn1 : 1 ≤ n0 + 2 ^ a * o * t := by
    have : 1 ≤ 2 ^ a * o * t := Nat.mul_pos (Nat.mul_pos (by positivity) ho1) (by omega)
    omega
  apply mem_E_of_pow _ hn1
  intro j hj1 hjs
  have hpa := hpass a le_rfl
  rcases le_or_gt j a with hja | hja
  · rw [hoc_j j hja]; exact hpass j hja
  rcases le_or_gt j (a + m) with hjm | hjm
  · obtain ⟨i, rfl⟩ : ∃ i, j = a + i := ⟨j - a, by omega⟩
    rw [hoc_mid i (by omega), pow_add, pow_add]
    exact Nat.mul_le_mul hpa (Nat.pow_le_pow_left (by norm_num) i)
  · have hj : j ≤ a + m + (n0 + o) := le_trans hjs hsize
    have hmono : shortcutOddCount (a + m) (n0 + 2 ^ a * o * t) ≤
        shortcutOddCount j (n0 + 2 ^ a * o * t) := by
      have := oc_mono (a + m) (j - (a + m)) (n0 + 2 ^ a * o * t)
      rwa [Nat.add_sub_cancel' hjm.le] at this
    rw [hoc_mid m le_rfl] at hmono
    have hslack : 2 ^ (m + (n0 + o)) ≤ 3 ^ m := by
      rw [← hm]; exact pow_slack _ _
    calc 2 ^ j ≤ 2 ^ (a + m + (n0 + o)) := Nat.pow_le_pow_right (by norm_num) hj
      _ = 2 ^ a * 2 ^ (m + (n0 + o)) := by rw [← pow_add]; ring_nf
      _ ≤ 3 ^ shortcutOddCount a n0 * 3 ^ m := Nat.mul_le_mul hpa hslack
      _ = 3 ^ (shortcutOddCount a n0 + m) := by rw [pow_add]
      _ ≤ 3 ^ shortcutOddCount j (n0 + 2 ^ a * o * t) :=
          Nat.pow_le_pow_right (by norm_num) hmono

/-- n-ebbb41db19 item (3): a passing record `n0 + ns·t` (`ns = 2^a·o`, `o` odd,
`2^j ≤ 3^{o_j(n0)}` for all `j ≤ a`) has infinitely many `t` with `n0 + ns·t ∈ E`. -/
theorem passing_record_infinite (n0 ns a o : ℕ) (hns : ns = 2 ^ a * o) (ho : Odd o)
    (hpass : ∀ j ≤ a, 2 ^ j ≤ 3 ^ shortcutOddCount j n0) :
    {t : ℕ | n0 + ns * t ∈ MersenneAscentE.E}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨t, hbt, ht⟩ := exists_large n0 a o ho hpass b
  have hmem : t ∈ {t : ℕ | n0 + ns * t ∈ MersenneAscentE.E} := by
    show n0 + ns * t ∈ MersenneAscentE.E
    rw [hns]; exact ht
  exact absurd (hb hmem) (not_le.mpr hbt)

end CollatzConjecture.ParityWordBitFixing
