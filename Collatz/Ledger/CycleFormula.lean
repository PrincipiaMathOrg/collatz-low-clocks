import Collatz.Basic

/-!
# Affine formulas for accelerated cycle words

An exponent `a` encodes one relation `2 ^ a * y = 3 * x + 1` between
successive states. The word formula determines any closed trajectory and
the denominator of every rotation.
-/

namespace CollatzConjecture

/-- The affine numerator obtained by composing the steps of a word. -/
def wordNumerator : List ℕ → ℕ
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * wordNumerator w

/-- The signed difference between the two multipliers of a word. -/
def cycleDenominator (w : List ℕ) : ℤ := (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length

/-- The natural denominator, used for its gcd with the numerator. -/
def cycleDenominatorNat (w : List ℕ) : ℕ := 2 ^ w.sum - 3 ^ w.length

/-- The prospective closed state at the start of a word. -/
def cycleRoot (w : List ℕ) : ℚ := (wordNumerator w : ℚ) / (cycleDenominator w : ℚ)

/-- The successive affine relations prescribed by the word. -/
inductive AffineWord : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : AffineWord [] x x
  | cons {a : ℕ} {w : List ℕ} {x y z : ℕ} :
      2 ^ a * y = 3 * x + 1 → AffineWord w y z → AffineWord (a :: w) x z

theorem wordNumerator_append (u v : List ℕ) :
    wordNumerator (u ++ v) = 3 ^ v.length * wordNumerator u + 2 ^ u.sum * wordNumerator v := by
  induction u with
  | nil => simp [wordNumerator]
  | cons a u ih =>
    simp [wordNumerator, List.length_append, pow_add, ih]
    ring

theorem affineWord_formula {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    2 ^ w.sum * y = 3 ^ w.length * x + wordNumerator w := by
  induction h with
  | nil x => simp [wordNumerator]
  | @cons a w x y z hstep _ ih =>
    simp only [List.sum_cons, List.length_cons, wordNumerator, pow_add, pow_succ]
    calc
      2 ^ a * 2 ^ w.sum * z = 2 ^ a * (2 ^ w.sum * z) := by ring
      _ = 2 ^ a * (3 ^ w.length * y + wordNumerator w) := by rw [ih]
      _ = 3 ^ w.length * (2 ^ a * y) + 2 ^ a * wordNumerator w := by ring
      _ = _ := by rw [hstep]; ring

theorem wordNumerator_pos {w : List ℕ} (hw : w ≠ []) : 0 < wordNumerator w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [wordNumerator, Nat.pos_iff_ne_zero]

theorem cycleDenominator_pos_of_affineWord {w : List ℕ} {x : ℕ}
    (hw : w ≠ []) (h : AffineWord w x x) : 0 < cycleDenominator w := by
  have hn := wordNumerator_pos hw
  have hg : (3 ^ w.length : ℕ) * x < (2 ^ w.sum : ℕ) * x := by
    rw [affineWord_formula h]
    omega
  have hp : (3 ^ w.length : ℕ) < 2 ^ w.sum := lt_of_mul_lt_mul_right hg (by omega)
  unfold cycleDenominator
  exact sub_pos.mpr (by exact_mod_cast hp)

theorem cycleRoot_of_affineWord {w : List ℕ} {x : ℕ}
    (hw : w ≠ []) (h : AffineWord w x x) : cycleRoot w = (x : ℚ) := by
  have hd : (cycleDenominator w : ℚ) ≠ 0 := by
    exact_mod_cast (cycleDenominator_pos_of_affineWord hw h).ne'
  have hf : (2 : ℚ) ^ w.sum * x = (3 : ℚ) ^ w.length * x + wordNumerator w := by
    exact_mod_cast affineWord_formula h
  rw [cycleRoot, div_eq_iff hd]
  push_cast [cycleDenominator]
  linear_combination -hf

theorem cycleDenominator_rotate (a : ℕ) (w : List ℕ) :
    cycleDenominator (w ++ [a]) = cycleDenominator (a :: w) := by
  simp [cycleDenominator, Nat.add_comm]

theorem wordNumerator_rotate (a : ℕ) (w : List ℕ) :
    (2 : ℕ) ^ a * wordNumerator (w ++ [a]) + (3 : ℕ) ^ (w.length + 1) =
      3 * wordNumerator (a :: w) + (2 : ℕ) ^ (a + w.sum) := by
  rw [wordNumerator_append]
  simp [wordNumerator, pow_add, pow_succ]
  ring

theorem wordNumerator_rotate_signed (a : ℕ) (w : List ℕ) :
    (2 : ℤ) ^ a * (wordNumerator (w ++ [a]) : ℤ) =
      3 * (wordNumerator (a :: w) : ℤ) + cycleDenominator (a :: w) := by
  have hf : (2 : ℤ) ^ a * (wordNumerator (w ++ [a]) : ℤ) + (3 : ℤ) ^ (w.length + 1) =
      3 * (wordNumerator (a :: w) : ℤ) + (2 : ℤ) ^ (a + w.sum) := by
    exact_mod_cast wordNumerator_rotate a w
  simp only [cycleDenominator, List.length_cons, List.sum_cons]
  omega

theorem cycleRoot_rotate (a : ℕ) (w : List ℕ) (hd : cycleDenominator (a :: w) ≠ 0) :
    (2 : ℚ) ^ a * cycleRoot (w ++ [a]) = 3 * cycleRoot (a :: w) + 1 := by
  have hdq : (cycleDenominator (a :: w) : ℚ) ≠ 0 := by exact_mod_cast hd
  have hf : (2 : ℚ) ^ a * (wordNumerator (w ++ [a]) : ℚ) =
      3 * (wordNumerator (a :: w) : ℚ) + (cycleDenominator (a :: w) : ℚ) := by
    exact_mod_cast wordNumerator_rotate_signed a w
  unfold cycleRoot
  rw [cycleDenominator_rotate]
  field_simp
  linear_combination hf

theorem cycleDenominatorNat_add (w : List ℕ) (hd : 0 < cycleDenominator w) :
    cycleDenominatorNat w + 3 ^ w.length = 2 ^ w.sum := by
  have hp : (3 : ℤ) ^ w.length ≤ (2 : ℤ) ^ w.sum := by
    exact (sub_pos.mp hd).le
  exact Nat.sub_add_cancel (by exact_mod_cast hp)

theorem cycleDenominatorNat_cast (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (cycleDenominatorNat w : ℤ) = cycleDenominator w := by
  have ha : (cycleDenominatorNat w : ℤ) + (3 : ℤ) ^ w.length = (2 : ℤ) ^ w.sum := by
    exact_mod_cast cycleDenominatorNat_add w hd
  unfold cycleDenominator
  omega

private theorem cycleDenominatorNat_pos (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < cycleDenominatorNat w := by
  have hcast := cycleDenominatorNat_cast w hd
  omega

theorem cycleDenominatorNat_coprime_two (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Nat.Coprime 2 (cycleDenominatorNat w) := by
  have hs : w.sum ≠ 0 := by
    intro hzero
    have : (1 : ℤ) ≤ (3 : ℤ) ^ w.length := one_le_pow₀ (by norm_num)
    simp [cycleDenominator, hzero] at hd
    omega
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro h
  have ht : 2 ∣ (2 : ℕ) ^ w.sum := dvd_pow_self 2 hs
  rw [← cycleDenominatorNat_add w hd] at ht
  have hthree := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_right h).mpr ht)
  norm_num at hthree

theorem cycleDenominatorNat_coprime_three (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Nat.Coprime 3 (cycleDenominatorNat w) := by
  have hl : w.length ≠ 0 := by
    intro hzero
    have hw : w = [] := List.length_eq_zero_iff.mp hzero
    simp [cycleDenominator, hw] at hd
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  have ht : 3 ∣ (3 : ℕ) ^ w.length := dvd_pow_self 3 hl
  have hp : 3 ∣ (2 : ℕ) ^ w.sum := cycleDenominatorNat_add w hd ▸ Nat.dvd_add h ht
  have htwo := Nat.prime_three.dvd_of_dvd_pow hp
  norm_num at htwo

theorem cycleDenominatorNat_coprime_six (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Nat.Coprime 6 (cycleDenominatorNat w) :=
  (cycleDenominatorNat_coprime_two w hd).mul_left (cycleDenominatorNat_coprime_three w hd)

theorem cycleRoot_den (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (cycleRoot w).den = cycleDenominatorNat w / (cycleDenominatorNat w).gcd (wordNumerator w) := by
  have hn := (cycleDenominatorNat_pos w hd).ne'
  rw [cycleRoot, ← cycleDenominatorNat_cast w hd]
  change (((wordNumerator w : ℤ) : ℚ) / ((cycleDenominatorNat w : ℤ) : ℚ)).den = _
  rw [Rat.intCast_div_eq_divInt, Rat.den_divInt]
  simp [hn, Int.gcd]

theorem cycleRoot_den_eq_one_iff_dvd (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (cycleRoot w).den = 1 ↔ cycleDenominatorNat w ∣ wordNumerator w := by
  rw [cycleRoot, ← cycleDenominatorNat_cast w hd, Int.cast_natCast]
  exact Rat.den_div_natCast_eq_one_iff _ _ (cycleDenominatorNat_pos w hd).ne'

theorem cycleRoot_den_rotate (a : ℕ) (w : List ℕ) (hd : 0 < cycleDenominator (a :: w)) :
    (cycleRoot (w ++ [a])).den = (cycleRoot (a :: w)).den := by
  have hdr : 0 < cycleDenominator (w ++ [a]) := cycleDenominator_rotate a w ▸ hd
  have hdn : cycleDenominatorNat (w ++ [a]) = cycleDenominatorNat (a :: w) := by
    simp [cycleDenominatorNat, Nat.add_comm]
  let d := cycleDenominatorNat (a :: w)
  have htwo : Nat.Coprime ((2 : ℕ) ^ a) d :=
    (cycleDenominatorNat_coprime_two (a :: w) hd).pow_left a
  have hthree : Nat.Coprime 3 d := cycleDenominatorNat_coprime_three (a :: w) hd
  have hadd : (2 : ℕ) ^ a * wordNumerator (w ++ [a]) = 3 * wordNumerator (a :: w) + d := by
    have hf := wordNumerator_rotate a w
    have hg := cycleDenominatorNat_add (a :: w) hd
    simp only [List.sum_cons, List.length_cons] at hg
    dsimp [d]
    omega
  rw [cycleRoot_den _ hdr, cycleRoot_den _ hd, hdn]
  have hg : Nat.gcd d (wordNumerator (w ++ [a])) = Nat.gcd d (wordNumerator (a :: w)) := by
    calc
      _ = Nat.gcd d ((2 : ℕ) ^ a * wordNumerator (w ++ [a])) :=
        (htwo.gcd_mul_left_cancel_right _).symm
      _ = Nat.gcd d (3 * wordNumerator (a :: w)) := by rw [hadd, Nat.gcd_add_self_right]
      _ = _ := hthree.gcd_mul_left_cancel_right _
  change d / d.gcd (wordNumerator (w ++ [a])) = d / d.gcd (wordNumerator (a :: w))
  rw [hg]

theorem cycleRoot_den_append_comm (u v : List ℕ) (hd : 0 < cycleDenominator (u ++ v)) :
    (cycleRoot (u ++ v)).den = (cycleRoot (v ++ u)).den := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    have hdrot : 0 < cycleDenominator (u ++ (v ++ [a])) := by
      rw [← List.append_assoc, cycleDenominator_rotate]
      exact hd
    calc
      _ = (cycleRoot ((u ++ v) ++ [a])).den := (cycleRoot_den_rotate a (u ++ v) hd).symm
      _ = (cycleRoot (u ++ (v ++ [a]))).den := by rw [List.append_assoc]
      _ = (cycleRoot ((v ++ [a]) ++ u)).den := ih _ hdrot
      _ = _ := by rw [List.append_assoc]; rfl

theorem cycleRoot_singleton_den_one (a : ℕ) (hd : 0 < cycleDenominator [a])
    (h : (cycleRoot [a]).den = 1) : cycleRoot [a] = 1 := by
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a] hd).mp h
  have heq : cycleDenominatorNat [a] = 1 := by
    exact Nat.dvd_one.mp (by simpa [wordNumerator] using hdvd)
  rw [cycleRoot, ← cycleDenominatorNat_cast [a] hd, heq]
  simp [wordNumerator]

theorem cycleRoot_pair_den_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < cycleDenominator [a, b]) (h : (cycleRoot [a, b]).den = 1) :
    cycleRoot [a, b] = 1 := by
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b] hd).mp h
  have hadd : cycleDenominatorNat [a, b] + 9 = (2 : ℕ) ^ (a + b) := by
    simpa using cycleDenominatorNat_add [a, b] hd
  have hdpos := cycleDenominatorNat_pos [a, b] hd
  have hs4 : 4 ≤ a + b := by
    by_contra! hs
    have hp : (2 : ℕ) ^ (a + b) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hp
    omega
  have hs5 : a + b < 5 := by
    by_contra! hs
    have hp : (2 : ℕ) ^ 4 ≤ 2 ^ (a + b - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hp
    have hp' : (2 : ℕ) ^ a ≤ 2 ^ (a + b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdouble : (2 : ℕ) ^ (a + b) = 2 ^ (a + b - 1) * 2 := by
      rw [← pow_succ, show a + b - 1 + 1 = a + b by omega]
    have hnum : wordNumerator [a, b] = 3 + 2 ^ a := by simp [wordNumerator]
    have hle := Nat.le_of_dvd (wordNumerator_pos (w := [a, b]) (by simp)) hdvd
    omega
  have hab : a + b = 4 := by omega
  have hale : a ≤ 3 := by omega
  interval_cases a
  · have hb' : b = 3 := by omega
    subst b
    exact absurd hdvd (by decide)
  · have hb' : b = 2 := by omega
    subst b
    norm_num [cycleRoot, cycleDenominator, wordNumerator]
  · have hb' : b = 1 := by omega
    subst b
    exact absurd hdvd (by decide)

#print axioms wordNumerator_append
#print axioms affineWord_formula
#print axioms wordNumerator_pos
#print axioms cycleDenominator_pos_of_affineWord
#print axioms cycleRoot_of_affineWord
#print axioms cycleDenominator_rotate
#print axioms wordNumerator_rotate
#print axioms wordNumerator_rotate_signed
#print axioms cycleRoot_rotate
#print axioms cycleDenominatorNat_add
#print axioms cycleDenominatorNat_cast
#print axioms cycleDenominatorNat_coprime_two
#print axioms cycleDenominatorNat_coprime_three
#print axioms cycleDenominatorNat_coprime_six
#print axioms cycleRoot_den
#print axioms cycleRoot_den_eq_one_iff_dvd
#print axioms cycleRoot_den_rotate
#print axioms cycleRoot_den_append_comm
#print axioms cycleRoot_singleton_den_one
#print axioms cycleRoot_pair_den_one

end CollatzConjecture
