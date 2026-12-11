import Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-! # Integer bounds for finite words of inverse original-pair returns

The affine balance of a nonempty word has an odd offset congruent to
its binary multiplier modulo nine. Its negative fixed point is strictly
between −17 and zero. The bounds hold for arbitrary elastic lengths.
-/
namespace CollatzConjecture.OriginalSignedWallWordBounds

open OriginalAffineReturnPrice (Affine compose identity total)
open OriginalSignedWallInverseWords (Rule)
open OriginalSignedWallInversePrice (steps degree coeff offset)

/-- The integer data of a word, including both accumulated exponents. -/
structure Bounds (word : List Rule) : Prop where
  binary : (total (word.map coeff)).A = 2^(word.map steps).sum
  ternary : (total (word.map coeff)).Q = 3^(word.map degree).sum
  shift_pos : 1 ≤ (word.map steps).sum
  degree_ge : 2 ≤ (word.map degree).sum
  contracts : (total (word.map coeff)).A < (total (word.map coeff)).Q
  K_pos : 0 < (total (word.map coeff)).K
  K_odd : (total (word.map coeff)).K % 2 = 1
  admitted : (total (word.map coeff)).K ≡ (total (word.map coeff)).A [MOD 9]
  center : (total (word.map coeff)).K + 17*(total (word.map coeff)).A <
    17*(total (word.map coeff)).Q

private structure Laws (a q k : ℕ) : Prop where
  aEven : a ≡ 0 [MOD 2]
  qOdd : q ≡ 1 [MOD 2]
  qNine : q ≡ 0 [MOD 9]
  kOdd : k ≡ 1 [MOD 2]
  kNine : k ≡ a [MOD 9]
  bound : k + 17*a < 17*q

private theorem lift_laws (u a q s t : ℕ)
    (ae : a ≡ 0 [MOD 2]) (qo : q ≡ 1 [MOD 2]) (qn : q ≡ 0 [MOD 9])
    (so : s ≡ 1 [MOD 2]) (te : t ≡ 0 [MOD 2])
    (sn : s ≡ 0 [MOD 9]) (tn : t ≡ a [MOD 9])
    (base : s+t+17*a < 17*q) :
    Laws (2^u*a) (3^u*q) (3^u*s+2^u*t) := by
  have uOdd : 3^u ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.mul_zero] using ae.mul_left (2^u)
  · simpa only [Nat.one_mul] using uOdd.mul qo
  · simpa only [Nat.mul_zero] using qn.mul_left (3^u)
  · simpa only [Nat.one_mul, Nat.mul_zero, Nat.add_zero] using
      (uOdd.mul so).add (te.mul_left (2^u))
  · simpa only [Nat.mul_zero, Nat.zero_add] using
      (sn.mul_left (3^u)).add (tn.mul_left (2^u))
  · calc
      3^u*s+2^u*t+17*(2^u*a) = 3^u*s+2^u*(t+17*a) := by ring
      _ ≤ 3^u*s+3^u*(t+17*a) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) u)) _
      _ = 3^u*(s+t+17*a) := by ring
      _ < 3^u*(17*q) := Nat.mul_lt_mul_of_pos_left base (by positivity)
      _ = 17*(3^u*q) := by ring

private theorem letter_laws (i : Rule) :
    Laws (coeff i).A (coeff i).Q (coeff i).K := by
  cases i with
  | elastic b n =>
    change Laws (2^(n+17)) (3^(n+11))
      (3^n*OriginalElasticInversePair.intercept b+5*2^(n+12))
    have h := lift_laws n (2^17) (3^11) (OriginalElasticInversePair.intercept b)
      (5*2^12) (by decide) (by decide) (by decide) (by cases b <;> decide)
      (by decide) (by cases b <;> decide) (by decide) (by cases b <;> decide)
    simpa only [pow_add, ←Nat.mul_assoc, Nat.mul_comm 5 (2^n)] using h
  | nineteen h deep =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le deep
    change Laws (2^(13+u+9)) (3^(13+u+1)) (5*3^(13+u)+89*2^(13+u))
    have h := lift_laws u (2^22) (3^14) (5*3^13) (89*2^13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [show 13+u+9=u+22 by omega, show 13+u+1=u+14 by omega,
      show 13+u=u+13 by omega]
    simpa only [pow_add, Nat.mul_left_comm 5 (3^u), Nat.mul_left_comm 89 (2^u)] using h

private theorem compose_laws {f g : Affine}
    (hf : Laws f.A f.Q f.K) (hg : Laws g.A g.Q g.K) :
    Laws (compose f g).A (compose f g).Q (compose f g).K := by
  change Laws (f.A*g.A) (f.Q*g.Q) (g.A*f.K+f.Q*g.K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_mul] using hf.aEven.mul_right g.A
  · simpa only [Nat.one_mul] using hf.qOdd.mul hg.qOdd
  · simpa only [Nat.zero_mul] using hf.qNine.mul_right g.Q
  · simpa only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] using
      (hg.aEven.mul_right f.K).add (hf.qOdd.mul hg.kOdd)
  · simpa only [Nat.zero_mul, Nat.add_zero, Nat.mul_comm g.A f.A] using
      (hf.kNine.mul_left g.A).add (hf.qNine.mul_right g.K)
  · calc
      g.A*f.K+f.Q*g.K+17*(f.A*g.A) = g.A*(f.K+17*f.A)+f.Q*g.K := by ring
      _ < g.A*(17*f.Q)+f.Q*g.K :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hf.bound g.posA) _
      _ = f.Q*(g.K+17*g.A) := by ring
      _ < f.Q*(17*g.Q) := Nat.mul_lt_mul_of_pos_left hg.bound f.posQ
      _ = 17*(f.Q*g.Q) := by ring

private theorem word_laws (word : List Rule) (nonempty : word ≠ []) :
    Laws (total (word.map coeff)).A (total (word.map coeff)).Q (total (word.map coeff)).K := by
  induction word with
  | nil => contradiction
  | cons i rest ih =>
    cases rest with
    | nil => simpa [total, compose, identity] using letter_laws i
    | cons j rest => exact compose_laws (letter_laws i) (ih (by simp))

/-- All three elastic branches and the nineteen branch obey the same
strict center bound under arbitrary nonempty word composition. -/
theorem bounds {word : List Rule} (nonempty : word ≠ []) : Bounds word := by
  obtain ⟨binary, ternary⟩ := OriginalAffineReturnPrice.total_powers word coeff
    2 3 steps degree (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, _, _, oddK, admitted, center⟩ := word_laws word nonempty
  have odd : (total (word.map coeff)).K % 2 = 1 := oddK
  refine ⟨binary, ternary, ?_, ?_, by omega, by omega, odd, admitted, center⟩
  · cases word with
    | nil => contradiction
    | cons i tail =>
      have head : 1 ≤ steps i := by cases i <;> simp [steps]
      simp only [List.map_cons, List.sum_cons]
      omega
  · cases word with
    | nil => contradiction
    | cons i tail =>
      have head : 2 ≤ degree i := by
        cases i <;> simp [degree]
        omega
      simp only [List.map_cons, List.sum_cons]
      omega

#print axioms bounds

end CollatzConjecture.OriginalSignedWallWordBounds
