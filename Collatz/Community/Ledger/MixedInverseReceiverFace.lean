import Collatz.Community.Ledger.TriplingFace128IntervalTransport

/-!
# Mixed D/I receiver after the exact two-halving exit, at the face-128 rank (n-74062006b4)

Ordinary path `O^n HH D^(k+2) I^j`, `j = 2(k+n+8)`, from `v` with `v + 1 = 2^n m`,
`3^n m ≡ 5 (mod 8)`, `27B + 14 = 16(v+1)`, `3^j ∣ 2^k (3^n m - 1) + 1`, reaches `Q` with
`256(Q+1) ≤ v + 1`, `38 Q < B`; then `TriplingFace128Audit.interval` at the original parent `B`
gives `P v ↔ P 1` (`faceRankReceiver`).  The stronger lift gives `Q ≡ 8 (mod 81)` and the
helper `c = (Q+1)/9 ≡ 1 (mod 9)`, `128 ∣ c` (`reverseOfAlignment`).
-/

namespace CollatzConjecture
namespace MixedInverseReceiverFace

variable {P : ℕ → Prop}

/-- An odd run, in either direction: `P(2^n a - 1) ↔ P(3^n a - 1)` for `a ≥ 1`. -/
theorem oddRun (odd : ∀ t, P (2 * t + 1) ↔ P (3 * t + 2)) :
    ∀ n a, 1 ≤ a → (P (2 ^ n * a - 1) ↔ P (3 ^ n * a - 1)) := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    have h2 : 1 ≤ 2 ^ n * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e0 : 2 ^ (n + 1) * a = 2 * (2 ^ n * a) := by ring
    have e1 : 2 ^ (n + 1) * a - 1 = 2 * (2 ^ n * a - 1) + 1 := by omega
    have e2 : 3 * (2 ^ n * a - 1) + 2 = 2 ^ n * (3 * a) - 1 := by
      have : 2 ^ n * (3 * a) = 3 * (2 ^ n * a) := by ring
      omega
    have e3 : 3 ^ (n + 1) * a = 3 ^ n * (3 * a) := by ring
    rw [e1, odd, e2, e3]
    exact ih (3 * a) (by omega)

theorem doubles (twice : ∀ x, P (2 * x) ↔ P x) : ∀ r x, P (2 ^ r * x) ↔ P x := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih => intro x; rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc, twice, ih]

theorem contraction_aux (n k N : ℕ) (hN : N = k + n + 8) :
    2 ^ (8 + k) * 4 ^ N * 3 ^ n ≤ 2 ^ n * 9 ^ N := by
  have h9 : 2 ^ N * 4 ^ N ≤ 9 ^ N := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) N
  have h43 : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have e2 : (2 : ℕ) ^ n * 2 ^ N = 2 ^ (8 + k) * 4 ^ n := by
    have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h4, ← pow_add, ← pow_add]; congr 1; omega
  calc 2 ^ (8 + k) * 4 ^ N * 3 ^ n ≤ 2 ^ (8 + k) * 4 ^ N * 4 ^ n := Nat.mul_le_mul_left _ h43
    _ = (2 ^ (8 + k) * 4 ^ n) * 4 ^ N := by ring
    _ = 2 ^ n * (2 ^ N * 4 ^ N) := by rw [← e2]; ring
    _ ≤ 2 ^ n * 9 ^ N := Nat.mul_le_mul_left _ h9

/-- The parent-wallet inequality `2^(8+k) 2^j 3^n ≤ 2^n 3^j`, `j = 2(k+n+8)`. -/
theorem contraction (n k : ℕ) :
    2 ^ (8 + k) * 2 ^ (2 * (k + n + 8)) * 3 ^ n ≤ 2 ^ n * 3 ^ (2 * (k + n + 8)) := by
  have e4 : ∀ N : ℕ, (2 : ℕ) ^ (2 * N) = 4 ^ N := fun N => by rw [pow_mul]; norm_num
  have e9 : ∀ N : ℕ, (3 : ℕ) ^ (2 * N) = 9 ^ N := fun N => by rw [pow_mul]; norm_num
  rw [e4, e9]
  exact contraction_aux n k _ rfl

/-- The ordinary mixed receiver at the original wallet. -/
theorem ordinaryReceiver (twice : ∀ x, P (2 * x) ↔ P x)
    (odd : ∀ t, P (2 * t + 1) ↔ P (3 * t + 2))
    {v n k m B : ℕ} (hm : 1 ≤ m)
    (origin : v + 1 = 2 ^ n * m) (crest : 3 ^ n * m % 8 = 5)
    (wallet : 27 * B + 14 = 16 * (v + 1))
    (divisible : 3 ^ (2 * (k + n + 8)) ∣ 2 ^ k * (3 ^ n * m - 1) + 1) :
    ∃ q, 0 < q ∧
      3 ^ (2 * (k + n + 8)) * (q + 1) = 2 ^ (2 * (k + n + 8)) * (2 ^ k * (3 ^ n * m - 1) + 1) ∧
      256 * (q + 1) ≤ v + 1 ∧ 38 * q < B ∧ 2 ^ (2 * (k + n + 8)) ∣ q + 1 ∧ (P v ↔ P q) := by
  set j := 2 * (k + n + 8) with hj
  set A := 3 ^ n * m with hA
  set S := 2 ^ k * (A - 1) + 1 with hS
  obtain ⟨b, hb⟩ := divisible
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have hj1 : 1 ≤ 2 ^ j * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨2 ^ j * b - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ≤ 2 ^ j * b := by nlinarith
    omega
  · rw [Nat.sub_add_cancel hj1, hb]; ring
  · -- 256 (Q+1) ≤ X
    rw [Nat.sub_add_cancel hj1, origin]
    have hSle : 3 ^ j * b ≤ 2 ^ k * A := by
      rw [← hb, hS]
      have : 2 ^ k * (A - 1) + 1 ≤ 2 ^ k * A := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ k * A = 2 ^ k * (A - 1) + 2 ^ k := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      exact this
    have hc := contraction n k
    have key : 3 ^ j * (256 * (2 ^ j * b)) ≤ 3 ^ j * (2 ^ n * m) := by
      calc 3 ^ j * (256 * (2 ^ j * b)) = 2 ^ 8 * 2 ^ j * (3 ^ j * b) := by ring
        _ ≤ 2 ^ 8 * 2 ^ j * (2 ^ k * A) := Nat.mul_le_mul_left _ hSle
        _ = (2 ^ (8 + k) * 2 ^ j * 3 ^ n) * m := by rw [hA, pow_add]; ring
        _ ≤ (2 ^ n * 3 ^ j) * m := Nat.mul_le_mul_right _ hc
        _ = 3 ^ j * (2 ^ n * m) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  · -- 38 Q < B
    have hX : 256 * (2 ^ j * b) ≤ v + 1 := by
      rw [origin]
      have hSle : 3 ^ j * b ≤ 2 ^ k * A := by
        rw [← hb, hS]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ k * A = 2 ^ k * (A - 1) + 2 ^ k := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      have hc := contraction n k
      have key : 3 ^ j * (256 * (2 ^ j * b)) ≤ 3 ^ j * (2 ^ n * m) := by
        calc 3 ^ j * (256 * (2 ^ j * b)) = 2 ^ 8 * 2 ^ j * (3 ^ j * b) := by ring
          _ ≤ 2 ^ 8 * 2 ^ j * (2 ^ k * A) := Nat.mul_le_mul_left _ hSle
          _ = (2 ^ (8 + k) * 2 ^ j * 3 ^ n) * m := by rw [hA, pow_add]; ring
          _ ≤ (2 ^ n * 3 ^ j) * m := Nat.mul_le_mul_right _ hc
          _ = 3 ^ j * (2 ^ n * m) := by ring
      exact Nat.le_of_mul_le_mul_left key (by positivity)
    omega
  · rw [Nat.sub_add_cancel hj1]; exact dvd_mul_right _ _
  · -- P v ↔ P Q
    have hv : v = 2 ^ n * m - 1 := by omega
    have hE : 2 ^ k * (A - 1) = 3 ^ j * b - 1 := by omega
    rw [hv, oddRun odd n m hm, ← hA, ← doubles twice k (A - 1), hE,
      ← oddRun odd j b hb1]

/-- The stronger ternary lift gives `Q ≡ 8 (mod 81)` and a funded helper `c = (Q+1)/9`. -/
theorem reverseOfAlignment {j S q r : ℕ} (hj : 7 ≤ j)
    (endpoint : 3 ^ j * (q + 1) = 2 ^ j * S)
    (lift : 2 ^ j * S = 3 ^ (j + 2) + 3 ^ (j + 4) * r)
    (dyadic : 2 ^ j ∣ q + 1) :
    q % 81 = 8 ∧ (q + 1) / 9 % 9 = 1 ∧ 128 ∣ (q + 1) / 9 ∧ 9 * ((q + 1) / 9) = q + 1 := by
  have e : 3 ^ j * (q + 1) = 3 ^ j * (9 + 81 * r) := by
    rw [endpoint, lift]; ring
  have hq : q + 1 = 9 + 81 * r := Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hc : (q + 1) / 9 = 1 + 9 * r := by omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [hc]
  have h128 : 128 ∣ 9 * (1 + 9 * r) := by
    have : (128 : ℕ) ∣ 2 ^ j := by
      have : (128 : ℕ) = 2 ^ 7 := by norm_num
      rw [this]; exact Nat.pow_dvd_pow 2 hj
    have := this.trans dyadic
    rwa [hq, show 9 + 81 * r = 9 * (1 + 9 * r) by ring] at this
  exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h128)


theorem twice_of_shortcut {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (x : ℕ) :
    P (2 * x) ↔ P x := by
  have h : shortcutStep (2 * x) = x := by
    unfold shortcutStep; simp only [Nat.even_iff]; split_ifs <;> omega
  rw [hp (2 * x), h]

theorem odd_of_shortcut {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (2 * t + 1) ↔ P (3 * t + 2) := by
  have h : shortcutStep (2 * t + 1) = 3 * t + 2 := by
    unfold shortcutStep; simp only [Nat.even_iff]; split_ifs <;> omega
  rw [hp (2 * t + 1), h]

/-- The mixed receiver at the original parent `B` under face-128 Below: `P v ↔ P 1`. -/
theorem faceRankReceiver {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v n k m B : ℕ} (hm : 1 ≤ m)
    (origin : v + 1 = 2 ^ n * m) (crest : 3 ^ n * m % 8 = 5)
    (wallet : 27 * B + 14 = 16 * (v + 1))
    (divisible : 3 ^ (2 * (k + n + 8)) ∣ 2 ^ k * (3 ^ n * m - 1) + 1)
    (below : TriplingAgreementBelowWith TriplingFace128Audit.faceRank P B) :
    P v ↔ P 1 := by
  obtain ⟨q, qpos, -, -, fee, -, path⟩ :=
    ordinaryReceiver (twice_of_shortcut hp) (odd_of_shortcut hp) hm origin crest wallet divisible
  have fee' : 38 * q < TriplingFace128Audit.faceRank B :=
    lt_of_lt_of_le fee (TriplingFace128Audit.faceRank_floor B)
  exact path.trans (TriplingFace128Audit.interval hp below qpos fee')

end MixedInverseReceiverFace
end CollatzConjecture

#print axioms CollatzConjecture.MixedInverseReceiverFace.ordinaryReceiver
#print axioms CollatzConjecture.MixedInverseReceiverFace.reverseOfAlignment
#print axioms CollatzConjecture.MixedInverseReceiverFace.faceRankReceiver
